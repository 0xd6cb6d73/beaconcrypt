-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish
/-! Whole-program join of the initial-payload left-or-right bound.

The earlier join modules prove, callback by callback, that the tracked hidden-game callback `LorJoinOther.tracked` (the literal selective-entropy handler under the canonical guarded protocol World) followed by the join state map `LorJoinState.pi stop` has exactly the same output distribution as the key-free warm native dictionary `WarmFrontendQueries.native` (`LorJoinOther.native`) run from the mapped state: `LorJoinOther.other_join` for every non-material callback, `LorJoinBuild.build_join` for the Server Build callback and `LorJoinFinish.finish_join` for the Beacon Finish callback.

`query_join` collects these three results into one statement over every typed callback, by a case split on the callback constructor. `program_join` lifts it to every oracle program with VCVio's state-projection law `map_run_simulateQ_eq_of_query_map_eq`: simulating any program with the tracked callbacks and then mapping the state is the same as simulating it with the warm native callbacks from the mapped state.

`stage_warm` instantiates this at the hidden game normal form of `LorHiddenForm`. After a successful startup `(some started, reached)`, the post-startup stage `LorHiddenForm.stage` over the eager material table `WarmMaterialJournal.table s key knownKeys nonces` (the selected slot `s` carries `key`, every other slot its known key, and each slot its nonce) is exactly the public event of the warm native run of the compiled native adversary, started from `pi false` of the post-startup tracked state `LorJoinState.trackedStart`. The selected owner, the selected accept ordinal, the KEM-early provider, the identity seed, the DH scalar and the KEM candidate are those of the hidden form (`t.2`, `t.1` and the drawn prefix), and the public prekey is the public key of the drawn scalar. `hidden_warm` states the same for the whole `LorHiddenForm.after`, that is the actual startup from the initial World followed by the stage, where a failed startup still yields `false`.

`stage_ctx` and `hidden_ctx` compose this with `LorJoinState.network_start` (the existing Codex theorem `WarmNetworkSource.network_source` at the aligned start state): the hidden-form stage equals the public event of the key-free CTX client `CtxClient.compile` under the CTX source component `NonceSource.component`, started from `frontBefore`, `closeBefore` and `initialComponent` of the startup result, with any slot tracker. Their two extra premises, `Conversion view` and `AeadLength`, are the existing configuration resources that `network_source` needs.

Every statement is an exact equality of output distributions on the literal source definitions. There is no loss term, no probability bound, no whole-execution or secrecy premise and no cryptographic assumption. The large profiles (startup, typed compiler, native client and both callback dictionaries) are kept locally irreducible, so that no proof step unfolds a whole source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi trackedStart frontBefore closeBefore
  initialComponent)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther (tracked native)

attribute [local irreducible] RegistrationNativePublicStartupFrame.startup
  RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile
  RegistrationNativePlatformSelectiveEntropyExecution.handler
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native
  RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile

/-- Generic nested-simulation projection: a projection of the outer state commutes with every inner callback. -/
private theorem nested {ι : Type} {spec : OracleSpec ι} {κ : Type} {W : OracleSpec κ} {S T V A : Type}
    (impl : QueryImpl spec (StateT S (OracleComp W))) (world : QueryImpl W (StateT T ProbComp))
    (proj : T → V) (target : QueryImpl spec (StateT (S × V) ProbComp))
    (step : ∀ query s t, (fun r => (r.1.1, (r.1.2, proj r.2))) <$> (simulateQ world ((impl query).run s)).run t =
      (target query).run (s, proj t))
    (work : OracleComp spec A) (s : S) (t : T) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$> (simulateQ world ((simulateQ impl work).run s)).run t =
      (simulateQ target work).run (s, proj t) := by
  induction work using OracleComp.inductionOn generalizing s t with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← step query s t, bind_map_left]
    apply bind_congr
    intro r
    exact ih r.1.1 r.1.2 r.2

/-- The typed compiler commutes with a map of the adversary result. -/
private theorem compile_map {A B : Type} (wire : RegistrationNativeWire.Wire) (crypto : Pqxdh.Crypto) (kid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (observe : A → B) (work : OracleComp (RegistrationNativeInterface.ModeSpec .P) A) :
    RegistrationNativeFullCompiler.compile crypto wire kid bounds .P (observe <$> work) =
      Prod.map observe id <$> RegistrationNativeFullCompiler.compile crypto wire kid bounds .P work := by
  simp only [RegistrationNativeFullCompiler.compile, RegistrationNativeRawAdapter.compile,
    RegistrationNativeLedger.wrap, RegistrationNativeInterface.asModeO, simulateQ_map, StateT.run_map]
  rfl

private theorem codec_canonical (wire : RegistrationNativeWire.Wire) :
    RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) =
      CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire) := rfl

section Join
variable {n : Nat} {ι KemSK ProviderState Platform E : Type} {base : OracleSpec ι} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

/-- Every typed callback joins: the tracked callback followed by the join state map is the warm native callback from the mapped state. Non-material callbacks by `LorJoinOther.other_join`, Build by `LorJoinBuild.build_join`, Finish by `LorJoinFinish.finish_join`. -/
theorem query_join (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (native setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run (pi stop before) := by
  have other := fun (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
      (ordinary : ¬ RegistrationNativePublicCaps.IsMaterial query) =>
    RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.other_join setup checks wire route source credential seed scalar
      candidate provider key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased
      helper writer query ordinary stop before
  rcases query with coin | command
  · exact other (.inl coin) (fun h => h)
  · cases command with
    | create edPin mlPin keyId => exact other (.inr (.create edPin mlPin keyId)) (fun h => h)
    | bundle index => exact other (.inr (.bundle index)) (fun h => h)
    | accept packet => exact other (.inr (.accept packet)) (fun h => h)
    | hmac key' message => exact other (.inr (.hmac key' message)) (fun h => h)
    | hash bytes => exact other (.inr (.hash bytes)) (fun h => h)
    | serverSend keyId plaintext => exact other (.inr (.serverSend keyId plaintext)) (fun h => h)
    | serverRaw raw => exact other (.inr (.serverRaw raw)) (fun h => h)
    | beaconSend index plaintext => exact other (.inr (.beaconSend index plaintext)) (fun h => h)
    | beaconRaw index raw => exact other (.inr (.beaconRaw index raw)) (fun h => h)
    | build handle application =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join setup checks wire route source credential seed
        scalar candidate provider key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer handle application stop before
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join setup checks wire route source credential seed
        scalar candidate provider key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer index packet stop before

/-- Whole-program join: simulating any typed program with the tracked callbacks and mapping the state is the warm native simulation from the mapped state. -/
theorem program_join {X : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec X)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (simulateQ (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before =
      (simulateQ (native setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (pi stop before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (pi stop)
    (fun query current => query_join setup checks wire route source credential seed scalar candidate provider key selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query stop current) work before

end Join

section Hidden
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (event : PublicResult A → Bool) (key : CtxRomAuth.CtxKey)

/-- The hidden-form stage after a successful startup, over the eager table `table s key knownKeys nonces`, is the public event of the warm native run of the compiled native adversary from `pi false` of the post-startup tracked state. -/
theorem stage_warm (budget : Budget) (t : Target budget)
    (p : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK) (s : Nat)
    (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce) (previous : Platform)
    (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) previous
        (some started, reached) =
      (fun r => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
          ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ r.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup
            (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
            (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
              p.profile.challenge p.candidate)
            key checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer
            reserveFrame erased helper writer)
          (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
            serverKeyId bounds .P
            (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit
              (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}))).run
          (pi false (trackedStart (KemSK := KemSK) (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started
            previous (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) reached)) := by
  have joined := program_join setup checks wire route source started.credential p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
      p.candidate)
    key t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      serverKeyId bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit
        (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}))
    false
    (trackedStart (KemSK := KemSK) (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started previous
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) reached)
  have flat := nested _ (CborRecordWorldSimulation.guarded setup
      (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route) id
    (tracked setup checks wire route source started.credential p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
        p.profile.challenge p.candidate)
      t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    (fun _ _ _ => rfl)
    (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      serverKeyId bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit
        (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}))
    ((started.frontend, previous), RegistrationNativePlatformG3UniformOpaqueNative.privateState none budget
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces)) reached
  simp only [id] at flat
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native_eq] at joined
  rw [← joined]
  simp only [trackedStart]
  rw [← flat]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage, RegistrationNativePlatformG3RecordCoupling.hidden,
    RegistrationNativePlatformSelectiveEntropyExecution.run, nativeAdversary, compile_map, codec_canonical,
    simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- Whole hidden-form join: `LorHiddenForm.after` over the eager table `table s key knownKeys nonces` is the actual startup from the initial World, followed on success by the public event of the warm native run from `pi false` of the post-startup tracked state, and by `false` on a failed startup. -/
theorem hidden_warm (budget : Budget) (t : Target budget)
    (p : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK) (s : Nat)
    (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce) (previous : Platform) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event
        budget t p (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) previous =
      (do
        let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
          (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
        match initialized.1 with
        | none => pure false
        | some started =>
          (fun r => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
              ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ r.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup
                (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
                (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
                (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
                  p.profile.challenge p.candidate)
                key checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer
                reserveFrame erased helper writer)
              (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
                serverKeyId bounds .P
                (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit
                  (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}))).run
              (pi false (trackedStart (KemSK := KemSK) (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started
                previous (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces)
                initialized.2))) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · rfl
  · exact stage_warm setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary event key budget t p s knownKeys nonces previous started reached

/-- The hidden-form stage after a successful startup, over the eager table `table s key knownKeys nonces`, is the public event of the key-free CTX client under the CTX source component, started from the startup components `frontBefore`, `closeBefore` and `initialComponent`, for any slot tracker. The premises are the existing configuration resources of `WarmNetworkSource.network_source`. -/
theorem stage_ctx (budget : Budget) (t : Target budget)
    (p : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK) (s : Nat)
    (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce) (previous : Platform)
    (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (placeholder : ratchet.RatchetMaterial)
    (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) previous
        (some started, reached) =
      (fun result => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
          ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1.1.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
            RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks (RegistrationNativeWire.ledgerCodec wire)
            route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
            (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
              p.profile.challenge p.candidate)
            nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            s knownKeys placeholder serverKeyId bounds bit (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩)
            {} (frontBefore started previous)
            (closeBefore (KemSK := KemSK) (none : RegistrationNativeKemSwitchSource.Phase) reached) tracker)).run
          (initialComponent reached) := by
  rw [stage_warm]
  exact (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.network_start (setup := setup) (checks := checks)
    (wire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (route := route) (source := source)
    (serverKeyId := serverKeyId) (view := view) (failure := failure) (allocation := allocation)
    (reserveRegistration := reserveRegistration) (reservePeer := reservePeer) (reserveFrame := reserveFrame) (erased := erased)
    (helper := helper) (writer := writer) (bounds := bounds) (bit := bit) (event := event)
    (codec := RegistrationNativeWire.ledgerCodec wire) (sign := RegistrationNativeMldsa.owned source started.credential)
    (seed := p.seed) (scalar := p.scalar) (candidate := p.candidate)
    (provider := RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
      p.profile.challenge p.candidate)
    (key := key) (selectedOwner := t.2.val) (selectedAccept := t.1.val) (placeholder := placeholder)
    (work := adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) (monitor := {})
    budget (none : RegistrationNativeKemSwitchSource.Phase) started previous s knownKeys nonces reached converted length tracker
    ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩).symm

/-- Whole hidden-form join in CTX-client form: `LorHiddenForm.after` over `table s key knownKeys nonces` is the actual startup followed on success by the public event of the key-free CTX client from the startup components, and by `false` on a failed startup. -/
theorem hidden_ctx (budget : Budget) (t : Target budget)
    (p : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK) (s : Nat)
    (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce) (previous : Platform)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (placeholder : ratchet.RatchetMaterial)
    (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event
        budget t p (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) previous =
      (do
        let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
          (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
        match initialized.1 with
        | none => pure false
        | some started =>
          (fun result => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
              ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1.1.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
                RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
              (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks (RegistrationNativeWire.ledgerCodec wire)
                route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
                (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
                (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
                  p.profile.challenge p.candidate)
                nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
                s knownKeys placeholder serverKeyId bounds bit
                (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩)
                {} (frontBefore started previous)
                (closeBefore (KemSK := KemSK) (none : RegistrationNativeKemSwitchSource.Phase) initialized.2) tracker)).run
              (initialComponent initialized.2)) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · rfl
  · exact stage_ctx setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary event key budget t p s knownKeys nonces previous started reached converted length
      placeholder tracker

end Hidden

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.query_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.query_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.program_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.program_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.stage_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.stage_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.hidden_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.hidden_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.stage_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.stage_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.hidden_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.hidden_ctx
