-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution
/-! Join state map and startup alignment for the initial-payload left-or-right bound.

The hidden game normal form (`InitialPayloadLorHiddenForm.stage`) runs the literal selective-entropy execution from a tracked state `SelectiveEntropyEnvironment.State × PqxdhRecordLiftWorld.State`: the public frontend with the platform state, the selective hidden-interpreter state, and the genuine protocol World with its analysis counters. The key-free warm native dictionary (`InitialPayloadWarmFrontendQueries.native`), from which the CTX client of `InitialPayloadWarmNetworkSource.network_source` is built, runs from `InitialPayloadWarmOtherSource.State`: the frontend paired with a private stop flag, the same hidden-interpreter state, the counter-free World `InitialPayloadKnownWorld.State` and the hash cache.

`pi stop` maps the tracked state to the warm state. It clears only the write-only record-request journal of the frontend (`WarmFrontendFinish.cleanLocal`), attaches the constant stop flag `stop`, keeps the hidden-interpreter state unchanged, and replaces the World by its counter erasure together with its cache (`proj`). The direction (tracked to warm) is the one fixed by SPIKE-H4; the later join modules prove that every callback commutes with `pi`.

`trackedStart` is the tracked state that `stage` hands to the execution after a successful startup `(some started, reached)`: the startup frontend and the previous platform, the cold G3 private state over the eager material table, and the reached World (`stage_start`). `startup_state` shows that, over the eager table `WarmMaterialJournal.table s key knownKeys nonces`, `pi false` of this state is exactly the start state `project (frontBefore, embed (table s key knownKeys nonces) (closeBefore, initialComponent))` of `network_source`, for the explicit `frontBefore`, `closeBefore` and `initialComponent` defined here from the startup result. `ordinary_project` identifies the backend part with `FrontendOrdinarySource.project`, and `pi_restore` records that `pi` does not read the World analysis counters (`KnownWorldExecution.restore`). `network_start` restates `network_source` with its warm run started from `pi false` of the post-startup tracked state; its two premises (`Conversion view`, `AeadLength`) are the existing configuration resources of `network_source`. Every other statement is a definitional equality with no hypothesis; there is no loss term and no cryptographic premise. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)

variable {n : Nat} {I KemSK ProviderState Platform E A : Type} {base : OracleSpec I}

/-- The tracked state of the hidden game: selective-entropy environment state and the genuine protocol World. -/
abbrev TState (n : Nat) (KemSK ProviderState Platform : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformSelectiveEntropyEnvironment.State n KemSK ProviderState Platform source × PqxdhRecordLiftWorld.State n

/-- The warm native state: frontend with the private stop flag, hidden-interpreter state, counter-free World and hash cache. -/
abbrev CState (n : Nat) (KemSK ProviderState Platform : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState Platform source

/-- World projection: erase the analysis counters and keep the hash cache. -/
def proj (world : PqxdhRecordLiftWorld.State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRomAuth.CtxRO.QueryCache :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase world, world.primitive.2)

/-- The join state map from the tracked state to the warm native state, for the constant private stop flag `stop`. -/
def pi {source : RegistrationNativeMldsa.Source} (stop : Bool) (x : TState n KemSK ProviderState Platform source) :
    CState n KemSK ProviderState Platform source :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (x.1.1, stop), (x.1.2, proj x.2))

/-- The tracked state after a successful startup: startup frontend, previous platform, cold G3 private state over `materials`, reached World. -/
noncomputable def trackedStart {source : RegistrationNativeMldsa.Source} (budget : Budget) (providerState : ProviderState)
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    TState (budget.cap 4 + budget.cap 5) KemSK ProviderState Platform source :=
  (((started.frontend, previous),
    RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) providerState budget materials), reached)

/-- The warm frontend start state computed from the startup result: startup frontend, previous platform, stop flag cleared. -/
def frontBefore {source : RegistrationNativeMldsa.Source} (started : RegistrationNativePublicStartup.Started source)
    (previous : Platform) : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source Platform :=
  ((started.frontend, previous), false)

/-- The warm closure start state computed from the startup result: the initial masked backend and the counter-free reached World. -/
def closeBefore (providerState : ProviderState) (reached : PqxdhRecordLiftWorld.State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial providerState,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase reached)

/-- The initial CTX source component computed from the startup result: the initial source with the reached hash cache. -/
def initialComponent (reached : PqxdhRecordLiftWorld.State n) : AdaptiveCtxDynamicKnownKeys.SourceState :=
  { AdaptiveCtxDynamicKnownKeys.initialSource with cache := reached.primitive.2 }

/-- `pi` maps the post-startup tracked state over any material table to the warm start state built from that table. -/
theorem startup_state_materials {source : RegistrationNativeMldsa.Source} (budget : Budget) (providerState : ProviderState)
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    pi false (trackedStart (KemSK := KemSK) budget providerState started previous materials reached) =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project
        (frontBefore started previous,
          RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed materials
            (closeBefore providerState reached, initialComponent reached)) := rfl

/-- Startup alignment: over the eager table `table s key knownKeys nonces`, `pi false` of the post-startup tracked state is the start state of `WarmNetworkSource.network_source`. -/
theorem startup_state {source : RegistrationNativeMldsa.Source} (budget : Budget) (providerState : ProviderState)
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform)
    (s : Nat) (key : CtxRomAuth.CtxKey) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    pi false (trackedStart (KemSK := KemSK) budget providerState started previous
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) reached) =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project
        (frontBefore started previous,
          RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed
            (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces)
            (closeBefore providerState reached, initialComponent reached)) :=
  startup_state_materials budget providerState started previous _ reached

/-- The backend part of the mapped post-startup state is the ordinary-source projection of the warm closure start state. -/
theorem ordinary_project {source : RegistrationNativeMldsa.Source} (stop : Bool) (budget : Budget) (providerState : ProviderState)
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    (pi stop (trackedStart (KemSK := KemSK) budget providerState started previous materials reached)).2 =
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.project materials
        (closeBefore providerState reached, initialComponent reached) := rfl

/-- `pi` does not read the World analysis counters: restoring the World from its counter erasure and cache leaves the image unchanged. -/
theorem pi_restore {source : RegistrationNativeMldsa.Source} (stop : Bool)
    (environment : RegistrationNativePlatformSelectiveEntropyEnvironment.State n KemSK ProviderState Platform source)
    (world : PqxdhRecordLiftWorld.State n) :
    pi stop (environment, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore
        (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase world) world.primitive.2) =
      pi stop (environment, world) := rfl

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (event : PublicResult A → Bool)

/-- After a successful startup `(some started, reached)`, the hidden-form stage runs the literal selective-entropy execution from `trackedStart` (provider state `none`) under the guarded World. -/
theorem stage_start (budget : Budget) (t : Target budget)
    (p : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p materials
        previous (some started, reached) =
      (fun result => event (publicResult result.1.1.1)) <$>
        RegistrationNativePlatformG3RecordCoupling.hidden setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
          (RegistrationNativePlatformSelectiveEntropyExecution.run setup checks wire source started.credential p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
              p.profile.challenge p.candidate)
            t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds .P
            (nativeAdversary bit adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩)
            (trackedStart (KemSK := KemSK) (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started previous
              materials reached).1)
          (trackedStart (KemSK := KemSK) (ProviderState := RegistrationNativeKemSwitchSource.Phase) (Platform := Platform) budget none
            started previous materials reached).2 := rfl

/-- After a failed startup the hidden-form stage returns `false`. -/
theorem stage_failed (budget : Budget) (t : Target budget)
    (p : RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p materials
        previous (none, reached) = pure false := rfl

section Network
variable {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)

/-- `WarmNetworkSource.network_source` at the start components of this module: the key-free CTX client started from `frontBefore`, `closeBefore` and `initialComponent` has the same network observation as the warm native dictionary run from `pi false` of the post-startup tracked state. The two premises are the existing configuration resources of `network_source`. -/
theorem network_start (budget : Budget) (providerState : ProviderState) (started : RegistrationNativePublicStartup.Started source)
    (previous : Platform) (s : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker (budget.cap 4 + budget.cap 5))
    (publication : RegistrationNativeExperiment.Public) :
    (fun result => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication result.1.1.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
            RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate
            provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            s knownKeys placeholder serverKeyId bounds bit work monitor (frontBefore started previous) (closeBefore providerState reached)
            tracker)).run (initialComponent reached) =
      (fun result => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication result.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar
            candidate provider key checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer)
          (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
            (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run
          (pi false (trackedStart (KemSK := KemSK) budget providerState started previous
            (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) reached)) := by
  rw [startup_state]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.network_source setup checks codec route wire source sign seed
    scalar candidate provider nonces key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer s knownKeys placeholder serverKeyId bounds bit work monitor (frontBefore started previous)
    (closeBefore providerState reached) converted length tracker (initialComponent reached) publication event

end Network

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.TState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.TState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.CState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.CState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.proj

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.closeBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.closeBefore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.startup_state_materials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.startup_state_materials

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.startup_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.startup_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.ordinary_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.ordinary_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.stage_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.stage_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.stage_failed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.stage_failed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.network_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.network_start
