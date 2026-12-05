-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgePeer
/-! Per-native-query step summaries of the decorated known environment for the Bridge invariant (A-FA-17 step V3).

A native environment command run against the guarded record World is the decorated environment step run against the World effect interpreter (`native_env_run`). The decorated step lowers the command to at most one low query and runs it through `ghostAnnotated`/`ghostServiceA`/`ghostTemplate`. For a Build, the decorated template runs the known World Build and logs through `buildNote`; a published reply grants its key ID in the sense of `Grants` (`ghost_build_grants`, `step_build_grants`), hence at the native level the published key ID was vacant before the query and is installed after it (`native_build_grants`). Every native query only grows the record World peer table (`native_mono`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (WorldSpec EnvEffects)
open RegistrationNativeEntropyInterface (Environment)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA slotOf)

variable {n : Nat}

/-! ## Bare support -/

/-- Simulating through query-lifting handlers only shrinks the support. -/
theorem support_simulate_subset {ι ι' α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (oa : OracleComp spec α) : support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
      intro x hx
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        mem_support_bind_iff] at hx ⊢
      obtain ⟨u, -, hu⟩ := hx
      exact ⟨u, OracleComp.mem_support_query t u, ih u hu⟩

/-- A run of a decorated computation updates the log from the pre-state and the reply. -/
theorem tap_support {σ L α : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
    (work : StateT σ m α) (note : σ → α → L → L) (s : σ × L) (y : α × σ × L)
    (hy : y ∈ support ((tap work note).run s)) : ∃ r ∈ support (work.run s.1), y = (r.1, (r.2, note s.1 r.1 s.2)) := by
  change y ∈ support ((fun r => (r.1, (r.2, note s.1 r.1 s.2))) <$> work.run s.1) at hy
  rw [support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact ⟨r, hr, rfl⟩

/-- Log growth by owner entries of one owner index: no entry is removed, and every new entry is an install of that owner. -/
def OwnerGrowth (index : Nat) (log log' : Log n) : Prop :=
  (∀ install ∈ log, install ∈ log') ∧ ∀ install ∈ log', install ∈ log ∨ install.handle = .owner index

theorem ownerGrowth_refl (index : Nat) (log : Log n) : OwnerGrowth index log log :=
  ⟨fun _ mem => mem, fun _ mem => .inl mem⟩

theorem ownerGrowth_trans (index : Nat) (a b c : Log n) (first : OwnerGrowth index a b) (second : OwnerGrowth index b c) :
    OwnerGrowth index a c := by
  refine ⟨fun install mem => second.1 _ (first.1 _ mem), fun install mem => ?_⟩
  rcases second.2 install mem with old | owner
  · exact first.2 install old
  · exact .inr owner

/-- Log growth by owner entries only: no entry is removed, and every new entry is an owner install. -/
def Grow (log log' : Log n) : Prop :=
  (∀ install ∈ log, install ∈ log') ∧ ∀ install ∈ log', install ∈ log ∨ ∃ owner, install.handle = .owner owner

theorem grow_refl (log : Log n) : Grow log log := ⟨fun _ mem => mem, fun _ mem => .inl mem⟩

theorem grow_of_owner (index : Nat) (log log' : Log n) (grown : OwnerGrowth index log log') : Grow log log' := by
  refine ⟨grown.1, fun install mem => ?_⟩
  rcases grown.2 install mem with old | owner
  · exact .inl old
  · exact .inr ⟨index, owner⟩

/-! ## Native queries against the World -/

section Native
variable {E Failure ι KemSK Reader Response : Type} {base : OracleSpec ι}

/-- Every native query only grows the record World peer table. -/
theorem native_mono (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RegistrationNativeInterface.Spec.Domain) (x : E × World n) (y)
    (hy : y ∈ support ((nativeJoint env reserve
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) query).run x)) :
    PeerMono x.2 y.2.2 := by
  simp only [nativeJoint, StateT.run_mk, support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact world_run_mono setup codec route _ x.2 r hr

/-- A native Build, run against the guarded record World, is the environment Build step run against the World effect interpreter. -/
theorem native_build_run (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (session : Nat) (payload : Option Pqxdh.Bytes) (x : E × World n) :
    (nativeJoint env reserve (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (.inr (.build session payload))).run x =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
        ((env.step ⟨.build session payload, trivial⟩).run x.1)).run x.2 := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
    ((RegistrationNativeEntropyWorld.environmentStep env ⟨.build session payload, trivial⟩ >>= fun reply =>
      (pure reply : StateT E (OracleComp (WorldSpec n)) _)).run x.1)).run x.2 = _
  rw [bind_pure]
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
    (simulateQ PqxdhRecordLiftInterface.effectLift ((env.step ⟨.build session payload, trivial⟩).run x.1))).run x.2 = _
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_lift]

/-- The environment coordinate of a native query run against a World is reachable in the bare native query. -/
theorem native_bare (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    {W : Type} (world : QueryImpl (WorldSpec n) (StateT W ProbComp)) (query : RegistrationNativeInterface.Spec.Domain)
    (x : E × W) (y) (hy : y ∈ support ((nativeJoint env reserve world query).run x)) :
    (y.1, y.2.1) ∈ support ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run x.1) := by
  simp only [nativeJoint, StateT.run_mk, support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact support_simulateQ_run'_subset world _ x.2 (by
    rw [StateT.run'_eq, support_map]
    exact ⟨r, hr, rfl⟩)

end Native

/-- The Build frontend publishes only after moving a live token out of the store. -/
theorem frontend_taken {ι S Encoded : Type} {spec : OracleSpec ι}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT S (OracleComp spec)))
    (pin : session.ServerAuthenticationPin →
      StateT S (OracleComp spec) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S (OracleComp spec) Bool) (present : U64 → StateT S (OracleComp spec) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service (StateT S (OracleComp spec)) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (fs : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (ps : S) (f)
    (hf : f ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present
      service handle application).run fs).run ps))
    (published : ∃ keyId encoded, f.1.1 = .ok (some (keyId, encoded))) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle fs).1 = some ready := by
  change f ∈ support (((match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle fs with
    | (none, current) => pure (.ok none, current)
    | (some ready, current) => match application with
      | none => pure (.ok none, current)
      | some application => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present
          service ready application).run current : StateT S (OracleComp spec) _)).run ps) at hf
  rcases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle fs with ⟨moved, current⟩
  rw [taken] at hf
  cases moved with
  | none =>
      simp only [StateT.run_pure, mem_support_pure_iff] at hf
      subst hf
      obtain ⟨keyId, encoded, same⟩ := published
      cases same
  | some ready => exact ⟨ready, rfl⟩

/-! ## Quiet native queries -/

section Quiet
variable {P KemSK Failure : Type} {mlSource : RegistrationNativeMldsa.Source}

/-- Native queries that never reach the environment step: coins, record sends and receives, public hash. -/
def NonEnv : RegistrationNativeInterface.Spec.Domain → Prop
  | .inl _ => True
  | .inr (.serverSend _ _) => True
  | .inr (.serverRaw _) => True
  | .inr (.beaconSend _ _) => True
  | .inr (.beaconRaw _ _) => True
  | .inr (.hash _) => True
  | _ => False

/-- The platform-only reservation step on the log-extended environment state changes only the platform coordinate. -/
theorem gate_state {A : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (size : A → Nat)
    (output : Option A) (s : EA n mlSource KemSK P × Log n) (z)
    (hz : z ∈ support ((RegistrationNativePlatformOrdinaryGate.gate (ghostReserve reserveFrame) size output).run s)) :
    ∃ platform, z.2 = ({ s.1 with entry := { s.1.entry with platform := platform } }, s.2) := by
  cases output with
  | none =>
      simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      exact ⟨s.1.entry.platform, rfl⟩
  | some value =>
      simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨r, hr, hz⟩ := hz
      have reserved : ∃ platform, r.2 = ({ s.1 with entry := { s.1.entry with platform := platform } }, s.2) := by
        simp only [ghostReserve, RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA, StateT.run,
          Functor.map_map, support_map] at hr
        obtain ⟨q, -, rfl⟩ := hr
        exact ⟨q.2, rfl⟩
      obtain ⟨platform, same⟩ := reserved
      refine ⟨platform, ?_⟩
      split at hz <;> simp only [StateT.run_pure, mem_support_pure_iff] at hz <;> subst hz <;> exact same

/-- A quiet native query changes the log-extended environment state at most in its platform coordinate. -/
theorem native_quiet_state (env : Environment n (EA n mlSource KemSK P × Log n))
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (quiet : NonEnv query) (e : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((RegistrationNativePlatformGatedNativeEntropy.native env (ghostReserve reserveFrame) query).run e)) :
    ∃ platform, y.2 = ({ e.1 with entry := { e.1.entry with platform := platform } }, e.2) := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
      RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
      pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact ⟨e.1.entry.platform, rfl⟩
  · cases command
    all_goals first
      | exact absurd quiet id
      | (simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
          RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
          pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hy
         obtain ⟨a, -, rfl⟩ := hy
         exact ⟨e.1.entry.platform, rfl⟩)
      | (simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
          RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
          mem_support_bind_iff] at hy
         obtain ⟨a, -, hy⟩ := hy
         exact gate_state reserveFrame _ _ e y (support_simulate_subset _ _ hy))

end Quiet

/-! ## The decorated Build step -/

section Step
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι P KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- Grant of a native Build reply: a published response grants its key ID. -/
def ResponseGrant (reply : Option PqxdhServerRegistrationPublication.Response) (keyId : U64) : Prop :=
  ∃ response, reply = some response ∧ response.keyId = keyId

/-- The decorated template Build grants exactly the key ID of its published response. -/
theorem ghost_build_grants (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (s : State n mlSource KemSK P × Log n) :
    Grants ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.build session payload))))).run s) (fun p keyId => ResponseGrant p.1 keyId) := by
  change Grants ((fun r => (r.1, (r.2, buildNote session s.1 r.1 s.2))) <$>
    ((fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
      build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1) _
  apply grants_map
  rw [StateT.run_map]
  apply grants_map
  apply grants_weaken _ _ _ (build_grants setup credential view failure allocation erased reservePeer helper writer setup.hmac
    session _ s.1)
  intro q keyId granted
  obtain ⟨response, same, key⟩ := granted
  rcases q with ⟨reply, after⟩
  rcases reply with (_ | ⟨kid, bytes⟩) | error | _
  · simp [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply] at same
  · simp [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply] at same
    subst same
    refine ⟨bytes, ?_⟩
    simp only at key
    subst key
    rfl
  · simp [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply] at same
  · simp [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply] at same

/-- The decorated environment Build step grants exactly the key ID of its published response. -/
theorem step_build_grants (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (session : Nat) (payload : Option Pqxdh.Bytes) (s : EA n mlSource KemSK P × Log n) :
    Grants ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared ⟨.build session payload, trivial⟩).run s)
      (fun p keyId => ResponseGrant p.1 keyId) := by
  have annotated : ∀ (session : Nat) (payload : Option (Slice U8)) (s : EA n mlSource KemSK P × Log n),
      Grants ((ghostAnnotated setup checks representation writer credential view failure allocation reserveRegistration
        reservePeer erased helper selectedAccept selected prepared (.inl (.inr (.build session payload)))).run s)
        (fun p keyId => ResponseGrant p.1 keyId) := by
    intro session payload s
    simp only [ghostAnnotated, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify, pure_bind, map_pure,
      bind_pure_comp]
    apply grants_map
    change Grants ((fun result => (result.1, ({ s.1 with entry := result.2.1 }, result.2.2))) <$>
      (ghostTemplate setup checks representation s.1.created selected prepared.pairs prepared.publicKey prepared.challenge
        writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept
        (.inl (s.1.entry.parsedAccepts, .inl (.inr (.build session payload))))).run (s.1.entry, s.2)) _
    apply grants_map
    exact ghost_build_grants setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper s.1.created selected prepared.pairs prepared.publicKey prepared.challenge selectedAccept
      s.1.entry.parsedAccepts session payload (s.1.entry, s.2)
  change Grants ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build session payload)))).run s) _
  cases payload with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      exact annotated session none s
  | some bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
      split
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
        exact annotated session _ s
      · simp only [simulateQ_pure, StateT.run_pure]
        exact grants_pure _ _ (fun keyId granted => by simp [ResponseGrant] at granted)

/-- F1 at the native level: a native Build of the decorated known environment, run against the guarded record World, publishes a key ID only if it was vacant before the query and is installed after it. -/
theorem native_build_grants {I KemSK' Reader Response Failure : Type} {base' : OracleSpec I}
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (setup' : PqxdhServerAuthExperiment.Setup base' KemSK') (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (session : Nat) (payload : Option Pqxdh.Bytes)
    (x : (EA n mlSource KemSK P × Log n) × World n) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup' codec route)
      (.inr (.build session payload))).run x))
    (keyId : U64) (granted : ResponseGrant y.1 keyId) : ¬ PeerSet x.2 keyId ∧ PeerSet y.2.2 keyId := by
  rw [native_build_run, support_map] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact step_build_grants setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared session payload x.1 x.2 r hr keyId granted

omit [AdapterSealPrimitive.Operations] in
/-- The decorated Finish adds only installs of its owner and removes none. -/
theorem ghost_finish_log (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (s : State n mlSource KemSK P × Log n) (y) (hy : y ∈ support ((ghostFinish setup.hmac old setup wire index packet).run s)) :
    OwnerGrowth index s.2 y.2.2 := by
  refine simulateQ_run_preserves_inv_of_query _ (fun s' => OwnerGrowth index s.2 s'.2) ?_ _ s (ownerGrowth_refl index s.2) y hy
  intro query s' held z hz
  obtain ⟨r, -, rfl⟩ := tap_support _ _ s' z hz
  refine ownerGrowth_trans index _ _ _ held ⟨fun install mem => ?_, fun install mem => ?_⟩
  · simp only [finishNote]
    split
    · exact List.mem_cons_of_mem _ mem
    · exact mem
  · simp only [finishNote] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr rfl
      · exact .inl mem
    · exact .inl mem

/-- Decomposition of one annotated low query: the decorated template query at the parsed-Accept ordinal on the entry coordinate and the log; only the archive of the environment coordinate changes besides the entry. -/
theorem annotated_support (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostAnnotated setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared query).run s)) :
    ∃ r ∈ support ((ghostTemplate setup checks representation s.1.created selected prepared.pairs prepared.publicKey
      prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (s.1.entry.parsedAccepts, query))).run (s.1.entry, s.2)),
      y.1 = r.1 ∧ y.2.1.entry = r.2.1 ∧ y.2.2 = r.2.2 ∧ y.2.1.created = s.1.created ∧ y.2.1.start = s.1.start := by
  simp only [ghostAnnotated, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify, pure_bind, map_pure,
    bind_pure_comp, support_map] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  change a ∈ support ((fun r => (r.1, ({ s.1 with entry := r.2.1 }, r.2.2))) <$>
    (ghostTemplate setup checks representation s.1.created selected prepared.pairs prepared.publicKey prepared.challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (s.1.entry.parsedAccepts, query))).run (s.1.entry, s.2)) at ha
  rw [support_map] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩

/-- A decorated template Build logs exactly through `buildNote`. -/
theorem template_log_build (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (s : State n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.build session payload))))).run s)) :
    y.2.2 = buildNote session s.1 y.1 s.2 := by
  obtain ⟨r, -, rfl⟩ := tap_support _ _ s y hy
  rfl

/-- Every decorated template query other than Build only adds owner installs to the log. -/
theorem template_log_grow (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (notBuild : ∀ ordinal session payload, query ≠ .inl (ordinal, .inl (.inr (.build session payload))))
    (s : State n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run s)) :
    Grow s.2 y.2.2 := by
  unfold ghostTemplate at hy
  split at hy
  · exact absurd rfl (notBuild _ _ _)
  · rw [StateT.run_map, support_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    exact grow_of_owner _ _ _ (ghost_finish_log setup _ _ _ _ s r hr)
  · obtain ⟨r, -, rfl⟩ := tap_support _ _ s y hy
    exact grow_refl _

omit [AdapterSealPrimitive.Operations] in
theorem buildNote_none (session : Nat) (e : State n mlSource KemSK P) (log : Log n) : buildNote session e none log = log := by
  unfold buildNote
  cases (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session e).1 <;> rfl

/-- A decorated environment Build step logs exactly through `buildNote` at the entry state before the step. -/
theorem step_log_build (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (session : Nat) (payload : Option Pqxdh.Bytes) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared ⟨.build session payload, trivial⟩).run s)) :
    y.2.2 = buildNote session s.1.entry y.1 s.2 := by
  have annotated : ∀ (payload : Option (Slice U8)) y, y ∈ support ((ghostAnnotated setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.build session payload)))).run s) → y.2.2 = buildNote session s.1.entry y.1 s.2 := by
    intro payload y hy
    obtain ⟨r, hr, reply, -, log, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ s y hy
    rw [log, reply]
    exact template_log_build setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper _ _ _ _ _ _ _ session payload _ r hr
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build session payload)))).run s) at hy
  cases payload with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
      exact annotated none y hy
  | some bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      split at hy
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
        exact annotated _ y hy
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
        subst hy
        exact (buildNote_none session s.1.entry s.2).symm

/-- A decorated environment step of any command other than Build only adds owner installs to the log. -/
theorem step_log_grow (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvQuery)
    (notBuild : ∀ session payload, command.val ≠ .build session payload) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared command).run s)) :
    Grow s.2 y.2.2 := by
  have annotated : ∀ (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain),
      (∀ session payload, query ≠ .inl (.inr (.build session payload))) → ∀ y, y ∈ support ((ghostAnnotated setup checks
        representation writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept
        selected prepared query).run s) → Grow s.2 y.2.2 := by
    intro query nb y hy
    obtain ⟨r, hr, -, -, log, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ s y hy
    rw [log]
    refine template_log_grow setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper _ _ _ _ _ _ _ (fun ordinal session payload same => ?_) _ r hr
    simp only [Sum.inl.injEq, Prod.mk.injEq] at same
    exact nb session payload same.2
  rcases command with ⟨command, environment⟩
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command))).run s) at hy
  cases command with
  | build session payload => exact absurd rfl (notBuild session payload)
  | _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      repeat' split at hy
      all_goals first
        | (simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
           subst hy
           exact grow_refl _)
        | (simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
           exact annotated _ (fun _ _ same => by simp at same) _ hy)

/-- A decorated environment Build step publishes only after moving a live token out of the entry state's store. -/
theorem step_build_taken (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (session : Nat) (payload : Option Pqxdh.Bytes) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared ⟨.build session payload, trivial⟩).run s))
    (response : PqxdhServerRegistrationPublication.Response) (published : y.1 = some response) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session s.1.entry).1 = some ready := by
  have annotated : ∀ (payload : Option (Slice U8)) y, y ∈ support ((ghostAnnotated setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.build session payload)))).run s) → y.1 = some response →
      ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session s.1.entry).1 =
        some ready := by
    intro payload y hy published
    obtain ⟨r, hr, reply, -, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ s y hy
    obtain ⟨t, ht, rfl⟩ := tap_support _ _ _ r hr
    change t ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
      build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1.entry) at ht
    rw [StateT.run_map, support_map] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    simp only [build, StateT.run, support_map] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    refine frontend_taken _ _ _ _ _ session _ s.1.entry.front _ f hf ?_
    rw [reply] at published
    rcases f with ⟨⟨reply', front'⟩, rest⟩
    rcases reply' with (_ | ⟨kid, bytes⟩) | error | _
    all_goals simp [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply] at published ⊢
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build session payload)))).run s) at hy
  cases payload with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
      exact annotated none y hy published
  | some bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      split at hy
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
        exact annotated _ y hy published
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
        subst hy
        cases published

/-- Native-level summary of a decorated Build query (any World): it logs exactly through `buildNote` at the entry state before the query, and a published reply has moved a live token. -/
theorem native_build_log {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (WorldSpec n) (StateT W ProbComp)) (session : Nat) (payload : Option Pqxdh.Bytes)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.build session payload))).run x)) :
    y.2.1.2 = buildNote session x.1.1.entry y.1 x.1.2 ∧
      ∀ response, y.1 = some response → ∃ ready,
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session x.1.1.entry).1 = some ready := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  have stepped := support_simulate_subset _ _ bare
  exact ⟨step_log_build setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared session payload x.1 _ stepped,
    fun response published => step_build_taken setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared session payload x.1 _ stepped response
      published⟩

/-- Every native query other than Build (any World) only adds owner installs to the log. -/
theorem native_log_grow {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (WorldSpec n) (StateT W ProbComp)) (query : RegistrationNativeInterface.Spec.Domain)
    (notBuild : ∀ session payload, query ≠ .inr (.build session payload))
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run x)) :
    Grow x.1.2 y.2.1.2 := by
  have bare := native_bare _ _ world _ x y hy
  by_cases quiet : NonEnv query
  · obtain ⟨platform, same⟩ := native_quiet_state _ reserveFrame query quiet x.1 _ bare
    have log : y.2.1.2 = x.1.2 := by
      have := congrArg Prod.snd same
      exact this
    rw [log]
    exact grow_refl _
  · rcases query with coin | command
    · exact absurd trivial quiet
    · cases command
      all_goals first
        | exact absurd trivial quiet
        | exact absurd rfl (notBuild _ _)
        | (simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
            RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
            StateT.run] at bare
           exact step_log_grow setup checks representation writer credential view failure allocation reserveRegistration
             reservePeer erased helper selectedAccept selected prepared _ (fun _ _ same => by simp at same) x.1 _
             (support_simulate_subset _ _ bare))

end Step

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.support_simulate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.support_simulate_subset

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerGrowth' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerGrowth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerGrowth_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerGrowth_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerGrowth_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerGrowth_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Grow' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Grow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grow_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grow_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grow_of_owner' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.grow_of_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_bare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_bare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_taken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.NonEnv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.NonEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gate_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gate_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_quiet_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_quiet_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ResponseGrant' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ResponseGrant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_build_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_build_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_build_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_build_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_grants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_grants

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.annotated_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.annotated_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_log_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_log_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_log_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_log_grow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildNote_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildNote_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_log_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_log_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_log_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_log_grow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_build_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_build_taken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_log_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_log_grow
