-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointControllers

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Whole-family compilation names only the original entry misses. State and private sampler bookkeeping commute through arbitrary adaptive programs; actual callbacks and all concrete overflow outcomes remain unchanged under uniform interpretation. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- Combining the state and private sampler one query at a time is exactly the nested interpretation of the complete original free program, retaining every state coordinate. -/
theorem entry_point_run_nested {ι S A : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (work : OracleComp spec A) (before : S) (aux : EntryPointAux n) :
    (simulateQ (entryPointRunHandler impl) work).run (before, aux) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ entryPointLazy ((simulateQ impl work).run before)).run aux := by
  induction work using OracleComp.inductionOn generalizing before aux with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have head : (entryPointRunHandler impl query).run (before, aux) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ entryPointLazy ((impl query).run before)).run aux := rfl
    rw [head, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1.1 result.1.2 result.2

private theorem point_map_source {A B S : Type}
    (left : StateT S (OracleComp (EntryPointSpec n)) A)
    (right : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (same : simulateQ entryPointUniform (left.run before) = right.run before) (observe : A → B) :
    simulateQ entryPointUniform ((observe <$> left).run before) = (observe <$> right).run before := by
  simp only [StateT.run_map, simulateQ_map, same]

private theorem state_mapped_result {A B S : Type}
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (observe : A → B) (before : S) (result : B × S)
    (reached : result ∈ support ((observe <$> work).run before)) :
    ∃ original ∈ support (work.run before), result = (observe original.1, original.2) := by
  rw [StateT.run_map, support_map] at reached
  obtain ⟨original, supported, equal⟩ := reached
  exact ⟨original, supported, equal.symm⟩

private theorem point_forward_result {A S : Type}
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (aux : EntryPointAux n) (result : A × (S × EntryPointAux n))
    (reached : result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy (simulateQ entryPointEnv (work.run before))).run aux)) :
    ∃ original ∈ support (work.run before), result = (original.1, (original.2, aux)) := by
  rw [entry_point_lazy_env] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨original, supported, equal⟩ := reached
  exact ⟨original, supported, equal.symm⟩

private theorem point_action_map {A B S : Type}
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (observe : A → B) (before : S) (aux : EntryPointAux n) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ entryPointLazy ((observe <$> work).run before)).run aux =
      (fun result => (observe result.1, result.2)) <$>
        ((fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ entryPointLazy (work.run before)).run aux) := by
  simp only [StateT.run_map, simulateQ_map, Functor.map_map]

private theorem point_map_projection {A B S : Type}
    (work : StateT S (OracleComp (EntryPointSpec n)) A)
    (original : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (observe : A → B) (before : S) (aux : EntryPointAux n)
    (same : Prod.fst <$> (simulateQ entryPointLazy (work.run before)).run aux = original.run before) :
    Prod.fst <$> (simulateQ entryPointLazy ((observe <$> work).run before)).run aux = (observe <$> original).run before := by
  simp only [StateT.run_map, simulateQ_map, Functor.map_map]
  rw [← same]
  simp only [Functor.map_map]

private theorem point_mapped_result {A B S : Type}
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (observe : A → B) (before : S) (aux : EntryPointAux n)
    (result : B × (S × EntryPointAux n))
    (reached : result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy ((observe <$> work).run before)).run aux)) :
    ∃ original ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ entryPointLazy (work.run before)).run aux),
      result = (observe original.1, original.2) := by
  rw [point_action_map, support_map] at reached
  obtain ⟨original, supported, equal⟩ := reached
  exact ⟨original, supported, equal.symm⟩

section AcceptLive
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

private theorem accept_point_live
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
    (oldGood : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (packet : registration.InitPacket) (before : State n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RustM (Option Nat) × (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((simulateQ (entryPointRunHandler
      (entryPointAcceptHandler source hmac old crypto verify reserve))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (before, aux))) :
    EntryPointInvariant result.2.1 result.2.2 ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1 := by
  have actual := entry_point_accept_lazy source hmac old crypto verify reserve packet before aux holds
  refine ⟨actual.2 result reached, ?_⟩
  have projected : (result.1, result.2.1) ∈ support (Prod.map id Prod.fst <$>
      (simulateQ (entryPointRunHandler (entryPointAcceptHandler source hmac old crypto verify reserve))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (before, aux)) := by
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  rw [actual.1] at projected
  exact (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_accept_step source hmac old crypto verify reserve
    oldGood packet before live (result.1, result.2.1) projected).1

end AcceptLive

section Family
open BeaconcryptCore.Refinement
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (hide : State n mlSource KemSK P → Key → Option (Slot n)) (exposed : Bool)

/-- The actual raw family keeps its original parsers, reply maps and all other callbacks. Only original Accept and Finish misses use the checked point-naming controllers. -/
noncomputable def entryPointFamily : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
    (StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)))
  | .inl (.inr (.accept raw)) =>
      match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => pure none
      | some packet => RegistrationNativeRawAdapter.resultOption <$>
          entryPointAccept setup.source setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
              selected pairs publicKey challenge exposed)
            setup.source.crypto mlSource.verify reserveRegistration packet
  | .inl (.inr (.finish owner raw)) => RegistrationNativeRawAdapter.resultOption <$>
      entryPointFinish hide setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
  | query => entryPointLift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
      reserveRegistration reservePeer erased helper hide exposed query)

local notation "pointF" => entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
  allocation reserveRegistration reservePeer erased helper hide exposed
local notation "actualF" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
  setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
  reserveRegistration reservePeer erased helper hide exposed

/-- Uniform interpretation of the named misses gives every original raw family callback, with its exact parser, return map and complete reached state. -/
theorem entry_point_family_source (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((pointF query).run before) = (actualF query).run before := by
  rcases query with (coin | query) | query
  · exact entry_point_env_source _
  · cases query
    case accept raw =>
      unfold entryPointFamily RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      dsimp only
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => rfl
      | some packet =>
        exact point_map_source _ _ before
          (entry_point_accept_source setup.source setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
              selected pairs publicKey challenge exposed)
            setup.source.crypto mlSource.verify reserveRegistration packet before) RegistrationNativeRawAdapter.resultOption
    case finish owner raw =>
      unfold entryPointFamily RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      dsimp only
      exact point_map_source _ _ before
        (entry_point_finish_source hide setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
          setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
          (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) before)
        RegistrationNativeRawAdapter.resultOption
    all_goals exact entry_point_env_source _
  · exact entry_point_env_source _

/-- Naming actual misses and interpreting them uniformly gives the complete literal original family program for every adaptive client. -/
theorem entry_point_family_program_source {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((simulateQ pointF work).run before) = (simulateQ actualF work).run before :=
  simulateQ_StateT_compose pointF entryPointUniform actualF
    (entry_point_family_source setup checks representation created selected pairs publicKey challenge writer credential view failure
      allocation reserveRegistration reservePeer erased helper hide exposed) work before

omit primitive in
/-- Actual World quiet callbacks retain the memo and live-token store while keeping all their original core effects and provider changes. -/
theorem world_quiet_point_invariant (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet
      setup checks representation created selected pairs publicKey challenge writer query rootFree).run before)) :
    EntryPointInvariant result.2 aux ∧ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet at reached
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, support_map] at reached
  obtain ⟨core, _, equal⟩ := reached
  cases equal
  refine ⟨entry_point_invariant_frame before _ aux holds rfl rfl, ?_⟩
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refs before _
    ⟨rfl, fun _ present => present⟩ live


section ConcreteControllers
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

private theorem family_point_keeps (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((entryPointRunHandler pointF query).run (before, aux))) :
    EntryPointInvariant result.2.1 result.2.2 ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1 := by
  change result ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ entryPointLazy ((pointF query).run before)).run aux) at reached
  rcases query with (coin | query) | query
  · obtain ⟨original, supported, equal⟩ := point_forward_result _ before aux result reached
    cases equal
    exact world_quiet_point_invariant setup checks representation created selected pairs publicKey challenge writer
      (.inl (.inl coin)) trivial before aux holds live original supported
  · cases query
    case accept raw =>
      unfold entryPointFamily at reached
      dsimp only at reached
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none =>
        simp only [parsed] at reached
        cases reached
        exact ⟨holds, live⟩
      | some packet =>
        rw [parsed] at reached
        obtain ⟨original, supported, equal⟩ := point_mapped_result _ _ before aux result reached
        cases equal
        change original ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
          (simulateQ entryPointLazy ((simulateQ (entryPointAcceptHandler setup.source setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
              selected pairs publicKey challenge exposed) setup.source.crypto mlSource.verify reserveRegistration)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)).run aux) at supported
        rw [← entry_point_run_nested] at supported
        exact accept_point_live setup.source setup.hmac _ setup.source.crypto mlSource.verify reserveRegistration
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_old setup checks representation created.seed
            selected pairs publicKey challenge exposed) packet before aux holds live original supported
    case finish owner raw =>
      unfold entryPointFamily at reached
      dsimp only at reached
      obtain ⟨original, supported, equal⟩ := point_mapped_result _ _ before aux result reached
      cases equal
      change original ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
        (simulateQ entryPointLazy ((simulateQ (entryPointFinishHandler hide setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
          setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
          (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)))
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run before)).run aux) at supported
      rw [← entry_point_run_nested] at supported
      exact entry_point_finish_live hide setup.hmac _ setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
        before aux holds live original supported
    case build session payload =>
      obtain ⟨original, supported, equal⟩ := point_forward_result _ before aux result reached
      cases equal
      obtain ⟨built, builtReached, equal⟩ := state_mapped_result
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure allocation erased
          reservePeer helper writer setup.hmac session
          (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))
        (fun r => RegistrationNativeRawAdapter.responseOption
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply r)) before original supported
      cases equal
      exact world_build_point_invariant hide setup credential view failure allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) before aux holds live built builtReached
    all_goals
      obtain ⟨original, supported, equal⟩ := point_forward_result _ before aux result reached
      cases equal
      refine world_quiet_point_invariant setup checks representation created selected pairs publicKey challenge writer
        _ ?_ before aux holds live original supported
      trivial
  · cases query <;>
      obtain ⟨original, supported, equal⟩ := point_forward_result _ before aux result reached
    all_goals
      cases equal
      refine world_quiet_point_invariant setup checks representation created selected pairs publicKey challenge writer
        _ ?_ before aux holds live original supported
      trivial

private theorem family_point_source (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux) :
    Prod.map id Prod.fst <$> (entryPointRunHandler pointF query).run (before, aux) = (actualF query).run before := by
  rw [point_run_projection]
  rcases query with (coin | query) | query
  · exact point_lift_projection _ before aux
  · cases query
    case accept raw =>
      unfold entryPointFamily RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      dsimp only
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => rfl
      | some packet =>
        apply point_map_projection _ _ _ before aux
        have projected := (entry_point_accept_lazy setup.source setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
            selected pairs publicKey challenge exposed) setup.source.crypto mlSource.verify reserveRegistration packet before aux holds).1
        rw [entry_point_run_nested] at projected
        simpa only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta, entryPointAccept] using projected
    case finish owner raw =>
      unfold entryPointFamily RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      dsimp only
      apply point_map_projection _ _ _ before aux
      have projected := (entry_point_finish_lazy hide setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) before aux holds).1
      rw [entry_point_run_nested] at projected
      simpa only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta, entryPointFinish] using projected
    all_goals exact point_lift_projection _ before aux
  · exact point_lift_projection _ before aux

end ConcreteControllers

/-- The complete arbitrary adaptive raw family has the exact original full result and entry state after removing only the private sampler bookkeeping. Every supported result retains the internal memo/allocator invariant and live-token coverage. -/
theorem entry_point_family_lazy {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler pointF) work).run (before, aux) =
      (simulateQ actualF work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler pointF) work).run (before, aux)),
      EntryPointInvariant result.2.1 result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1 := by
  have preserves : ∀ query current,
      (EntryPointInvariant current.1 current.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs current.1) →
      ∀ result ∈ support ((entryPointRunHandler pointF query).run current),
        EntryPointInvariant result.2.1 result.2.2 ∧
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1 := by
    intro query current prior result reached
    exact family_point_keeps setup checks representation created selected pairs publicKey challenge writer credential view failure
      allocation reserveRegistration reservePeer erased helper hide exposed query current.1 current.2 prior.1 prior.2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (entryPointRunHandler pointF) actualF
      (fun state => EntryPointInvariant state.1 state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1) Prod.fst preserves
      (fun query current prior => family_point_source setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper hide exposed query current.1 current.2 prior.1)
      work (before, aux) ⟨holds, live⟩
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryPointRunHandler pointF)
      (fun state => EntryPointInvariant state.1 state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1) preserves work (before, aux) ⟨holds, live⟩

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_run_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_run_nested

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_run_nested includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointRunHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFamily

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFamily includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointAccept, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinish]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_quiet_point_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_quiet_point_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_quiet_point_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_lazy, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_live, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_point_invariant]
