-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointInvariant

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The original entry controllers retain the internal named-draw sampler invariant through their actual side effects and storage branches. Live-token reference coverage is supplied internally when lifting to the complete environment. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (atomMessages)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem point_lift_supported {A : Type}
    (work : StateT (State n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n)
    (result : A × (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy (simulateQ entryPointEnv (work.run before))).run aux)) :
    ∃ original ∈ support (work.run before), result = (original.1, (original.2, aux)) := by
  rw [entry_point_lazy_env] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨original, supported, equal⟩ := reached
  exact ⟨original, supported, equal.symm⟩

section Side
variable (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)

private theorem side_point_invariant
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side
      crypto verify reserveRegistration query).run before)) : EntryPointInvariant result.2 aux := by
  cases query with
  | view =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, mem_support_pure_iff] at reached
    cases reached
    exact holds
  | tick =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, mem_support_pure_iff] at reached
    cases reached
    exact entry_point_invariant_frame before _ aux holds rfl rfl
  | pin =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, mem_support_pure_iff] at reached
    cases reached
    exact holds
  | authenticate pin packet =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, support_map] at reached
    obtain ⟨reply, _, equal⟩ := reached
    cases equal
    exact holds
  | reserve =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, support_map] at reached
    obtain ⟨reply, _, equal⟩ := reached
    cases equal
    exact entry_point_invariant_frame before _ aux holds rfl rfl

end Side

private theorem retained_point_invariant
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) :
    EntryPointInvariant result.2 aux := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual, StateT.run,
      mem_support_pure_iff] at reached
    cases reached
    exact holds
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual, StateT.run,
      mem_support_pure_iff] at reached
    cases reached
    exact holds
  | ok returned =>
    rcases returned with ⟨index, front⟩
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual, StateT.run,
      mem_support_pure_iff] at reached
    cases reached
    exact entry_point_invariant_frame before _ aux holds rfl rfl

section Accept
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
  (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
variable (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)

private theorem accept_point_keeps
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (current : State n mlSource KemSK P × EntryPointAux n) (holds : EntryPointInvariant current.1 current.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((entryPointRunHandler
      (entryPointAcceptHandler source hmac old crypto verify reserveRegistration) query).run current)) :
    EntryPointInvariant result.2.1 result.2.2 := by
  rcases current with ⟨before, aux⟩
  rcases query with (query | ready) | query
  · have loop := (entry_point_driver_lazy source hmac old
      (OracleComp.lift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.query query)) before aux holds).2
    simp only [simulateQ_spec_query] at loop
    exact loop result reached
  · obtain ⟨original, supported, equal⟩ := point_lift_supported
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserveRegistration (.inl (.inr ready))) before aux result reached
    cases equal
    change original ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) at supported
    exact retained_point_invariant ready before aux holds original
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support _ original supported)
  · obtain ⟨original, supported, equal⟩ := point_lift_supported
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserveRegistration (.inr query)) before aux result reached
    cases equal
    exact side_point_invariant crypto verify reserveRegistration query before aux holds original supported

private theorem accept_point_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (current : State n mlSource KemSK P × EntryPointAux n) (holds : EntryPointInvariant current.1 current.2) :
    Prod.map id Prod.fst <$> (entryPointRunHandler
      (entryPointAcceptHandler source hmac old crypto verify reserveRegistration) query).run current =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserveRegistration query).run current.1 := by
  rw [point_run_projection]
  rcases query with (query | ready) | query
  · have driver := (entry_point_driver_lazy source hmac old
      (OracleComp.lift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.query query)) current.1 current.2 holds).1
    simp only [simulateQ_spec_query] at driver
    rw [point_run_projection] at driver
    exact driver
  · exact point_lift_projection _ current.1 current.2
  · exact point_lift_projection _ current.1 current.2

/-- The complete original typed Accept controller has its exact full output and entry-state law after private sampler projection. Every actual side, replay/retention, failure and adaptive driver branch retains the internal invariant. -/
theorem entry_point_accept_lazy (packet : registration.InitPacket)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler
        (entryPointAcceptHandler source hmac old crypto verify reserveRegistration))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (before, aux) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
        source hmac old crypto verify reserveRegistration packet).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler
      (entryPointAcceptHandler source hmac old crypto verify reserveRegistration))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (before, aux)),
      EntryPointInvariant result.2.1 result.2.2 := by
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (entryPointRunHandler (entryPointAcceptHandler source hmac old crypto verify reserveRegistration))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac old crypto verify reserveRegistration)
      (fun state => EntryPointInvariant state.1 state.2) Prod.fst
      (accept_point_keeps source hmac old crypto verify reserveRegistration)
      (accept_point_source source hmac old crypto verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) (before, aux) holds
  · exact OracleComp.simulateQ_run_preserves_inv_of_query
      (entryPointRunHandler (entryPointAcceptHandler source hmac old crypto verify reserveRegistration))
      (fun state => EntryPointInvariant state.1 state.2)
      (accept_point_keeps source hmac old crypto verify reserveRegistration)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) (before, aux) holds

end Accept

private theorem entry_points_repeat (before after : State n mlSource KemSK P) (key : Key)
    (received : key ∈ before.inFlight) (flight : after.inFlight = key :: before.inFlight) :
    entryPoints after = entryPoints before := by
  unfold entryPoints
  rw [flight, List.reverse_cons, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomMessages_append]
  cases word : key.word with
  | literal value =>
    have single : atomMessages [key] = [] := by
      simp only [atomMessages, List.filterMap_cons, word, List.filterMap_nil]
    rw [single, List.append_nil]
  | atom =>
    have member : message key ∈ atomMessages before.inFlight.reverse :=
      List.mem_filterMap.mpr ⟨key, List.mem_reverse.mpr received, by simp only [word]⟩
    have single : atomMessages [key] = [message key] := by
      simp only [atomMessages, List.filterMap_cons, word, List.filterMap_nil]
    rw [single]
    simp [List.eraseDups_append, List.removeAll, member]

private theorem point_invariant_repeat (before after : State n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before aux) (entries : after.entries = before.entries)
    (key : Key) (received : key ∈ before.inFlight) (flight : after.inFlight = key :: before.inFlight) :
    EntryPointInvariant after aux := by
  have points := entry_points_repeat before after key received flight
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro reference member atom
    rw [flight] at member
    have prior : reference ∈ before.inFlight := by
      rcases List.mem_cons.mp member with same | prior
      · subst reference
        exact received
      · exact prior
    simpa only [entries] using holds.1 reference prior atom
  · intro point output found
    have cached : before.entries point = some output := by simpa only [entries] using found
    obtain ⟨reference, prior, atom, same⟩ := holds.2.1 point output cached
    exact ⟨reference, by rw [flight]; exact List.mem_cons_of_mem key prior, atom, same⟩
  · rw [points]
    exact holds.2.2.1
  · rw [points]
    exact holds.2.2.2

/-- Actual one-use handle consumption retains the complete sampler invariant and live-token coverage. Its repeated receipt is internally derived from the live store, including absent-token outcomes. -/
theorem take_point_invariant (handle : Nat) (before : State n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before) :
    EntryPointInvariant (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 aux ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 := by
  constructor
  · rcases RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_received handle before live with unchanged | ⟨key, flight, received⟩
    · exact entry_point_invariant_frame before _ aux holds rfl unchanged
    · exact point_invariant_repeat before _ aux holds rfl key received flight
  · exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_flight_refs before handle live

private theorem world_tail_flight_frame {A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : State n mlSource KemSK P) (result : A × State n mlSource KemSK P)
    (reached : result ∈ support ((fun result => (result.1,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
      work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before))) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightFrame before result.2 := by
  rw [support_map] at reached
  obtain ⟨tail, _, equal⟩ := reached
  cases equal
  exact ⟨rfl, fun _ present => present⟩

private theorem world_receive_flight_frame
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (result : Bool × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightFrame before result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run] at reached
  split at reached
  · cases cached : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, mem_support_pure_iff] at reached
      cases reached
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.remember_flight_frame _ output before
    | none =>
      simp only [cached, support_map] at reached
      obtain ⟨output, _, equal⟩ := reached
      cases equal
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.remember_flight_frame _ output before
  · rw [mem_support_pure_iff] at reached
    cases reached
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refl before

section FinishFlight
variable {ι : Type} {base : OracleSpec ι}
variable (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
  QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable (index : Nat) (packet : Option registration.ResponsePacket)

private theorem world_finish_query_flight_frame
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (before : State n mlSource KemSK P)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Range query ×
      State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
      hide hmac old setup wire index packet query).run before)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightFrame before result.2 := by
  rcases query with initial | ⟨owner, oneTime, query | ready⟩
  · cases initial
    exact world_tail_flight_frame
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet) before result reached
  · rcases query with selected | query
    · exact world_receive_flight_frame setup.source hmac selected before result reached
    · exact world_tail_flight_frame (old owner oneTime query) before result reached
  · exact world_tail_flight_frame
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot hide before ready)
        setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready))
      before result reached

/-- The actual World Finish preserves coverage of live Server-token references for arbitrary slot routing and original tail callbacks. This is derived from its concrete prefix/receive/old/post framing, without a ghost-mode restriction. -/
theorem world_finish_flight_refs (before : State n mlSource KemSK P)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RustM (Option Pqxdh.Bytes) × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish
      hide hmac old setup wire index packet).run before)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2 := by
  apply RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refs before result.2 ?_ live
  refine OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler hide hmac old setup wire index packet)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightFrame before) ?_
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client before
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refl before) result reached
  intro query current prior actual called
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_trans before current actual.2 prior
    (world_finish_query_flight_frame hide hmac old setup wire index packet query current actual called)

/-- Every supported compiled actual Finish result retains both the sampler invariant and live-token coverage. Coverage is transferred through the proved complete source projection, for arbitrary slot routing. -/
theorem entry_point_finish_live (before : State n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RustM (Option Pqxdh.Bytes) × (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((simulateQ (entryPointRunHandler
      (entryPointFinishHandler hide hmac old setup wire index packet))
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux))) :
    EntryPointInvariant result.2.1 result.2.2 ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1 := by
  have actual := entry_point_finish_lazy hide hmac old setup wire index packet before aux holds
  refine ⟨actual.2 result reached, ?_⟩
  have projected : (result.1, result.2.1) ∈ support (Prod.map id Prod.fst <$>
      (simulateQ (entryPointRunHandler (entryPointFinishHandler hide hmac old setup wire index packet))
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux)) := by
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  rw [actual.1] at projected
  exact world_finish_flight_refs hide hmac old setup wire index packet before live (result.1, result.2.1) projected

end FinishFlight

section Build
open BeaconcryptCore.Refinement
variable {E ι : Type} {base : OracleSpec ι} [primitive : AdapterSealPrimitive.Operations]

/-- The actual complete World Build retains the sampler invariant and live-token coverage for arbitrary slot routing and every original completion/refusal result. Handle consumption supplies the repeated-receipt fact internally. -/
theorem world_build_point_invariant (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide
      setup credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    EntryPointInvariant result.2 aux ∧ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2 := by
  have actual := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step hide setup credential view failure
    allocation erased reservePeer helper writer hmac handle application before live result reached
  have taken := (take_point_invariant handle before aux holds live).1
  have entries : result.2.entries = (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.entries := by
    rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_run] at reached
    rw [support_map] at reached
    obtain ⟨inner, _, equal⟩ := reached
    cases equal
    rfl
  exact ⟨entry_point_invariant_frame _ result.2 aux taken entries actual.2.2, actual.1⟩

end Build

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_accept_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.take_point_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.take_point_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.take_point_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_received]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_finish_flight_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_finish_flight_refs

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_finish_flight_refs includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_live

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_live includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_finish_flight_refs]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_point_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_point_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_point_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step]
