-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditWorldExact

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The original Ghost notes are retained while naming the original memo misses. In particular Finish records the ready query at its original pre-install cut. The sampler projection discards only its own auxiliary cache. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private def pointTap {I S L : Type} {spec : OracleSpec I}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L) :
    QueryImpl spec (StateT (S × L) (OracleComp (EntryPointSpec n))) := fun query => tap (impl query) (note query)

private def pointLogResult {S L A : Type} (note : S → A → L → L) (before : S) (log : L)
    (result : A × (S × EntryPointAux n)) : A × ((S × L) × EntryPointAux n) :=
  (result.1, ((result.2.1, note before result.1 log), result.2.2))

private theorem point_state_map {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := by
  change (work before >>= fun result => pure (observe result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem point_tap_run {I S L : Type} {spec : OracleSpec I}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (query : spec.Domain) (before : S) (log : L) (aux : EntryPointAux n) :
    (entryPointRunHandler (pointTap impl note) query).run ((before, log), aux) =
      pointLogResult (note query) before log <$>
        (entryPointRunHandler impl query).run (before, aux) := by
  simp only [entryPointRunHandler, pointTap, tap, StateT.run, simulateQ_map,
    point_state_map, Functor.map_map, pointLogResult, Prod.map_def, id_eq]

private theorem point_tap_source {I S L : Type} {spec : OracleSpec I}
    (left : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (right : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (same : ∀ query before, simulateQ entryPointUniform ((left query).run before) = (right query).run before)
    (query : spec.Domain) (before : S × L) :
    simulateQ entryPointUniform ((pointTap left note query).run before) = (tap (right query) (note query)).run before := by
  simp only [pointTap, tap, StateT.run, simulateQ_map]
  exact congrArg (fun distribution =>
    (fun result => (result.1, (result.2, note query before.1 result.1 before.2))) <$> distribution)
    (same query before.1)

private theorem point_tap_projection {I S L : Type} {spec : OracleSpec I}
    (left : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (right : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (query : spec.Domain) (before : S) (log : L) (aux : EntryPointAux n)
    (same : Prod.map id Prod.fst <$> (entryPointRunHandler left query).run (before, aux) = (right query).run before) :
    Prod.map id Prod.fst <$> (entryPointRunHandler (pointTap left note) query).run ((before, log), aux) =
      (tap (right query) (note query)).run (before, log) := by
  rw [point_tap_run]
  have noted := congrArg (fun distribution =>
    (fun result => (result.1, (result.2, note query before result.1 log))) <$> distribution) same
  simpa only [Functor.map_map, pointLogResult, tap, StateT.run, Prod.map_def, id_eq] using noted

private theorem point_tap_keeps {I S L : Type} {spec : OracleSpec I}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (inv : S → EntryPointAux n → Prop) (query : spec.Domain) (before : S) (log : L) (aux : EntryPointAux n)
    (keeps : ∀ result ∈ support ((entryPointRunHandler impl query).run (before, aux)), inv result.2.1 result.2.2)
    (result : spec.Range query × ((S × L) × EntryPointAux n))
    (reached : result ∈ support ((entryPointRunHandler (pointTap impl note) query).run ((before, log), aux))) :
    inv result.2.1.1 result.2.2 := by
  rw [point_tap_run, support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  cases same
  exact keeps actual called

private theorem point_tail_keeps {A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (result : A × (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy (simulateQ entryPointEnv
        ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
          work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)))).run aux)) :
    EntryPointInvariant result.2.1 result.2.2 := by
  rw [entry_point_lazy_env] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨tail, _, same⟩ := reached
  cases same
  exact entry_point_invariant_tail before aux holds tail.2

private theorem point_tap_work_source {S L A : Type}
    (left : StateT S (OracleComp (EntryPointSpec n)) A)
    (right : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (note : S → A → L → L) (before : S × L)
    (same : simulateQ entryPointUniform (left.run before.1) = right.run before.1) :
    simulateQ entryPointUniform ((tap left note).run before) = (tap right note).run before := by
  simp only [tap, StateT.run, simulateQ_map]
  exact congrArg (fun distribution =>
    (fun result => (result.1, (result.2, note before.1 result.1 before.2))) <$> distribution) same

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
        (simulateQ entryPointLazy (work.run before)).run aux), result = (observe original.1, original.2) := by
  rw [point_action_map, support_map] at reached
  obtain ⟨original, supported, same⟩ := reached
  exact ⟨original, supported, same.symm⟩

section Finish
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {I : Type} {base : OracleSpec I}
variable (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
  QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable (index : Nat) (packet : Option registration.ResponsePacket)

/-- The SAME actual Finish free controller and ready-query note, with only original receive misses named by their Message coordinate. -/
noncomputable def ghostPointFinishHandler :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (State n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n))) :=
  pointTap (entryPointFinishHandler hide hmac old setup wire index packet)
    (fun query before _ log => finishNote index before query log)

/-- The original Finish client over the point-naming handler, retaining the actual log. -/
noncomputable def ghostPointFinish :
    StateT (State n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n)) (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (ghostPointFinishHandler hide hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

private theorem finish_uniform_query
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (before : State n mlSource KemSK P) :
    simulateQ entryPointUniform ((entryPointFinishHandler hide hmac old setup wire index packet query).run before) =
      (finishHandler hide hmac old setup wire index packet query).run before := by
  rcases query with initial | ⟨owner, oneTime, driver | ready⟩
  · exact entry_point_env_source _
  · rcases driver with selected | query
    · exact entry_receive_point_source setup.source hmac selected before
    · exact entry_point_env_source _
  · exact entry_point_env_source _

/-- Uniform interpretation gives the literal original decorated Finish, including the early ready note even when opening or installation later refuses. -/
theorem ghost_point_finish_source (before : State n mlSource KemSK P × Log n) :
    simulateQ entryPointUniform ((ghostPointFinish hide hmac old setup wire index packet).run before) =
      (ghostFinishWith hide hmac old setup wire index packet).run before := by
  apply simulateQ_StateT_compose
    (ghostPointFinishHandler hide hmac old setup wire index packet) entryPointUniform
    (ghostFinishHandlerWith hide hmac old setup wire index packet) _
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client before
  intro query current
  exact point_tap_source (entryPointFinishHandler hide hmac old setup wire index packet)
    (finishHandler hide hmac old setup wire index packet)
    (fun query before _ log => finishNote index before query log)
    (finish_uniform_query hide hmac old setup wire index packet) query current

private theorem finish_query_projection
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux) :
    Prod.map id Prod.fst <$> (entryPointRunHandler (entryPointFinishHandler hide hmac old setup wire index packet) query).run (before, aux) =
      (finishHandler hide hmac old setup wire index packet query).run before := by
  rw [point_run_projection]
  rcases query with initial | ⟨owner, oneTime, driver | ready⟩
  · cases initial
    exact point_lift_projection _ before aux
  · have driverLaw := (entry_point_driver_lazy setup.source hmac (old owner oneTime)
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec).query driver) before aux holds).1
    simp only [simulateQ_spec_query] at driverLaw
    rw [point_run_projection] at driverLaw
    exact driverLaw
  · exact point_lift_projection _ before aux

private theorem finish_query_keeps
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Range query ×
      (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((entryPointRunHandler (entryPointFinishHandler hide hmac old setup wire index packet) query).run (before, aux))) :
    EntryPointInvariant result.2.1 result.2.2 := by
  rcases query with initial | ⟨owner, oneTime, driver | ready⟩
  · cases initial
    exact point_tail_keeps (prepareTail setup index packet) before aux holds result reached
  · have driverLaw := (entry_point_driver_lazy setup.source hmac (old owner oneTime)
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec).query driver) before aux holds).2
    simp only [simulateQ_spec_query] at driverLaw
    exact driverLaw result reached
  · exact point_tail_keeps
      (postTail (readySlot hide before ready) setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready))
      before aux holds result reached

/-- The actual decorated Finish has the exact original full result, reached entry state and early log under lazy point sampling; only the sampler's auxiliary cache is projected away. -/
theorem ghost_point_finish_lazy (before : State n mlSource KemSK P × Log n) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before.1 aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler
        (ghostPointFinishHandler hide hmac old setup wire index packet))
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux) =
      (ghostFinishWith hide hmac old setup wire index packet).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler
      (ghostPointFinishHandler hide hmac old setup wire index packet))
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux)),
      EntryPointInvariant result.2.1.1 result.2.2 := by
  have projection : ∀ query current, EntryPointInvariant current.1.1 current.2 →
      Prod.map id Prod.fst <$> (entryPointRunHandler
        (ghostPointFinishHandler hide hmac old setup wire index packet) query).run current =
        (ghostFinishHandlerWith hide hmac old setup wire index packet query).run current.1 := by
    intro query current held
    exact point_tap_projection (entryPointFinishHandler hide hmac old setup wire index packet)
      (finishHandler hide hmac old setup wire index packet)
      (fun query before _ log => finishNote index before query log) query current.1.1 current.1.2 current.2
      (finish_query_projection hide hmac old setup wire index packet query current.1.1 current.2 held)
  have kept : ∀ query current, EntryPointInvariant current.1.1 current.2 →
      ∀ result ∈ support ((entryPointRunHandler
        (ghostPointFinishHandler hide hmac old setup wire index packet) query).run current),
        EntryPointInvariant result.2.1.1 result.2.2 := by
    intro query current held result reached
    exact point_tap_keeps (entryPointFinishHandler hide hmac old setup wire index packet)
      (fun query before _ log => finishNote index before query log) EntryPointInvariant query current.1.1 current.1.2 current.2
      (finish_query_keeps hide hmac old setup wire index packet query current.1.1 current.2 held) result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (entryPointRunHandler (ghostPointFinishHandler hide hmac old setup wire index packet))
      (ghostFinishHandlerWith hide hmac old setup wire index packet)
      (fun current => EntryPointInvariant current.1.1 current.2) Prod.fst kept projection
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (before, aux) holds
  · exact OracleComp.simulateQ_run_preserves_inv_of_query
      (entryPointRunHandler (ghostPointFinishHandler hide hmac old setup wire index packet))
      (fun current => EntryPointInvariant current.1.1 current.2) kept
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (before, aux) holds

/-- Live Server-token coverage is retained by the decorated sampler as well. This follows the SAME actual Finish state, not an independently chosen poststate. -/
theorem ghost_point_finish_live (before : State n mlSource KemSK P × Log n) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before.1 aux) (live : FlightRefs before.1) (result)
    (reached : result ∈ support ((simulateQ (entryPointRunHandler
      (ghostPointFinishHandler hide hmac old setup wire index packet))
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux))) :
    EntryPointInvariant result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 := by
  have facts := ghost_point_finish_lazy hide hmac old setup wire index packet before aux holds
  have erase : Prod.map id Prod.fst <$> (ghostFinishWith hide hmac old setup wire index packet).run before =
      (finish hide hmac old setup wire index packet).run before.1 := by
    apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (ghostFinishHandlerWith hide hmac old setup wire index packet)
      (finishHandler hide hmac old setup wire index packet) Prod.fst
    intro query current
    exact tap_erase _ _ current
  have projected : (result.1, result.2.1) ∈ support ((ghostFinishWith hide hmac old setup wire index packet).run before) := by
    rw [← facts.1, support_map]
    exact ⟨result, reached, rfl⟩
  have bare : (result.1, result.2.1.1) ∈ support ((finish hide hmac old setup wire index packet).run before.1) := by
    rw [← erase, support_map]
    exact ⟨(result.1, result.2.1), projected, rfl⟩
  exact ⟨facts.2 result reached, world_finish_flight_refs hide hmac old setup wire index packet before.1 live _ bare⟩

end Finish
section Template
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual indexed template with unchanged Build/early-Finish notes and only the original receive misses named for finite-table sampling. -/
noncomputable def ghostPointTemplate (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (State n mlSource KemSK P × Log n) (OracleComp (EntryPointSpec n)))
  | .inl (ordinal, .inl (.inr (.build session payload))) =>
      tap (entryPointLift (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper hide selectedAccept
        (.inl (ordinal, .inl (.inr (.build session payload))))))
        fun before reply log => buildNote session before reply log
  | .inl (ordinal, .inl (.inr (.finish owner raw))) => RegistrationNativeRawAdapter.resultOption <$>
      ghostPointFinish hide setup.hmac
        (agreementBeacon setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish owner raw))))))
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
  | .inl (ordinal, query) =>
      tap (entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, query))) query) (fun _ _ log => log)
  | .inr query =>
      tap (entryPointLift (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper hide selectedAccept (.inr query))) (fun _ _ log => log)

/-- Uniform interpretation is the exact slot-parameterized accepted Ghost template, retaining every original result, note and entry state. -/
theorem ghost_point_template_source (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P × Log n) :
    simulateQ entryPointUniform ((ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run before) =
      (ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run before := by
  rcases query with ⟨ordinal, (coin | command) | query⟩ | query
  · exact point_tap_work_source _ _ (fun _ _ log => log) before (entry_point_env_source _)
  · cases command
    case build session payload =>
      exact point_tap_work_source _ _ (fun before reply log => buildNote session before reply log) before (entry_point_env_source _)
    case finish owner raw =>
      simp only [ghostPointTemplate, ghostTemplateWith, StateT.run_map, simulateQ_map,
        ghost_point_finish_source]
    all_goals
      exact point_tap_work_source _ _ (fun _ _ log => log) before
        (entry_point_family_source setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide _ _ before.1)
  · exact point_tap_work_source _ _ (fun _ _ log => log) before
      (entry_point_family_source setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide _ _ before.1)
  · exact point_tap_work_source _ _ (fun _ _ log => log) before (entry_point_env_source _)

/-- The uniform source association retains the actual log through any adaptive original indexed-template program, rather than only one callback. -/
theorem ghost_point_template_program_source {A : Type}
    (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) A)
    (before : State n mlSource KemSK P × Log n) :
    simulateQ entryPointUniform ((simulateQ (ghostPointTemplate setup checks representation created selected pairs publicKey challenge
      writer credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept) work).run before) =
      (simulateQ (ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept) work).run before :=
  simulateQ_StateT_compose _ entryPointUniform _
    (ghost_point_template_source setup checks representation created selected pairs publicKey challenge writer credential view failure
      allocation reserveRegistration reservePeer erased helper hide selectedAccept) work before

private def rawNote (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (log : Log n) : Log n :=
  match query, reply with
  | .inl (.inr (.build session _)), response => buildNote session before response log
  | _, _ => log

/-- Every actual raw callback keeps the Ghost log and the original source invariant under lazy point sampling. The successful-token coverage is maintained on the SAME reached state. -/
theorem ghost_point_raw_lazy (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P × Log n) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before.1 aux) (live : FlightRefs before.1) :
    (Prod.map id Prod.fst <$> (entryPointRunHandler
        (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide selectedAccept) (.inl (ordinal, query))).run (before, aux) =
      (ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept (.inl (ordinal, query))).run before) ∧
    ∀ result ∈ support ((entryPointRunHandler
      (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept) (.inl (ordinal, query))).run (before, aux)),
      EntryPointInvariant result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 := by
  let exposed := RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource)
    selectedAccept (.inl (ordinal, query))
  let pointF := entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
    allocation reserveRegistration reservePeer erased helper hide exposed
  let actualF := family setup checks representation created selected pairs publicKey challenge writer credential view failure
    allocation reserveRegistration reservePeer erased helper hide exposed
  have raw := entry_point_family_lazy setup checks representation created selected pairs publicKey challenge writer credential view failure
    allocation reserveRegistration reservePeer erased helper hide exposed
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before.1 aux holds live
  simp only [simulateQ_spec_query] at raw
  have ordinary :
      (Prod.map id Prod.fst <$> (entryPointRunHandler (pointTap pointF rawNote) query).run (before, aux) =
        (tap (actualF query) (rawNote query)).run before) ∧
      ∀ result ∈ support ((entryPointRunHandler (pointTap pointF rawNote) query).run (before, aux)),
        EntryPointInvariant result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 := by
    constructor
    · exact point_tap_projection pointF actualF rawNote query before.1 before.2 aux raw.1
    · intro result reached
      exact point_tap_keeps pointF rawNote (fun state aux => EntryPointInvariant state aux ∧ FlightRefs state)
        query before.1 before.2 aux raw.2 result reached
  rcases query with (coin | command) | refused
  · exact ordinary
  · cases command
    case finish owner bytes =>
      let old := agreementBeacon (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge exposed
      let wire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
      let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice bytes)
      constructor
      · rw [point_run_projection]
        apply point_map_projection _ _ _ before aux
        have projected := (ghost_point_finish_lazy hide setup.hmac old setup wire owner packet before aux holds).1
        rw [entry_point_run_nested] at projected
        simpa only [Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, ghostPointFinish] using projected
      · intro result reached
        change result ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
          (simulateQ entryPointLazy ((RegistrationNativeRawAdapter.resultOption <$>
            ghostPointFinish hide setup.hmac old setup wire owner packet).run before)).run aux) at reached
        obtain ⟨original, supported, same⟩ := point_mapped_result _ _ before aux result reached
        cases same
        change original ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
          (simulateQ entryPointLazy ((simulateQ (ghostPointFinishHandler hide setup.hmac old setup wire owner packet)
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run before)).run aux) at supported
        rw [← entry_point_run_nested] at supported
        exact ghost_point_finish_live hide setup.hmac old setup wire owner packet before aux holds live original supported
    all_goals exact ordinary
  · cases refused <;> exact ordinary

end Template
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointFinishHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointFinishHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointFinishHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNote]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointFinish

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointFinish includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_point_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_live

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_live includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_finish_flight_refs]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointTemplate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointTemplate

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointTemplate includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildNote]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_family_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_template_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_raw_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_raw_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_raw_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_finish_live]
