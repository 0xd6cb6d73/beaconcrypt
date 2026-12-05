-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceFamily

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Successful-entry witnesses and actual owner alignment through the original decorated indexed template and archive annotation. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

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

omit primitive in
private theorem trace_map_erasure {σ τ A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (proj : σ → τ) (observe : A → B) (left : StateT σ m A) (right : StateT τ m A) (before : σ)
    (erased : Prod.map id proj <$> left.run before = right.run (proj before)) :
    Prod.map id proj <$> (observe <$> left).run before = (observe <$> right).run (proj before) := by
  simp only [StateT.run_map]
  rw [← erased, Functor.map_map, Functor.map_map]
  rfl

omit primitive in
private theorem trace_finish_erasure (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostFinishWith hide hmac old setup wire index packet).run s =
      (finish hide hmac old setup wire index packet).run s.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun _ state => tap_erase _ _ state) _ s

theorem trace_template_erasure (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (s : State n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run s =
      (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run s.1 := by
  rcases query with ⟨ordinal, low⟩ | other
  · rcases low with (coin | command) | refused
    · simp only [ghostTemplateWith]
      exact tap_erase _ _ s
    · cases command with
      | finish owner raw =>
        simp only [ghostTemplateWith]
        let old := agreementBeacon (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish owner raw)))))
        let wire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
        let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)
        exact trace_map_erasure Prod.fst RegistrationNativeRawAdapter.resultOption
          (ghostFinishWith hide setup.hmac old setup wire owner packet)
          (finish hide setup.hmac old setup wire owner packet) s
          (trace_finish_erasure hide setup.hmac old setup wire owner packet s)
      | create edPin mlPin keyId | bundle index | accept raw | build session payload | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
        simp only [ghostTemplateWith]
        exact tap_erase _ _ s
    · cases refused <;> simp only [ghostTemplateWith] <;> exact tap_erase _ _ s
  · cases other <;> simp only [ghostTemplateWith] <;> exact tap_erase _ _ s


omit primitive in
private theorem template_trace_map_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (f : A → B) (slots : Handle → Option (Slot n)) :
    (slotTrace (f <$> work)).run slots =
      (fun result => (f result.1, result.2)) <$> (slotTrace work).run slots := by
  simp only [slotTrace, simulateQ_map, StateT.run_map]

/-- Every actual template callback preserves all earlier successful native-history witnesses. A later unsuccessful early Finish note is retained without imposing a new presence obligation. -/
theorem template_preserves_trace_coverage (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (transcript : List RegistrationNativeInterface.Entry) (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Range query) ×
      (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run before))).run slots))
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage transcript result.1.2.2 result.2 := by
  rcases query with ⟨ordinal, low⟩ | other
  · rcases low with (coin | command) | refused
    · simp only [ghostTemplateWith] at reached
      exact tap_preserves_trace_coverage transcript _ (fun _ _ log => log) (fun _ _ _ _ member => member) before slots result reached held
    · cases command with
      | finish owner raw =>
        simp only [ghostTemplateWith, StateT.run_map, simulateQ_map, template_trace_map_run, support_map] at reached
        obtain ⟨actual, called, returned⟩ := reached
        subst returned
        have direct := count_support_simulate effectLift _ (slot_trace_value_support _ slots actual called)
        apply trace_entry_coverage_grows transcript before.2 actual.1.2.2 slots actual.2 _ _ held
        · exact ghost_finish_with_log_grows hide setup.hmac _ setup _ owner _ before actual.1 direct
        · intro handle present
          exact slot_trace_persists _ slots handle present actual called
      | build session payload =>
        simp only [ghostTemplateWith] at reached
        exact tap_preserves_trace_coverage transcript _ _ (by
          intro entry reply log install member
          exact build_note_log_grows session entry reply log install member) before slots result reached held
      | create edPin mlPin keyId | bundle index | accept raw | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
        simp only [ghostTemplateWith] at reached
        exact tap_preserves_trace_coverage transcript _ (fun _ _ log => log) (fun _ _ _ _ member => member) before slots result reached held
    · cases refused <;> simp only [ghostTemplateWith] at reached <;>
        exact tap_preserves_trace_coverage transcript _ (fun _ _ log => log) (fun _ _ _ _ member => member) before slots result reached held
  · cases other <;> simp only [ghostTemplateWith] at reached <;>
      exact tap_preserves_trace_coverage transcript _ (fun _ _ log => log) (fun _ _ _ _ member => member) before slots result reached held

/-- Dropping only the added log keeps the SAME actual source reply, derived trace, and physical World. This is a forward source identity and support map. -/
theorem template_plain_traced_support {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n)) (world : PqxdhRecordLiftWorld.State n)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Range query) ×
      (State n mlSource KemSK P × Log n)) × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
      ((ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run before))).run (slots, world))) :
    ((result.1.1, result.1.2.1), result.2) ∈ support
      ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
        ((templateService setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run before.1))).run (slots, world)) := by
  rw [← trace_template_erasure setup checks representation created selected pairs publicKey challenge writer credential view
    failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query before,
    simulateQ_map, simulateQ_map, StateT.run_map, support_map]
  exact ⟨result, reached, rfl⟩

end Template

section Alignment
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (OwnersAligned)
variable {ι E Reader Response : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)

/-- Actual environment-family owner alignment survives the original Ghost decoration for arbitrary hidden-slot routing. The trace and physical World are the actual reached coordinates. -/
theorem template_owner_alignment (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (selectedAccept ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (environment : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow query)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n)) (world : PqxdhRecordLiftWorld.State n)
    (aligned : OwnersAligned before.1 world)
    (result : ((RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) × (State n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
      ((ghostTemplateWith setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept (.inl (ordinal, query))).run before))).run (slots, world))) :
    OwnersAligned result.1.2.1 result.2.2 := by
  have actual := template_plain_traced_support setup checks representation created selected prepared.pairs prepared.publicKey
    prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper codec route hide
    selectedAccept (.inl (ordinal, query)) before slots world result reached
  apply traced_env_owner_alignment setup codec route _ before.1 slots world _ ((result.1.1, result.1.2.1), result.2) actual
  exact family_owner_alignment setup checks representation created writer credential view failure allocation reserveRegistration
    reservePeer erased helper selected prepared hide _ query environment before.1 world aligned

end Alignment


/-- The actual guarded trace interpretation of a source callback, retaining both source state and the complete physical World. -/
noncomputable def traceSource {ι S A Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A) :
    StateT S (StateT ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) ProbComp) A :=
  fun before => simulateQ (tracedWorld setup codec route) (simulateQ effectLift (work.run before))

/-- The ordinary adaptive source invariant rule, over the SAME reached source, trace and physical World. Scope remains a local hypothesis supplied by the unchanged lower program. -/
theorem trace_source_preserves_inv {ι κ S A Reader Response : Type} {base : OracleSpec ι} {spec : OracleSpec κ}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (impl : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (allowed : κ → Prop) (inv : S → ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) → Prop)
    (each : ∀ query before book, allowed query → inv before book → ∀ result ∈ support
      (((traceSource setup codec route (impl query)).run before).run book), inv result.1.2 result.2)
    (work : OracleComp spec A) (scope : work.AllQueriesSatisfy allowed)
    (before : S) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (prior : inv before book) (result)
    (reached : result ∈ support (((traceSource setup codec route (simulateQ impl work)).run before).run book)) :
    inv result.1.2 result.2 := by
  let interpreter : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n)
      (StateT ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) ProbComp) :=
    tracedWorld setup codec route ∘ₛ effectLift
  have runEq (job : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) (A × S)) :
      simulateQ interpreter job = simulateQ (tracedWorld setup codec route) (simulateQ effectLift job) := by
    rw [QueryImpl.simulateQ_compose]
  change result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
    ((simulateQ impl work).run before))).run book) at reached
  rw [← runEq, OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  apply RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.preserves_allowed
    (interpreter.mapStateTBase impl).flattenStateT allowed
    (fun current : S × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) => inv current.1 current.2)
    _ work scope (before, book) prior actual called
  intro query current admissible held outcome queryRun
  rcases current with ⟨current, currentBook⟩
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at queryRun
  obtain ⟨inner, innerRun, rfl⟩ := queryRun
  apply each query current currentBook admissible held inner
  change inner ∈ support ((simulateQ (tracedWorld setup codec route)
    (simulateQ effectLift ((impl query).run current))).run currentBook)
  simpa only [interpreter, QueryImpl.simulateQ_compose] using innerRun

section Annotation
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA OwnersAligned)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
variable {ι E Reader Response : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)

omit primitive in
private noncomputable def traceAnnotatedResult {A : Type} (before : EA n mlSource KemSK P × Log n)
    (result : A × (State n mlSource KemSK P × Log n)) : A × (EA n mlSource KemSK P × Log n) :=
  (result.1,
    ({before.1 with
      entry := result.2.1
      archive := before.1.archive ++ fields before.1.created (native zeroRoots before.1.entry) ++
        (fields before.1.created (native zeroRoots result.2.1) ++ ephemeral (native zeroRoots result.2.1))}, result.2.2))

omit primitive in
private theorem trace_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl
omit primitive in
private theorem trace_pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
omit primitive in
private theorem trace_get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl
omit primitive in
private theorem trace_modify_apply {S : Type} {m : Type → Type} [Monad m] (change : S → S) (before : S) :
    (modify change : StateT S m Unit) before = pure ((), change before) := rfl

/-- The original archive annotation is a pure map of the SAME actual callback/log result, for arbitrary routing. -/
theorem trace_annotation_source (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : EA n mlSource KemSK P × Log n) :
    (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper hide selectedAccept selected prepared query).run before = traceAnnotatedResult before <$>
      (ghostTemplateWith setup checks representation before.1.created selected prepared.pairs prepared.publicKey prepared.challenge
        writer credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept
        (.inl (before.1.entry.parsedAccepts, query))).run (before.1.entry, before.2) := by
  simp only [ghostAnnotatedWith, ghostServiceAWith, StateT.run, trace_bind_apply, trace_pure_apply,
    map_eq_bind_pure_comp, ghostZoom, bind_assoc, trace_get_apply, trace_modify_apply, Function.comp_apply, pure_bind]
  rfl

/-- The actual annotated callback exposes its SAME supported template result, retaining the reached trace and physical World. Archive reconstruction does not replace either coordinate. -/
theorem trace_annotation_supported (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : EA n mlSource KemSK P × Log n)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (EA n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support (((traceSource setup codec route
      (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper hide selectedAccept selected prepared query)).run before).run book)) :
    ∃ actual, actual ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
      ((ghostTemplateWith setup checks representation before.1.created selected prepared.pairs prepared.publicKey prepared.challenge
        writer credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept
        (.inl (before.1.entry.parsedAccepts, query))).run (before.1.entry, before.2)))).run book) ∧
      result.1.1 = actual.1.1 ∧ result.1.2.1.entry = actual.1.2.1 ∧ result.1.2.2 = actual.1.2.2 ∧ result.2 = actual.2 := by
  change result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
    ((ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper hide selectedAccept selected prepared query).run before))).run book) at reached
  rw [trace_annotation_source, simulateQ_map, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨actual, called, rfl, rfl, rfl, rfl⟩

/-- Original before/after archive capture preserves prior successful-history witnesses and actual source/physical owner alignment. -/
theorem trace_annotation_invariant (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (environment : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow query)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (coverage : TraceEntryCoverage transcript before.2 book.1) (aligned : OwnersAligned before.1.entry book.2)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (EA n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support (((traceSource setup codec route
      (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper hide selectedAccept selected prepared query)).run before).run book)) :
    TraceEntryCoverage transcript result.1.2.2 result.2.1 ∧ OwnersAligned result.1.2.1.entry result.2.2 := by
  change result ∈ support ((simulateQ (tracedWorld setup codec route) (simulateQ effectLift
    ((ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper hide selectedAccept selected prepared query).run before))).run book) at reached
  rw [trace_annotation_source, simulateQ_map, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  constructor
  · apply template_preserves_trace_coverage setup checks representation before.1.created selected prepared.pairs prepared.publicKey
      prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept
      (.inl (before.1.entry.parsedAccepts, query)) transcript (before.1.entry, before.2) book.1
      (actual.1, actual.2.1) _ coverage
    exact traced_world_free_support setup codec route _ book.1 book.2 actual called
  · exact template_owner_alignment setup checks representation before.1.created writer credential view failure allocation
      reserveRegistration reservePeer erased helper selected prepared codec route hide selectedAccept before.1.entry.parsedAccepts query
      environment (before.1.entry, before.2) book.1 book.2 aligned actual called

/-- The actual native-command lower program preserves the same internal invariant through every original environment callback. -/
theorem trace_step_invariant (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (command : RegistrationNativeEntropyInterface.EnvSpec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (coverage : TraceEntryCoverage transcript before.2 book.1) (aligned : OwnersAligned before.1.entry book.2)
    (result)
    (reached : result ∈ support (((traceSource setup codec route
      (ghostStepWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper hide selectedAccept selected prepared command)).run before).run book)) :
    TraceEntryCoverage transcript result.1.2.2 result.2.1 ∧ OwnersAligned result.1.2.1.entry result.2.2 := by
  exact trace_source_preserves_inv setup codec route
    (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper hide selectedAccept selected prepared)
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow
    (fun state book => TraceEntryCoverage transcript state.2 book.1 ∧ OwnersAligned state.1.entry book.2)
    (fun query state book environment held outcome called => trace_annotation_invariant setup checks representation writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared codec route hide query
      environment transcript state book held.1 held.2 outcome called)
    _ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free command) before book
    ⟨coverage, aligned⟩ result reached

end Annotation
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_template_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_template_erasure

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_template_erasure includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_erase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_preserves_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_preserves_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_preserves_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_with_log_grows]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_plain_traced_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_plain_traced_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_plain_traced_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_template_erasure]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_owner_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_owner_alignment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_owner_alignment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_owner_alignment]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traceSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traceSource

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traceSource includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tracedWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_source_preserves_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_source_preserves_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_source_preserves_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.preserves_allowed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostAnnotatedWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_supported

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_supported includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_annotation_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_owner_alignment]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_step_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_step_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_step_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free]
