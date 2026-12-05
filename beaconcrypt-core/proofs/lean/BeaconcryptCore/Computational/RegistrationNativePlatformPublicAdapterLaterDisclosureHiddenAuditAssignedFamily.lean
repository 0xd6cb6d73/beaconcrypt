-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditAssignedControllers

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The fixed table internally supplies the assigned seed at every hidden D2 reference. Source framing retains the graph across ordinary callbacks, including original concrete overflow and repeated old receipts. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem assigned_frame (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before after : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before alloc)
    (entries : after.entries = before.entries) (flight : after.inFlight = before.inFlight) :
    AssignedMemo seeds after alloc := by
  constructor
  · have kept := prior.1
    unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at kept ⊢
    simpa only [entries, flight] using kept
  · have kept := prior.2
    unfold EntrySeedsAgree at kept ⊢
    simpa only [entries, flight, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf] using kept

private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem fixed_forward_run {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun (_ : Unit) => entryPointLift work) ()).run (before, alloc) =
      (fun result => (result.1, (result.2, alloc))) <$> work.run before := by
  have actual := congrArg (fun distribution =>
    (fun result : (A × S) × RegistrationNativeG3FirstTouch.Alloc n => (result.1.1, (result.1.2, result.2))) <$> distribution)
    (entry_point_fixed_env outputs (work.run before) alloc)
  simpa only [entryFixedHandler, entryPointLift, StateT.run, Functor.map_map] using actual

private theorem fixed_forward_supported {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (result : A × (S × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => entryPointLift work) ()).run (before, alloc))) :
    ∃ actual ∈ support (work.run before), result = (actual.1, (actual.2, alloc)) := by
  rw [fixed_forward_run, support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  exact ⟨actual, called, same.symm⟩


private theorem state_mapped_result {A B S : Type}
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (observe : A → B) (before : S) (result : B × S)
    (reached : result ∈ support ((observe <$> work).run before)) :
    ∃ original ∈ support (work.run before), result = (observe original.1, original.2) := by
  rw [StateT.run_map, support_map] at reached
  obtain ⟨original, supported, equal⟩ := reached
  exact ⟨original, supported, equal.symm⟩

private theorem fixed_mapped_result {A B S : Type}
    (outputs : RegistrationNativeG3FirstTouch.Table n) (work : StateT S (OracleComp (EntryPointSpec n)) A)
    (observe : A → B) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (result : B × (S × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => observe <$> work) ()).run (before, allocator))) :
    ∃ original ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator)),
      result = (observe original.1, original.2) := by
  simp only [entryFixedHandler, StateT.run, state_map_apply, simulateQ_map, Functor.map_map, support_map] at reached ⊢
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨(actual.1.1, (actual.1.2, actual.2)), ⟨actual, called, rfl⟩, rfl⟩

private theorem fixed_tap_projection {S L A : Type}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (note : S → A → L → L)
    (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    Prod.map id (fun state : (S × L) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
        (entryFixedHandler outputs (fun (_ : Unit) => tap work note) ()).run ((before, log), allocator) =
      (entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator) := by
  simp only [entryFixedHandler, tap, StateT.run, simulateQ_map, state_map_apply, Functor.map_map,
    Prod.map_def, id_eq]

private theorem fixed_tap_keeps {S L A : Type}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (note : S → A → L → L)
    (Inv : S × RegistrationNativeG3FirstTouch.Alloc n → Prop)
    (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (keeps : ∀ result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator)), Inv result.2)
    (result : A × ((S × L) × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => tap work note) ()).run ((before, log), allocator))) :
    Inv (result.2.1.1, result.2.2) := by
  have actual : (result.1, (result.2.1.1, result.2.2)) ∈ support
      (Prod.map id (fun state : (S × L) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
        (entryFixedHandler outputs (fun (_ : Unit) => tap work note) ()).run ((before, log), allocator)) := by
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  rw [fixed_tap_projection] at actual
  exact keeps _ actual

private theorem fixed_tapped_program_erase {I S L A : Type} {spec : OracleSpec I}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (work : OracleComp spec A) (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    Prod.map id (fun state : (S × L) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
        (simulateQ (entryFixedHandler outputs (fun query => tap (impl query) (note query))) work).run ((before, log), allocator) =
      (simulateQ (entryFixedHandler outputs impl) work).run (before, allocator) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro query current
  rcases current with ⟨⟨entered, priorLog⟩, alloc⟩
  exact fixed_tap_projection outputs (impl query) (note query) entered priorLog alloc

section Family
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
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

local notation "pointF" => entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
  allocation reserveRegistration reservePeer erased helper hide exposed
local notation "actualF" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
  setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
  reserveRegistration reservePeer erased helper hide exposed

omit primitive in
/-- Actual World quiet callbacks retain the memo and live-token store while keeping all their original core effects and provider changes. -/
theorem world_quiet_assigned (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (before : State n mlSource KemSK P) (aux : RegistrationNativeG3FirstTouch.Alloc n) (holds : AssignedMemo seeds before aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet
      setup checks representation created selected pairs publicKey challenge writer query rootFree).run before)) :
    AssignedMemo seeds result.2 aux ∧ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet at reached
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, support_map] at reached
  obtain ⟨core, _, equal⟩ := reached
  cases equal
  refine ⟨assigned_frame seeds before _ aux holds rfl rfl, ?_⟩
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.flight_frame_refs before _
    ⟨rfl, fun _ present => present⟩ live


section Dispatch
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
include table

/-- Every actual fixed-table raw callback preserves the internally assigned seed graph, exact memo/allocator condition and live references. All parsers, optional outcomes and concrete overflow are retained. -/
theorem entry_family_assigned (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => pointF query) ()).run (before, allocator))) :
    AssignedMemo seeds result.2.1 result.2.2 ∧ FlightRefs result.2.1 := by
  rcases query with (coin | command) | overflow
  · obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs _ before allocator result reached
    exact world_quiet_assigned seeds setup checks representation created selected pairs publicKey challenge writer
      (.inl (.inl coin)) trivial before allocator prior live actual called
  · cases command
    case accept raw =>
      unfold entryPointFamily at reached
      dsimp only at reached
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none =>
        simp only [parsed] at reached
        cases reached
        exact ⟨prior, live⟩
      | some packet =>
        rw [parsed] at reached
        obtain ⟨actual, called, rfl⟩ := fixed_mapped_result outputs _ _ before allocator result reached
        exact entry_accept_assigned outputs seeds table setup.source setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
            selected pairs publicKey challenge exposed) setup.source.crypto mlSource.verify reserveRegistration
          (server_old setup checks representation created.seed selected pairs publicKey challenge exposed)
          packet before allocator prior live actual called
    case finish owner raw =>
      unfold entryPointFamily at reached
      dsimp only at reached
      obtain ⟨actual, called, rfl⟩ := fixed_mapped_result outputs _ _ before allocator result reached
      exact entry_finish_assigned outputs seeds table hide setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
        before allocator prior live actual called
    case build session payload =>
      obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs _ before allocator result reached
      obtain ⟨built, builtReached, rfl⟩ := state_mapped_result
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure allocation erased
          reservePeer helper writer setup.hmac session
          (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))
        (fun r => RegistrationNativeRawAdapter.responseOption
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply r)) before actual called
      exact entry_build_assigned seeds hide setup credential view failure allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) before allocator prior live built builtReached
    all_goals
      obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs _ before allocator result reached
      refine world_quiet_assigned seeds setup checks representation created selected pairs publicKey challenge writer
        _ ?_ before allocator prior live actual called
      trivial
  · cases overflow <;>
      obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs _ before allocator result reached
    all_goals
      refine world_quiet_assigned seeds setup checks representation created selected pairs publicKey challenge writer
        _ ?_ before allocator prior live actual called
      trivial


private theorem tapped_raw_assigned
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (note : State n mlSource KemSK P → RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query → Log n → Log n)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      ((State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => tap (pointF query) note) ()).run
      ((before, log), allocator))) :
    AssignedMemo seeds result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 :=
  fixed_tap_keeps outputs (pointF query) note
    (fun state => AssignedMemo seeds state.1 state.2 ∧ FlightRefs state.1) before log allocator
    (entry_family_assigned outputs seeds table setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper hide exposed query before allocator prior live)
    result reached

omit primitive in
private theorem ghost_finish_assigned
    (selectedAccept ordinal index : Nat) (raw : Slice U8)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : RustM (Option Pqxdh.Bytes) × ((State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) =>
      ghostPointFinish hide setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish index raw))))))
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))) ()).run
      ((before, log), allocator))) :
    AssignedMemo seeds result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 := by
  let exposed := RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
    (.inl (ordinal, .inl (.inr (.finish index raw))))
  let old := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
    (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge exposed
  let wire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
  let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)
  have erased := fixed_tapped_program_erase outputs (entryPointFinishHandler hide setup.hmac old setup wire index packet)
    (fun query before _ log => finishNote index before query log)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client before log allocator
  rw [entry_fixed_nested, entry_fixed_nested] at erased
  have actual : (result.1, (result.2.1.1, result.2.2)) ∈ support
      (Prod.map id (fun state : (State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
        (entryFixedHandler outputs (fun (_ : Unit) => ghostPointFinish hide setup.hmac old setup wire index packet) ()).run
          ((before, log), allocator)) := by
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  change Prod.map id (fun state : (State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n => (state.1.1, state.2)) <$>
    (entryFixedHandler outputs (fun (_ : Unit) => ghostPointFinish hide setup.hmac old setup wire index packet) ()).run
      ((before, log), allocator) =
    (entryFixedHandler outputs (fun (_ : Unit) => entryPointFinish hide setup.hmac old setup wire index packet) ()).run
      (before, allocator) at erased
  rw [erased] at actual
  exact entry_finish_assigned outputs seeds table hide setup.hmac old setup wire index packet
    before allocator prior live _ actual

/-- The actual decorated indexed template preserves the assigned seed graph beside the literal original notes. Forgetting the log is used only as a forward source projection; no log is reconstructed. -/
theorem ghost_template_assigned (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Range query ×
      ((State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs
      (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept) query).run ((before, log), allocator))) :
    AssignedMemo seeds result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 := by
  let rawKeeps := tapped_raw_assigned outputs seeds table setup checks representation created selected pairs publicKey challenge writer
    credential view failure allocation reserveRegistration reservePeer erased helper hide
  let isExposed := fun ordinal query => RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed
    (n := n) (source := mlSource) selectedAccept (.inl (ordinal, query))
  rcases query with ⟨ordinal, (coin | command) | overflow⟩ | extra
  · exact rawKeeps (isExposed ordinal (.inl (.inl coin))) (.inl (.inl coin)) (fun _ _ log => log)
      before log allocator prior live result reached
  · cases command
    case build session payload =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.build session payload)))) (.inl (.inr (.build session payload)))
        (buildNote session) before log allocator prior live result reached
    case finish index raw =>
      let actualOld := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
        (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.finish index raw)))))
      let actualWire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
      let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)
      change result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
        ghostPointFinish hide setup.hmac actualOld setup actualWire index packet) ()).run ((before, log), allocator)) at reached
      obtain ⟨actual, called, rfl⟩ := fixed_mapped_result outputs _ _ (before, log) allocator result reached
      exact ghost_finish_assigned outputs seeds table setup selected pairs publicKey challenge hide selectedAccept ordinal index raw
        before log allocator prior live actual called
    case create edPin mlPin kid =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.create edPin mlPin kid)))) (.inl (.inr (.create edPin mlPin kid))) (fun _ _ log => log)
        before log allocator prior live result reached
    case bundle owner =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.bundle owner)))) (.inl (.inr (.bundle owner))) (fun _ _ log => log)
        before log allocator prior live result reached
    case accept raw =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.accept raw)))) (.inl (.inr (.accept raw))) (fun _ _ log => log)
        before log allocator prior live result reached
    case hmac key message =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.hmac key message)))) (.inl (.inr (.hmac key message))) (fun _ _ log => log)
        before log allocator prior live result reached
    case hash bytes =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.hash bytes)))) (.inl (.inr (.hash bytes))) (fun _ _ log => log)
        before log allocator prior live result reached
    case serverSend kid plaintext =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.serverSend kid plaintext)))) (.inl (.inr (.serverSend kid plaintext))) (fun _ _ log => log)
        before log allocator prior live result reached
    case serverRaw raw =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.serverRaw raw)))) (.inl (.inr (.serverRaw raw))) (fun _ _ log => log)
        before log allocator prior live result reached
    case beaconSend owner plaintext =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.beaconSend owner plaintext)))) (.inl (.inr (.beaconSend owner plaintext))) (fun _ _ log => log)
        before log allocator prior live result reached
    case beaconRaw owner raw =>
      exact rawKeeps (isExposed ordinal (.inl (.inr (.beaconRaw owner raw)))) (.inl (.inr (.beaconRaw owner raw))) (fun _ _ log => log)
        before log allocator prior live result reached
  · exact rawKeeps (isExposed ordinal (.inr overflow)) (.inr overflow) (fun _ _ log => log)
      before log allocator prior live result reached
  · rcases extra with get | post
    · cases get
      change result ∈ support (pure ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots before), ((before, log), allocator))) at reached
      cases reached
      exact ⟨prior, live⟩
    · let work : StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n))
          (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Range post) :=
        entryPointLift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post
          setup checks representation created selected pairs publicKey challenge writer post)
      have kept : ∀ actual ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator)),
          AssignedMemo seeds actual.2.1 actual.2.2 ∧ FlightRefs actual.2.1 := by
        intro actual called
        obtain ⟨original, originalSupport, same⟩ := fixed_forward_supported outputs
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post
            setup checks representation created selected pairs publicKey challenge writer post) before allocator actual called
        cases same
        rcases post with coin | request
        · exact world_quiet_assigned seeds setup checks representation created selected pairs publicKey challenge writer
            (.inl (.inl coin)) trivial before allocator prior live original originalSupport
        · cases request with
          | hmac key message =>
            exact world_quiet_assigned seeds setup checks representation created selected pairs publicKey challenge writer
              (.inl (.inr (.hmac key message))) trivial before allocator prior live original originalSupport
          | hash bytes =>
            exact world_quiet_assigned seeds setup checks representation created selected pairs publicKey challenge writer
              (.inl (.inr (.hash bytes))) trivial before allocator prior live original originalSupport
      exact fixed_tap_keeps outputs work (fun _ _ log => log)
        (fun state => AssignedMemo seeds state.1 state.2 ∧ FlightRefs state.1) before log allocator kept result reached

/-- The assigned graph is an internal invariant of every adaptive program over the original decorated indexed template. The complete log and all source states remain attached to their actual supported run. -/
theorem ghost_template_program_assigned {A : Type} (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) A)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : A × ((State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((simulateQ (entryFixedHandler outputs
      (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
        allocation reserveRegistration reservePeer erased helper hide selectedAccept)) work).run ((before, log), allocator))) :
    AssignedMemo seeds result.2.1.1 result.2.2 ∧ FlightRefs result.2.1.1 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (entryFixedHandler outputs (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept))
    (fun state => AssignedMemo seeds state.1.1 state.2 ∧ FlightRefs state.1.1)
    (fun query current held result called => ghost_template_assigned outputs seeds table setup checks representation created
      selected pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
      hide selectedAccept query current.1.1 current.1.2 current.2 held.1 held.2 result called)
    work ((before, log), allocator) ⟨prior, live⟩ result reached

end Dispatch
end Family
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_quiet_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_quiet_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_quiet_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_family_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_family_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_family_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_finish_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_program_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_program_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_program_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_template_assigned]
