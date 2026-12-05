-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialClient

/-! The actual root-generic initial client retains readK's returned core through every syntactic read continuation. All nonread callbacks retain earlier keys/flags internally; private initial metadata and the original designationPrefix stay distinct from the record ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT A : Type}

/-- The original initial read continuation may query only the optional provider, then commits the exact returned core. -/
theorem read_suffix_nonread (refused : Option Nat) (request : Request) (before : State Root source KemSK)
    (reply : ReadReply source KemSK) :
    AllQueriesSatisfy (readK (ObsT := ObsT) refused request before.lower reply >>= fun result =>
      pure (result.1, { before with lower := result.2 })) ClientReadSyntax.Nonread :=
  allQueriesSatisfy_bind (ClientReadSyntax.readK_nonread refused request before.lower reply)
    (fun _ => allQueriesSatisfy_pure _ _)

/-- Every actual initial read tail uses the captured initial designationPrefix and literal readK, with exact coreAfter transport as the concrete1214 special case. -/
theorem read_continues (refused : Option Nat) (request : Request) (before : State Root source KemSK)
    (transcript : List PqxdhDeploymentInterface.Entry) (requested : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK)
      (Option (Secret source KemSK) × State Root source KemSK))
    (found : ReadTail ((read (ObsT := ObsT) refused request).run before) transcript requested tail) :
    ReadContinued refused State.lower requested tail := by
  generalize same : (read (ObsT := ObsT) refused request).run before = work at found
  cases found with
  | here =>
      change OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) (.read
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
        (fun reply => readK refused request before.lower reply >>= fun result =>
          pure (result.1, { before with lower := result.2 })) = OracleComp.queryBind (.read transcript requested) tail at same
      obtain ⟨queryEq, nextEq⟩ := ClientReadSyntax.query_bind_eq _ _ _ _ same
      cases queryEq
      cases nextEq
      apply SlotClient.continued_of_exact refused State.lower request before.lower
        (fun result => pure (result.1, { before with lower := result.2 }))
      · intro reply
        rfl
      · intro _reply after _actual result returned
        exact read_core before after result returned
  | later query next answer found =>
      change OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) (.read
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
        (fun reply => readK refused request before.lower reply >>= fun result =>
          pure (result.1, { before with lower := result.2 })) = OracleComp.queryBind query next at same
      obtain ⟨queryEq, nextEq⟩ := ClientReadSyntax.query_bind_eq _ _ _ _ same
      cases queryEq
      cases nextEq
      apply False.elim
      apply ClientReadSyntax.nonread_tail _ (read_suffix_nonread refused request before answer) transcript requested tail
      assumption

/-- Every actual read reply keeps earlier known keys/sticky flag while retaining the SAME returned optional provider result and private metadata. -/
theorem read_extends (refused : Option Nat) (request : Request) (before : State Root source KemSK)
    (result : Option (Secret source KemSK) × State Root source KemSK)
    (supported : result ∈ support ((read (ObsT := ObsT) refused request).run before)) :
    ClientExtends before.lower result.2.lower := by
  change result ∈ support (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) (.read
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
    (fun reply => readK refused request before.lower reply >>= fun after => pure (after.1, { before with lower := after.2 }))) at supported
  obtain ⟨reply, suffix⟩ := PFunctor.FreeM.mem_support_liftBind.mp supported
  obtain ⟨after, actual, returned⟩ := mem_support_bind_peel _ _ suffix
  have same := eq_of_mem_support_pure _ returned
  subst result
  exact ReadHistory.readK_extends refused request before.lower reply after actual

/-- The actual ordinary initial callback and all private receipt updates contain no read query. -/
theorem ordinary_nonread (lastOf : ObsT → Option Root)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : State Root source KemSK) :
    AllQueriesSatisfy ((ordinary lastOf query).run before) ClientReadSyntax.Nonread := by
  change AllQueriesSatisfy ((lowG lastOf none (.inl query)).run before.lower >>= fun result =>
    pure (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
      afterOrdinary query result.1 { before with lower := result.2, sourceOrdinal := before.sourceOrdinal + 1 })) ClientReadSyntax.Nonread
  apply allQueriesSatisfy_bind
  · simpa only [simulateQ_spec_query] using ClientReadSyntax.low_program_nonread lastOf none
      ((Low).query (.inl query) : OracleComp Low (Low.Range (.inl query))) before.lower
  · intro result
    exact allQueriesSatisfy_pure _ _

/-- Actual ordinary replies retain every earlier key/flag with the SAME reached core, before the public/application receipt projection. -/
theorem ordinary_extends (lastOf : ObsT → Option Root)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : State Root source KemSK)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × State Root source KemSK)
    (supported : result ∈ support ((ordinary lastOf query).run before)) : ClientExtends before.lower result.2.lower := by
  change result ∈ support ((lowG lastOf none (.inl query)).run before.lower >>= fun actual =>
    pure (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query actual.1,
      afterOrdinary query actual.1 { before with lower := actual.2, sourceOrdinal := before.sourceOrdinal + 1 })) at supported
  obtain ⟨actual, reached, returned⟩ := mem_support_bind_peel _ _ supported
  have same := eq_of_mem_support_pure _ returned
  subst result
  apply ClientReadSyntax.low_program_extends lastOf none
    ((Low).query (.inl query) : OracleComp Low (Low.Range (.inl query))) before.lower actual
  simpa only [simulateQ_spec_query] using reached

/-- The selected Build uses just the original view and low calls, preserving its pre-call metadata. -/
theorem selected_nonread (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State Root source KemSK) :
    AllQueriesSatisfy ((selectedBuild lastOf bit session left right).run before) ClientReadSyntax.Nonread := by
  change AllQueriesSatisfy (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun opening =>
    OracleComp.queryBind (.low opening.parsed (.inl (.inr (.build session (some (if bit then right else left))))))
      (fun called => pure (called.1, afterSelected lastOf bit session left right opening before called.1 called.2)))) ClientReadSyntax.Nonread
  exact ⟨True.intro, fun _ => ⟨True.intro, fun _ => True.intro⟩⟩

/-- Every actual selected Build result, including None, retains prior core disclosures and sticky flag. -/
theorem selected_extends (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State Root source KemSK) (result : Option PqxdhServerRegistrationPublication.Response × State Root source KemSK)
    (supported : result ∈ support ((selectedBuild lastOf bit session left right).run before)) :
    ClientExtends before.lower result.2.lower := by
  change result ∈ support (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun opening =>
    OracleComp.queryBind (.low opening.parsed (.inl (.inr (.build session (some (if bit then right else left))))))
      (fun called => pure (called.1, afterSelected lastOf bit session left right opening before called.1 called.2)))) at supported
  obtain ⟨opening, suffix⟩ := PFunctor.FreeM.mem_support_liftBind.mp supported
  obtain ⟨called, returned⟩ := PFunctor.FreeM.mem_support_liftBind.mp suffix
  have same := eq_of_mem_support_pure _ returned
  subst result
  exact low_extends lastOf none (.inl (.inr (.build session (some (if bit then right else left)))))
    called.1 called.2 opening before.lower

/-- Original selected-admission and pure-refusal branches introduce no read query. -/
theorem challenge_nonread (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State Root source KemSK) :
    AllQueriesSatisfy ((challenge lastOf bit session left right).run before) ClientReadSyntax.Nonread := by
  by_cases allowed : !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [challenge, StateT.run, allowed]
    exact allQueriesSatisfy_bind (selected_nonread lastOf bit session left right before) (fun _ => allQueriesSatisfy_pure _ _)
  · simp only [challenge, StateT.run, allowed, ↓reduceIte]
    exact allQueriesSatisfy_pure _ _

/-- Both original challenge branches retain earlier keys and the sticky flag; refusal ticks only the original API position. -/
theorem challenge_extends (lastOf : ObsT → Option Root) (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State Root source KemSK) (result : Option PqxdhServerRegistrationPublication.Response × State Root source KemSK)
    (supported : result ∈ support ((challenge lastOf bit session left right).run before)) :
    ClientExtends before.lower result.2.lower := by
  by_cases allowed : !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [challenge, StateT.run, allowed] at supported
    obtain ⟨actual, reached, returned⟩ := mem_support_bind_peel _ _ supported
    have same := eq_of_mem_support_pure _ returned
    subst result
    exact selected_extends lastOf bit session left right before actual reached
  · simp only [challenge, StateT.run, allowed, ↓reduceIte] at supported
    have same := eq_of_mem_support_pure _ supported
    subst result
    exact ⟨fun flagged => flagged, fun _ present => present⟩

/-- Every actual initial query's read tails satisfy the general post-readK extension law, internally excluding all nonread branches. -/
theorem initial_read (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State Root source KemSK) (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query × State Root source KemSK))
    (found : ReadTail ((initialG lastOf refused bit query).run before) transcript request tail) :
    ReadContinued refused State.lower request tail := by
  cases query with
  | inr request => exact read_continues refused request before transcript _ tail found
  | inl query =>
      cases query with
      | inl ordinaryQuery => exact False.elim (ClientReadSyntax.nonread_tail _ (ordinary_nonread lastOf ordinaryQuery before) transcript request tail found)
      | inr challengeQuery =>
          cases challengeQuery with
          | build session left right => exact False.elim (ClientReadSyntax.nonread_tail _ (challenge_nonread lastOf bit session left right before) transcript request tail found)

/-- Every literal initial query extends its incoming core, with no caller result/body/state certificate. -/
theorem initial_extends (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State Root source KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query × State Root source KemSK)
    (supported : result ∈ support ((initialG lastOf refused bit query).run before)) :
    ClientExtends before.lower result.2.lower := by
  cases query with
  | inr request => exact read_extends refused request before result supported
  | inl query =>
      cases query with
      | inl ordinaryQuery => exact ordinary_extends lastOf ordinaryQuery before result supported
      | inr challengeQuery =>
          cases challengeQuery with
          | build session left right => exact challenge_extends lastOf bit session left right before result supported

/-- Pure sticky-flag gate on the actual projected initial core. -/
def client_ok (result : A × State Root source KemSK) : Bool := !result.2.lower.flag

/-- Exact known-history key candidates; every RootInput block and material key remains present. -/
noncomputable def client_candidates (result : A × State Root source KemSK) : List CtxRomAuth.CtxKey :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] result.2.lower.history).map RawCtxSelectedQueryTrace.rootVector

/-- The concrete initialG satisfies all four specified local laws, with its ORIGINAL designationPrefix and exact coreAfter transport. Original eligibility/witness factoring is separate. -/
theorem initial_client (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) :
    SlotClient (initialG (source := source) (KemSK := KemSK) lastOf refused bit) State.lower refused
      (client_ok (A := A)) client_candidates := by
  refine ⟨initial_read lastOf refused bit, initial_extends lastOf refused bit, ?_, ?_⟩
  · intro result accepted
    cases flagged : result.2.lower.flag <;> simp_all [client_ok]
  · intro result value present
    exact List.mem_map.mpr ⟨value, present, rfl⟩

/-- Any additional pure selector on the SAME complete initial result/state preserves the concrete client discipline; no eligibility/event result is assumed. -/
theorem initial_client_selected (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (selector : A × State Root source KemSK → Bool) :
    SlotClient (initialG lastOf refused bit) State.lower refused
      (fun result => client_ok result && selector result) client_candidates := by
  have base := initial_client (source := source) (KemSK := KemSK) (A := A) lastOf refused bit
  refine ⟨base.read, base.grows, ?_, base.contains⟩
  intro result accepted
  exact base.clear result (Bool.and_eq_true_iff.mp accepted).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_suffix_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_suffix_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_continues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_continues

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.client_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.client_ok

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.client_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.client_candidates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client_selected

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_suffix_nonread includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readK_nonread,
  OracleComp.allQueriesSatisfy_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_continues includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_of_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_core,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.query_bind_eq]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_nonread includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_nonread]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_nonread includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_nonread,
  OracleComp.allQueriesSatisfy_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.selected_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_read includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_continues,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_nonread,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_nonread]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.read_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.ordinary_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.challenge_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.client_ok includes [
  Bool.not]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.client_candidates includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known,
  BeaconcryptCore.Computational.RawCtxSelectedQueryTrace.rootVector]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_read,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client_selected includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.initial_client]
