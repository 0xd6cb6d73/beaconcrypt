-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialClientInv

/-! Forward native initial-client transport uses the original public structural low/read query laws and exact dependent free-node inversion. Every actual returned lower core and metadata field is retained under its explicit forward projection. No source-to-H inverse or caller body/source/phase certificate is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}
local notation "Template" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
  (n := n) (source := source) (KemSK := KemSK)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)

include created credential policy in
/-- The actual low continuation equality follows from its exported FULL free-program equality. This is structural syntax inversion at the SAME getter and actual reply, never a backend/probability/source inverse. -/
theorem after_low_source
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (reply : Low.Range query)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs)
    (opening : RegistrationNativeKemServerState.State n source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) :
    proj1 (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply observed opening before) =
      afterLowG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed currentScope query reply observed
        (sourceView opening) (proj1 before) := by
  have actual := low_source created credential policy currentScope query before
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow, lowG, StateT.run,
    simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    simulateQ_pure, map_bind, map_pure, lower] at actual
  obtain ⟨headEq, tailEq⟩ := (PFunctor.FreeM.liftBind_inj (P := (Template).toPFunctor) _ _ _ _).mp actual
  cases headEq
  have second := congrFun tailEq opening
  obtain ⟨headEq, tailEq⟩ := (PFunctor.FreeM.liftBind_inj (P := (Template).toPFunctor) _ _ _ _).mp second
  cases headEq
  have final := congrFun tailEq (reply, observed)
  exact congrArg Prod.snd ((OracleComp.pure_inj _ _).mp final)

include created credential policy in
/-- The SAME reached native lower core and complete saved metadata commute through the forward selected-Build projection, for every returned optional response. -/
theorem after_selected_source (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : RegistrationNativeKemServerState.State n source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected bit session left right opening before reply observed) =
      afterSelected RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right
        (sourceView opening) (nativeView before) reply observed := by
  have actual := after_low_source created credential policy none
    (.inl (.inr (.build session (some (if bit then right else left))))) reply observed opening before.lower
  simp only [nativeView, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected,
    afterSelected, dispatchView, Option.map_some]
  rw [actual]
  rfl

/-- The original ordinary callback's COMPLETE returned lower/metadata state projects to the literal generic callback, with every actual private application result retained. -/
theorem ordinary_source
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id nativeView <$> (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run before =
      simulateQ (lower created credential policy)
        ((ordinary RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed query).run (nativeView before)) := by
  have actual := low_source created credential policy none (.inl query) before.lower
  have sameLow : Prod.map id proj1 <$>
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl query) before.lower) =
      simulateQ (lower created credential policy)
        (lowG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed none (.inl query) (nativeView before).lower) := actual
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary, ordinary, StateT.run,
    map_bind, simulateQ_bind, simulateQ_pure, map_pure]
  rw [← sameLow]
  simp only [bind_map_left]
  congr 1

/-- The original getter and ONE selected Build keep the SAME opening/actual reply/reached state through the full forward client projection. -/
theorem selected_source (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id nativeView <$>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right).run before =
      simulateQ (lower created credential policy)
        ((selectedBuild RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right).run (nativeView before)) := by
  change ((do
    let opening ← (Template).query (.inl (.inr (.inl ())))
    let called ← (Template).query (.inl (.inl (opening.parsedAccepts,
      .inl (.inr (.build session (some (if bit then right else left)))))))
    pure (called.1, nativeView (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterSelected
      bit session left right opening before called.1 called.2))) : OracleComp Template _) = ((do
    let opening ← (Template).query (.inl (.inr (.inl ())))
    let called ← (Template).query (.inl (.inl (opening.parsedAccepts,
      .inl (.inr (.build session (some (if bit then right else left)))))))
    pure (called.1, afterSelected RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed
      bit session left right (sourceView opening) (nativeView before) called.1 called.2)) : OracleComp Template _)
  congr 1
  funext opening
  congr 1
  funext called
  erw [after_selected_source created credential policy]

/-- Every admitted and refused original challenge branch has the SAME forward returned client state, including optional None and its original receipt/tick. -/
theorem challenge_source (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id nativeView <$>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge bit session left right).run before =
      simulateQ (lower created credential policy)
        ((challenge RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right).run (nativeView before)) := by
  have admitted : (nativeView before).selected.isSome = before.selected.isSome := by
    simp only [nativeView, Option.isSome_map]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientChallenge, challenge, StateT.run, admitted]
  split
  · have sameSelected : Prod.map id nativeView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientSelectedBuild bit session left right before) =
        simulateQ (lower created credential policy)
          (selectedBuild RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right (nativeView before)) :=
      selected_source created credential policy bit session left right before
    simp only [map_bind, simulateQ_bind, simulateQ_pure]
    rw [← sameSelected]
    simp only [bind_map_left]
    congr 1
  · simp only [map_pure, simulateQ_pure]
    rfl

/-- The literal read continuation contains only its optional KEM query; changing the unused transcript policy does not alter its full returned core or result. -/
theorem read_continuation_policy
    (otherPolicy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG RatchetChain source KemSK) (decision : ReadReply source KemSK) :
    simulateQ (lower created credential otherPolicy) (readK (ObsT := RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) refused request before decision) =
      simulateQ (lower created credential policy) (readK (ObsT := RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) refused request before decision) := by
  cases decision with
  | policy => rfl
  | stopped => rfl
  | value reply => rfl
  | kem handle =>
    cases handle with
    | none => rfl
    | some handle =>
      by_cases denied : refused = some handle
      · simp only [readK, denied, reduceIte]; rfl
      · simp only [readK, denied, reduceIte]; rfl

/-- The original initial read captures EXACT designationPrefix of its initial transcript, preserves the actual optional provider reply and commits the SAME reached lower core. -/
theorem initial_read_source
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id nativeView <$>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead created credential
        (fun transcript => policy (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix transcript))
        refused request).run before =
      simulateQ (lower created credential policy)
        ((InitialClient.read (ObsT := RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) refused request).run (nativeView before)) := by
  let captured : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source :=
    fun _ opening asked => policy
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) opening asked
  have actual := read_source created credential captured refused request before.lower
  have sameRead : Prod.map id proj1 <$>
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential captured refused request before.lower) =
      simulateQ (lower created credential policy) ((do
        let decision ← (VSpec RatchetChain RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs source KemSK).query
          (.read (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
        readK refused request (proj1 before.lower) decision) :
          OracleComp (VSpec RatchetChain RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs source KemSK) _) := by
    erw [actual]
    change ((do
      let opening ← (Template).query (.inl (.inr (.inl ())))
      simulateQ (lower created credential captured)
        (readK refused request (proj1 before.lower)
          (readOf created credential policy
            (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request opening))) : OracleComp Template _) = ((do
      let opening ← (Template).query (.inl (.inr (.inl ())))
      simulateQ (lower created credential policy)
        (readK refused request (proj1 before.lower)
          (readOf created credential policy
            (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request opening))) : OracleComp Template _)
    congr 1
    funext opening
    exact read_continuation_policy created credential policy captured refused request (proj1 before.lower)
      (readOf created credential policy
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request opening)
  have wrapped := congrArg (fun work => (fun result =>
      (result.1, { nativeView before with lower := result.2 })) <$> work) sameRead
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead, InitialClient.read,
    StateT.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
    nativeView, Prod.map, id_eq, Function.comp_def, captured] using wrapped

/-- All actual initial query cases supply the forward full-client source equation internally, including every refused challenge and arbitrary-transcript read. -/
theorem query_source (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id nativeView <$>
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential
        (fun transcript => policy (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix transcript))
        refused bit query).run before =
      simulateQ (lower created credential policy)
        ((initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit query).run (nativeView before)) := by
  cases query with
  | inl query =>
    cases query with
    | inl query => exact ordinary_source created credential policy query before
    | inr query =>
      cases query with
      | build session left right => exact challenge_source created credential policy bit session left right before
  | inr request => exact initial_read_source created credential policy refused request before

/-- Arbitrary adaptive original initial-client work keeps its COMPLETE returned result/lower-core/private-metadata state under the explicit forward projection. No invariant, source-success, event or body certificate is required. -/
theorem program_source {Result : Type} (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Result)
    (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    Prod.map id nativeView <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential
        (fun transcript => policy (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix transcript))
        refused bit) work).run before =
      simulateQ (lower created credential policy)
        ((simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit) work).run (nativeView before)) := by
  have actual := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential
      (fun transcript => policy (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix transcript)) refused bit)
    (QueryImpl.mapStateTBase (lower created credential policy)
      (initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit))
    nativeView (query_source created credential policy refused bit) work before
  rw [← QueryImpl.simulateQ_mapStateTBase_run] at actual
  exact actual

/-- The actual original empty initial client projects to the SAME generic initial client, without an extra selected dispatch, reset or draw. -/
theorem initialized_source {Result : Type} (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Result) :
    Prod.map id nativeView <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential
        (fun transcript => policy (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix transcript))
        refused bit) work).run RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial =
      simulateQ (lower created credential policy)
        ((simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit) work).run initial) :=
  program_source created credential policy refused bit work _


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_low_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_selected_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.ordinary_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.selected_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.challenge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.challenge_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.read_continuation_policy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.read_continuation_policy
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initial_read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initial_read_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initialized_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initialized_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_low_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_source,
  PFunctor.FreeM.liftBind_inj]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_selected_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_low_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.ordinary_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.selected_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.after_selected_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.challenge_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.selected_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initial_read_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.read_continuation_policy]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.ordinary_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.challenge_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initial_read_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.program_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.query_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.initialized_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Source.program_source]
