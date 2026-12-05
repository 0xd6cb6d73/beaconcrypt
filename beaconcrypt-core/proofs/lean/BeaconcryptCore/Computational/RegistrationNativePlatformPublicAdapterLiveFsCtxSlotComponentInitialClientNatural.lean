-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialClientSource

/-! The actual initial-client program is natural under the existing handle-to-byte realization. The same selected metadata, lower core, initial transcript and private application results are retained; no inverse, injectivity or caller body/source condition is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
local notation "HandleSpec" => VSpec Handle (List (Option Handle)) source KemSK

/-- Realize only the root coordinates of the SAME saved selected metadata. -/
def mapDispatch (f : Handle → RatchetChain) (before : Dispatch Handle) : Dispatch RatchetChain :=
  ⟨before.session, before.left, before.right, before.bit, mapView f before.opening,
    mapRoots f before.roots, before.publicBefore, before.apiPosition, before.sourceOrdinal⟩

/-- Preserve every actual initial field while realizing the lower core and saved root coordinates. -/
def mapState (f : Handle → RatchetChain) (before : State Handle source KemSK) : State RatchetChain source KemSK :=
  ⟨projC f before.lower, before.selected.map (mapDispatch f), before.transcript, before.application, before.sourceOrdinal⟩

/-- The public complete low_natural equality determines the SAME actual getter/reply continuation by exact dependent free-node inversion. -/
theorem after_low_natural (f : Handle → RatchetChain)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (reply : Low.Range query) (observed : List (Option Handle))
    (opening : View Handle) (before : StateG Handle source KemSK) :
    afterLowG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed currentScope query reply
        (toObs f observed) (mapView f opening) (projC f before) =
      projC f (afterLowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last currentScope query reply observed opening before) := by
  have actual := low_natural f currentScope query before
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_pure, map_bind, map_pure, tau] at actual
  obtain ⟨headEq, tailEq⟩ := (PFunctor.FreeM.liftBind_inj (P := (HandleSpec).toPFunctor) _ _ _ _).mp actual
  cases headEq
  have second := congrFun tailEq opening
  obtain ⟨headEq, tailEq⟩ := (PFunctor.FreeM.liftBind_inj (P := (HandleSpec).toPFunctor) _ _ _ _).mp second
  cases headEq
  have final := congrFun tailEq (reply, observed)
  exact congrArg Prod.snd ((OracleComp.pure_inj _ _).mp final)

/-- The actual selected Build update realizes its reached core and SAME saved opening/roots/positions without identifying aliases. -/
theorem after_selected_natural (f : Handle → RatchetChain) (bit : Bool) (session : Nat) (left right : Slice U8)
    (opening : View Handle) (before : State Handle source KemSK)
    (reply : Option PqxdhServerRegistrationPublication.Response) (observed : List (Option Handle)) :
    afterSelected RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right
        (mapView f opening) (mapState f before) reply (toObs f observed) =
      mapState f (afterSelected RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
        bit session left right opening before reply observed) := by
  simp only [mapState, afterSelected, mapDispatch, Option.map_some]
  erw [after_low_natural]
  rfl

/-- Ordinary callbacks realize the SAME returned core and actual public/private receipts. -/
theorem ordinary_natural (f : Handle → RatchetChain)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : State Handle source KemSK) :
    simulateQ (tau f) ((ordinary RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed query).run (mapState f before)) =
      Prod.map id (mapState f) <$> (ordinary RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last query).run before := by
  have sameLow : simulateQ (tau f)
      (lowG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed none (.inl query) (mapState f before).lower) =
      Prod.map id (projC f) <$>
        (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last none (.inl query) before.lower) :=
    low_natural f none (.inl query) before.lower
  simp only [ordinary, StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [sameLow]
  simp only [bind_map_left]
  congr 1

/-- Selected Build realizes the actual getter/reply and complete saved metadata at the SAME handle state. -/
theorem selected_natural (f : Handle → RatchetChain) (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State Handle source KemSK) :
    simulateQ (tau f) ((selectedBuild RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right).run (mapState f before)) =
      Prod.map id (mapState f) <$>
        (selectedBuild RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last bit session left right).run before := by
  change ((do
    let opening ← (HandleSpec).query .view
    let called ← (HandleSpec).query (.low opening.parsed
      (.inl (.inr (.build session (some (if bit then right else left))))))
    pure (called.1, afterSelected RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed
      bit session left right (mapView f opening) (mapState f before) called.1 (toObs f called.2))) : OracleComp HandleSpec _) = ((do
    let opening ← (HandleSpec).query .view
    let called ← (HandleSpec).query (.low opening.parsed
      (.inl (.inr (.build session (some (if bit then right else left))))))
    pure (called.1, mapState f (afterSelected RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
      bit session left right opening before called.1 called.2))) : OracleComp HandleSpec _)
  congr 1
  funext opening
  congr 1
  funext called
  erw [after_selected_natural]

/-- Exact optional KEM read continuation naturality follows from the public complete read_natural syntax equation at its SAME arbitrary read decision. -/
theorem read_continuation_natural (f : Handle → RatchetChain) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Handle source KemSK) (decision : ReadReply source KemSK) :
    simulateQ (tau f) (readK (ObsT := RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) refused request (projC f before) decision) =
      Prod.map id (projC f) <$> readK (ObsT := List (Option Handle)) refused request before decision := by
  have actual := read_natural f refused request before
  simp only [readG, StateT.run] at actual
  obtain ⟨headEq, tailEq⟩ := (PFunctor.FreeM.liftBind_inj (P := (HandleSpec).toPFunctor) _ _ _ _).mp actual
  cases headEq
  exact congrFun tailEq decision

/-- Original challenge admission and refusal depend only on preserved public fields; every actual receipt/tick and selected state realizes unchanged. -/
theorem challenge_natural (f : Handle → RatchetChain) (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State Handle source KemSK) :
    simulateQ (tau f) ((challenge RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right).run (mapState f before)) =
      Prod.map id (mapState f) <$>
        (challenge RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last bit session left right).run before := by
  have admitted : (mapState f before).selected.isSome = before.selected.isSome := by
    simp only [mapState, Option.isSome_map]
  simp only [challenge, StateT.run, admitted]
  split
  · have sameSelected : simulateQ (tau f)
        (selectedBuild RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed bit session left right (mapState f before)) =
        Prod.map id (mapState f) <$>
          (selectedBuild RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last bit session left right before) :=
      selected_natural f bit session left right before
    simp only [simulateQ_bind, simulateQ_pure, map_bind, map_pure]
    rw [sameSelected]
    simp only [bind_map_left]
    congr 1
  · simp only [simulateQ_pure, map_pure]
    rfl

/-- The original initial transcript's designationPrefix is retained by realization, with the SAME optional KEM result/core and all private metadata. -/
theorem initial_read_natural (f : Handle → RatchetChain) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State Handle source KemSK) :
    simulateQ (tau f) ((InitialClient.read (ObsT := RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) refused request).run (mapState f before)) =
      Prod.map id (mapState f) <$>
        (InitialClient.read (ObsT := List (Option Handle)) refused request).run before := by
  simp only [InitialClient.read, StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  change ((do
    let decision ← (HandleSpec).query (.read
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
    let result ← simulateQ (tau f) (readK refused request (projC f before.lower) decision)
    pure (result.1, { mapState f before with lower := result.2 })) : OracleComp HandleSpec _) = ((do
    let decision ← (HandleSpec).query (.read
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix before.transcript) request)
    let result ← readK refused request before.lower decision
    pure (result.1, mapState f { before with lower := result.2 })) : OracleComp HandleSpec _)
  congr 1
  funext decision
  erw [read_continuation_natural]
  simp only [bind_map_left]
  congr 1

/-- Every actual initial query realizes without a body, state, success or freshness certificate. -/
theorem query_natural (f : Handle → RatchetChain) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State Handle source KemSK) :
    simulateQ (tau f)
        ((initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit query).run (mapState f before)) =
      Prod.map id (mapState f) <$>
        (initialG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last refused bit query).run before := by
  cases query with
  | inl query =>
    cases query with
    | inl query => exact ordinary_natural f query before
    | inr query =>
      cases query with
      | build session left right => exact challenge_natural f bit session left right before
  | inr request => exact initial_read_natural f refused request before

/-- The SAME arbitrary adaptive initial program and COMPLETE changing client state commute with handle realization. Alias values and every actual private result are retained. -/
theorem program_natural {Result : Type} (f : Handle → RatchetChain) (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Result)
    (before : State Handle source KemSK) :
    simulateQ (tau f)
        ((simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit) work).run (mapState f before)) =
      Prod.map id (mapState f) <$>
        (simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last refused bit) work).run before := by
  have actual := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (initialG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last refused bit)
    (QueryImpl.mapStateTBase (tau f) (initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit))
    (mapState f) (fun query before => (query_natural f refused bit query before).symm) work before
  rw [← QueryImpl.simulateQ_mapStateTBase_run] at actual
  exact actual.symm

/-- Realization of the original empty client is exactly empty, without a sampled root or selected state. -/
theorem initial_state (f : Handle → RatchetChain) :
    mapState f (initial (Root := Handle) (source := source) (KemSK := KemSK)) = initial := rfl

/-- Whole initialized client naturality preserves the FULL returned client state and original program. -/
theorem initialized_natural {Result : Type} (f : Handle → RatchetChain) (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Result) :
    simulateQ (tau f)
        ((simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed refused bit) work).run initial) =
      Prod.map id (mapState f) <$>
        (simulateQ (initialG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last refused bit) work).run initial :=
  program_natural f refused bit work initial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapDispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapDispatch
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_low_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_low_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_selected_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_selected_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.ordinary_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.ordinary_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.selected_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.selected_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.read_continuation_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.read_continuation_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.challenge_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.challenge_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initial_read_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initial_read_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.query_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.query_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.program_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.program_natural
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initial_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initial_state
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initialized_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initialized_natural

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapDispatch includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapRoots]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapState includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.projC,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.mapDispatch]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_low_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_natural,
  PFunctor.FreeM.liftBind_inj]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_selected_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_low_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.ordinary_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.selected_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.after_selected_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.read_continuation_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.read_natural,
  PFunctor.FreeM.liftBind_inj]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.challenge_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.selected_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initial_read_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.read_continuation_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.query_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.ordinary_natural,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.challenge_natural,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initial_read_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.program_natural includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.query_natural]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.initialized_natural includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialClient.Natural.program_natural]
