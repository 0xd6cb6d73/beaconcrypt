-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsTypedWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentLowWord

/-! The original raw adapter makes at most one typed request of its same Fin12 class. The actual low wrapper retains the fixed decoder, pre-tick exposure and complete reply/observations/reached Word while supplying all class and plaintext facts internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E A : Type} {base : OracleSpec I}

/-- Actual controller costs indexed by the original Fin12 core classes. -/
def coreCost (kind : QueryClass) (index : Fin 12) : Nat :=
  match index.val with
  | 2 | 3 | 7 => match kind with | .hash => 1 | _ => 0
  | 4 => match kind with | .hash => 3 | .seal => 1 | .raw => 0
  | 5 => match kind with | .hash => 4 | .seal => 0 | .raw => 1
  | 8 | 10 => match kind with | .raw => 0 | _ => 1
  | 9 | 11 => openingCost kind
  | _ => 0

/-- The exact typed and core allowance tables agree without a parser or reply hypothesis. -/
theorem typed_cost_kind (kind : QueryClass) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    typedCost kind query = coreCost kind (RegistrationNativeRawAdapter.kind query) := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> rfl

variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The source-neutral parser preserves its actual Rust/Option outcomes and same command class at every entering state. -/
theorem raw_adapter_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeInterface.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed)
      (RegistrationNativeRawAdapter.adapter wire query)).run before).IsQueryBoundP
      (servicePredicate kind) (coreCost kind (RegistrationNativeLedgerCaps.coreKind query)) := by
  have bounded := FinitePartitionQueryBounds.weighted_bound RegistrationNativeRawAdapter.kind (coreCost kind)
    (fun index => if RegistrationNativeLedgerCaps.coreKind query = index then 1 else 0)
    (Component.Commands.typedQueries cfg rootIndex exposed) (servicePredicate kind)
    (RegistrationNativeRawAdapter.adapter wire query)
    (RegistrationNativeRawAdapter.query_bound wire query)
    (fun typed current => by
      rw [← typed_cost_kind]
      exact typed_query_class kind cfg rootIndex exposed typed current) before
  simpa using bounded

/-- Any adaptive typed program preserves the internally established byte cap through its entire changing observed state. -/
theorem typed_program_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    apply allQueriesSatisfy_bind (typed_query_fits cfg rootIndex exposed query before)
    intro actual
    exact ih actual.1 actual.2

/-- Actual low work uses its fixed raw wire and actual exposure, with a full-state class allowance and no callback certificate. -/
theorem low_query_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) :
    ((Component.Commands.lowQueries cfg rootIndex parsed query).run before).IsQueryBoundP
      (servicePredicate kind)
      (coreCost kind (RegistrationNativeLedgerCaps.coreKind
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query))) := by
  dsimp only [Component.Commands.lowQueries, StateT.run]
  rw [isQueryBoundP_map_iff]
  cases query with
  | inl query =>
    cases query with
    | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query]
      exact raw_adapter_class kind cfg rootIndex _ RegistrationNativeConcreteCodec.wire (.inl coin) ([], before)
    | inr command =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query]
      exact raw_adapter_class kind cfg rootIndex _ RegistrationNativeConcreteCodec.wire
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) ([], before)
  | inr refused =>
    cases refused with
    | serverSend key bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter]
      exact raw_adapter_class kind cfg rootIndex _ RegistrationNativeConcreteCodec.wire (.inr (.serverSend key bytes)) ([], before)
    | beaconSend owner bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter]
      exact raw_adapter_class kind cfg rootIndex _ RegistrationNativeConcreteCodec.wire (.inr (.beaconSend owner bytes)) ([], before)

/-- The raw parser and both internal refused-send constructors preserve the original internally proved plaintext cap. -/
theorem low_query_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) :
    ((Component.Commands.lowQueries cfg rootIndex parsed query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  dsimp only [Component.Commands.lowQueries, StateT.run]
  rw [AllQueriesSatisfy, isQueryBound_map_iff]
  exact typed_program_fits cfg rootIndex _ _ ([], before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coreCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coreCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_cost_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_cost_kind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_adapter_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_adapter_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_program_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_program_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coreCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_cost_kind includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typedCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_adapter_class includes [
  BeaconcryptCore.Computational.FinitePartitionQueryBounds.weighted_bound,
  BeaconcryptCore.Computational.RegistrationNativeRawAdapter.query_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_program_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_adapter_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_query_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_program_fits]
