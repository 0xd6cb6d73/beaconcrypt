-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsLedgerSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
/-! The actual generic public Finish executes exactly one Low Finish, then publishes that same raw input and reply. The equation retains the client and complete Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {Root ObsT KemSK B : Type} {source : RegistrationNativeMldsa.Source}
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- Public Finish runs one literal Low callback before installing its complete native ledger append. -/
theorem ledger_finish_source (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (index : Nat) (raw : Slice U8) (before : StateG Root source KemSK) :
    (ledgerLowG lastOf crypto serverKid bounds (.inl (.inr (.finish index raw)))).run before =
      (fun actual : Option Pqxdh.Bytes × StateG Root source KemSK =>
        (actual.1, { actual.2 with ledger := (RegistrationNativeLedger.record before.ledger
          ⟨.inl (.inr (.finish index (TranscriptAuthParts.absSlice raw))), actual.1⟩) })) <$>
        (lowG lastOf none (.inl (.inr (.finish index raw)))).run before := by
  simp only [ledgerLowG, QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp]
  have original := original_finish_source crypto codec serverKid bounds index raw before.ledger
  have lifted := congrArg (fun work : OracleComp Low (Option Pqxdh.Bytes × RegistrationNativeLedger.State) =>
    (fun actual : (Option Pqxdh.Bytes × RegistrationNativeLedger.State) × StateG Root source KemSK =>
      (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
      (simulateQ (lowG lastOf none) work).run before) original
  simp only [simulateQ_map, StateT.run_map, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
    simulateQ_spec_query, Functor.map_map] at lifted
  convert lifted using 1 <;> rfl

/-- The source equation survives the full Word interpreter, preserving its exact reached backend. -/
theorem stack_finish_source (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT B ProbComp))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) (index : Nat) (raw : Slice U8)
    (before : StateG Root source KemSK × B) :
    (stack (ledgerG lastOf crypto serverKid bounds refused) word
      (.inl (.inl (.inr (.finish index raw))))).run before =
      (fun actual : Option Pqxdh.Bytes × (StateG Root source KemSK × B) =>
        (actual.1, ({ actual.2.1 with ledger := (RegistrationNativeLedger.record before.1.ledger
          ⟨.inl (.inr (.finish index (TranscriptAuthParts.absSlice raw))), actual.1⟩) }, actual.2.2))) <$>
      (stack (lowG lastOf none) word (.inl (.inr (.finish index raw)))).run before := by
  rw [stack_apply, stack_apply]
  simp only [ledgerG]
  rw [ledger_finish_source lastOf crypto serverKid bounds index raw before.1]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  rfl
/-- Appending a native query/reply retains the exact public erasure ledger. -/
theorem record_consistent (before : RegistrationNativeLedger.State) (entry : RegistrationNativeInterface.Entry)
    (prior : RegistrationNativeLedger.Consistent before) : RegistrationNativeLedger.Consistent (RegistrationNativeLedger.record before entry) := by
  unfold RegistrationNativeLedger.Consistent at prior ⊢
  simpa only [RegistrationNativeLedger.record, List.map_append, List.map_cons, List.map_nil] using
    congrArg (fun entries => entries ++ [entry.erase]) prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.ledger_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.ledger_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.stack_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.stack_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.record_consistent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.record_consistent
