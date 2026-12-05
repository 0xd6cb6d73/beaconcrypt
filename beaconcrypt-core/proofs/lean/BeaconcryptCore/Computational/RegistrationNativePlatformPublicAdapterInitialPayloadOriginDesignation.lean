-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
import BeaconcryptCore.Computational.RegistrationNativeLedger
/-! The original native ledger and the initial-payload public monitor retain the same creation, bundle and acceptance receipts. Challenge operands and private Finish applications disappear from this designation projection. These structural laws are independent of all primitive replies and preserve failed source calls. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor nativeQuery publicReply recordOrdinary)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (designationPrefix)

/-- Keep only actual original recipient-designation calls, including rejected replies. -/
def entry : RegistrationNativeInterface.Entry → Option PqxdhDeploymentInterface.Entry
  | actual@⟨.inl (.inr (.create _ _ _)), _⟩ => some actual.erase
  | actual@⟨.inl (.inr (.bundle _)), _⟩ => some actual.erase
  | actual@⟨.inl (.inr (.accept _)), _⟩ => some actual.erase
  | _ => none

def entries (transcript : List RegistrationNativeInterface.Entry) : List PqxdhDeploymentInterface.Entry :=
  transcript.filterMap entry

/-- The original native recorder appends exactly its own designation projection. -/
theorem record (before : RegistrationNativeLedger.State) (actual : RegistrationNativeInterface.Entry) :
    entries (RegistrationNativeLedger.record before actual).transcript = entries before.transcript ++ (entry actual).toList := by
  simp only [entries, RegistrationNativeLedger.record, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases entry actual <;> rfl

/-- Hiding Finish plaintext and mode-P receives retains the same original designation receipt. -/
theorem ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativeInterface.FullSpec.Range (nativeQuery query)) (before : Monitor) :
    designationPrefix (recordOrdinary query (publicReply query (RegistrationNativeInterface.project .P (nativeQuery query) reply)) before).transcript =
      designationPrefix before.transcript ++ (entry ⟨nativeQuery query, reply⟩).toList := by
  simp only [designationPrefix, recordOrdinary, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> rfl

/-- Every public challenge entry is absent from recipient designation, including refusal and source failure replies. -/
theorem challenge (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response)
    (before : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry) :
    designationPrefix (before ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply]) =
      designationPrefix before := by
  simp only [designationPrefix, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry,
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, List.append_nil]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.ordinary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.ordinary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.challenge' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.challenge
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation
