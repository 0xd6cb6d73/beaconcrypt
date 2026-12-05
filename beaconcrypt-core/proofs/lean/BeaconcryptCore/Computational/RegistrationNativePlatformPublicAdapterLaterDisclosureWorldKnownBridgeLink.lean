-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeOwnerAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgePeerAtom
/-! Ledger-to-native links for the owner half of the trace bridge (A-FA-17 step V3, R6 owner half).

* `erased_finish`: the first successful Finish of an owner in the erased (ledger) transcript is a successful Finish entry of the native transcript. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- The first successful Finish of `owner` in the erased transcript is a successful native Finish entry. -/
theorem erased_finish (transcript : List RegistrationNativeInterface.Entry) (owner : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.finishOf (transcript.map RegistrationNativeInterface.Entry.erase) owner = some raw) :
    ∃ index, FinishEntry transcript index owner raw := by
  obtain ⟨erased, mem, hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨index, located⟩ := List.mem_iff_getElem?.mp inside
  refine ⟨index, ?_⟩
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [RegistrationNativeInterface.Entry.erase] at hit
  · cases command
    case finish owner' raw' =>
      cases reply with
      | none => simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
      | some bytes =>
        by_cases same : owner' = owner
        · subst same
          simp only [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand, ite_true,
            Option.some.injEq] at hit
          subst hit
          exact ⟨bytes, located⟩
        · simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand, same] at hit
    all_goals simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
  · simp [RegistrationNativeInterface.Entry.erase] at hit

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.erased_finish' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.erased_finish
