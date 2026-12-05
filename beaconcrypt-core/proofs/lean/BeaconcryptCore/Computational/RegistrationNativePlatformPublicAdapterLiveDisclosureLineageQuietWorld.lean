-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld
/-! Current administrative World effects retain all established rooted kernels. Creation appends only inactive slots, and phase advancement replaces only inactive slots; every existing established stream retains its owner index and origins. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld (PositionedWorld)
variable {n : Nat} {I KemSK A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)

/-- The excluded operations are precisely the two operations assigning new established roots. -/
def Quiet : (PqxdhRecordLiftInterface.CapabilitySpec n).Domain → Prop
  | .installServer _ _ _ | .installBeacon _ _ _ => False
  | _ => True

/-- Sampling changes the actual primitive counters and caches while retaining all established root-relative kernels. -/
theorem sampled (work : ProbComp A) (before : PqxdhRecordLiftWorld.State n)
    (result : A × PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  exact invariant

/-- Every actual non-install administrative capability preserves every established stream and its existing owner coordinate. -/
theorem capability (query : (PqxdhRecordLiftInterface.CapabilitySpec n).Domain) (quiet : Quiet query)
    (before : PqxdhRecordLiftWorld.State n) (result : (PqxdhRecordLiftInterface.CapabilitySpec n).Range query × PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((PqxdhRecordLiftWorld.capability query).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  cases query with
  | installServer identifier binding ref | installBeacon owner shell ref => exact quiet.elim
  | peerPresent identifier | ownerPresent owner =>
    simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact invariant
  | appendOwner sender identity phase =>
    simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_pure_iff] at supported
    cases supported
    refine ⟨invariant.1, ?_⟩
    intro owner shell kernel found
    by_cases prior : owner < before.owners.length
    · rw [List.getElem?_append_left prior] at found
      exact invariant.2 owner shell kernel found
    · rw [List.getElem?_append_right (Nat.le_of_not_gt prior)] at found
      cases offset : owner - before.owners.length <;> simp only [offset, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at found <;> cases found
  | advanceOwner owner phase =>
    cases selected : before.owners[owner]? with
    | none =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, selected, mem_support_pure_iff] at supported
      cases supported
      exact invariant
    | some current => cases current with
      | established shell kernel =>
        simp only [PqxdhRecordLiftWorld.capability, StateT.run, selected, mem_support_pure_iff] at supported
        cases supported
        exact invariant
      | inactive previous =>
        simp only [PqxdhRecordLiftWorld.capability, StateT.run, selected] at supported
        split at supported
        · rw [mem_support_pure_iff] at supported
          cases supported
          refine ⟨invariant.1, ?_⟩
          intro other shell kernel found
          by_cases same : other = owner
          · subst other
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1] at found
            cases found
          · rw [List.getElem?_set_ne (Ne.symm same)] at found
            exact invariant.2 other shell kernel found
        · rw [mem_support_pure_iff] at supported
          cases supported
          exact invariant
  | hash bytes =>
    simp only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled, StateT.run,
      bind_pure_comp, Functor.map_map, support_map] at supported
    obtain ⟨inner, _, rfl⟩ := supported
    exact invariant

/-- Counted coin/hash/administrative effects preserve the same established root-relative streams. -/
theorem effects (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (quiet : match query with | .inr request => Quiet request | _ => True)
    (before : PqxdhRecordLiftWorld.State n) (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((PqxdhRecordLiftWorld.effects query).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  cases query with
  | inl coin => exact sampled setup serverOrigins beaconOrigins _ (PqxdhRecordLiftWorld.chargeEffect (.inl coin) before) result invariant supported
  | inr request =>
    exact capability setup serverOrigins beaconOrigins request quiet
      (PqxdhRecordLiftWorld.chargeEffect (.inr request) before) result invariant supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.sampled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.sampled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.capability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.capability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.effects
