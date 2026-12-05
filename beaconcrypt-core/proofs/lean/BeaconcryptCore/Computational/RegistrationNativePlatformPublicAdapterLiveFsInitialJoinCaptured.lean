-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
/-! The selected pre-Build token retains its actual source coordinate in the stronger initial invariant. Its root constructor is selected precisely at the recorded fresh ordinal, without a caller certificate or a new sample. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (capturedRoot)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (RootO Origin labelsH)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (freshOrdinal)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual captured token has its source origin in the same reached observer log. -/
theorem initial_captured_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before : ClientStateOI n source P KemSK) (valid : InitialInvOI hmac index before)
    (root : RootO) (found : capturedRoot before.1 = some root) :
    Origin index (labelsH before.2.1.1.2.2) root := by
  unfold capturedRoot at found
  cases selected : before.1.selected with
  | none => simp [selected] at found
  | some held =>
    exact (valid.2 held selected).1 held.session root (by simpa [selected] using found)

/-- A captured selected-root constructor is equivalent to its same retained coordinate and fresh ordinal. -/
theorem initial_captured_root_iff (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before : ClientStateOI n source P KemSK) (valid : InitialInvOI hmac index before)
    (root : RootO) (found : capturedRoot before.1 = some root) :
    root.1 = .root ↔ ∃ coordinate, root.2 = some coordinate ∧
      coordinate ∈ labelsH before.2.1.1.2.2 ∧ freshOrdinal coordinate (labelsH before.2.1.1.2.2) = index := by
  have origin := initial_captured_origin hmac index before valid root found
  rcases root with ⟨handle, tag⟩
  cases tag with
  | none =>
    obtain ⟨chain, same⟩ := origin.2
    have exactHandle : handle = .known chain := same
    simp [exactHandle]
  | some coordinate =>
    have retained := origin.2
    constructor
    · intro selected
      exact ⟨coordinate, rfl, retained.1, retained.2.mp selected⟩
    · rintro ⟨chosen, same, _member, ordinal⟩
      cases Option.some.inj same
      exact retained.2.mpr ordinal

#guard_full_output_values initial_captured_origin includes [Option.casesOn, Option.bind_congr']
#guard_full_output_values initial_captured_root_iff includes [initial_captured_origin]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_captured_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_captured_origin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_captured_root_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_captured_root_iff

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
