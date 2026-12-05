-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverWitness
/-! Successful original public designation selectors retain their result under transcript extension. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterTargetCoordinates (ordinalFrom parsedOrdinal returns)

/-- A previously found original Accept ordinal is unchanged by later transcript entries. -/
theorem initial_ordinal_append (wire : RegistrationNativeWire.Wire) (session : Nat)
    (earlier later : List PqxdhDeploymentInterface.Entry) (parsed accepted : Nat)
    (found : ordinalFrom wire session parsed earlier = some accepted) :
    ordinalFrom wire session parsed (earlier ++ later) = some accepted := by
  induction earlier generalizing parsed with
  | nil => simp [ordinalFrom] at found
  | cons first rest ih =>
    by_cases returned : returns session first = true
    · simpa [ordinalFrom, returned] using found
    · simp only [List.cons_append, ordinalFrom, ite_eq_right returned] at found ⊢
      exact ih _ found

/-- The original parsed ordinal is preserved from its actual successful prefix lookup. -/
theorem initial_parsed_ordinal_prefix (wire : RegistrationNativeWire.Wire)
    (earlier later : List PqxdhDeploymentInterface.Entry) (session accepted : Nat)
    (ordered : List.IsPrefix earlier later) (found : parsedOrdinal wire earlier session = some accepted) :
    parsedOrdinal wire later session = some accepted := by
  obtain ⟨tail, rfl⟩ := ordered
  exact initial_ordinal_append wire session earlier tail 0 accepted found

/-- The same already-found original Accept raw packet is retained by transcript extension. -/
theorem initial_accept_prefix (earlier later : List PqxdhDeploymentInterface.Entry) (session : Nat) (raw : Pqxdh.Bytes)
    (ordered : List.IsPrefix earlier later) (found : PqxdhDeploymentTranscript.acceptOf earlier session = some raw) :
    PqxdhDeploymentTranscript.acceptOf later session = some raw := by
  obtain ⟨tail, rfl⟩ := ordered
  unfold PqxdhDeploymentTranscript.acceptOf at found ⊢
  rw [List.findSome?_append, found]
  rfl

/-- The original encapsulation-key selector retains its SAME successful prefix result. -/
theorem initial_encapsulation_key_prefix {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (earlier later : List PqxdhDeploymentInterface.Entry) (session : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (ordered : List.IsPrefix earlier later)
    (found : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto codec earlier session = some publicKey) :
    RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto codec later session = some publicKey := by
  rw [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey_accept] at found ⊢
  obtain ⟨raw, prior, rest⟩ := Option.bind_eq_some_iff.mp found
  rw [initial_accept_prefix earlier later session raw ordered prior]
  exact rest

/-- Original initial designation retains transcript prefix order while keeping failed ordinary attempts. -/
theorem initial_designation_prefix
    (earlier later : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (ordered : List.IsPrefix earlier later) :
    List.IsPrefix (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix earlier)
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix later) := by
  obtain ⟨tail, rfl⟩ := ordered
  refine ⟨RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix tail, ?_⟩
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix, List.filterMap_append]


#guard_full_output_values initial_ordinal_append includes [List.rec, RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom]
#guard_full_output_values initial_parsed_ordinal_prefix includes [initial_ordinal_append]
#guard_full_output_values initial_accept_prefix includes [List.findSome?_append]
#guard_full_output_values initial_encapsulation_key_prefix includes [initial_accept_prefix, RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey_accept]
#guard_full_output_values initial_designation_prefix includes [List.filterMap_append]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinal_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinal_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_parsed_ordinal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_parsed_ordinal_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_accept_prefix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_accept_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_encapsulation_key_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_encapsulation_key_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_designation_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_designation_prefix
