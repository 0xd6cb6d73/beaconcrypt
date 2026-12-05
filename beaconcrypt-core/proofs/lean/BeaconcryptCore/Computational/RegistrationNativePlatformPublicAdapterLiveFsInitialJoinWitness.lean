-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinIndex
/-! Pure initial witness maps retain the same selected session, public key lookup and structural freshness addresses while changing only the captured root coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
variable {source : RegistrationNativeMldsa.Source} {KemSK A B : Type}

/-- Only the witness root changes; all public address coordinates remain the same. -/
def mapWitnessI {budget : PqxdhDeploymentInterface.Budget} (f : A → B)
    (held : WitnessH budget A) : WitnessH budget B :=
  ⟨held.session, held.token, held.owner, f held.root⟩

/-- The original deterministic decoder commutes with an arbitrary root-coordinate map. -/
theorem initial_witness_map (f : A → B) (crypto : FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI A source KemSK) :
    witnessH crypto wire budget (mapStateGI f before) =
      (witnessH crypto wire budget before).map (mapWitnessI f) := by
  cases selected : before.selected with
  | none => simp [witnessH, mapStateGI, selected]
  | some held =>
    simp only [witnessH, mapStateGI, selected, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      mapDispatchGI, mapViewG, Option.bind_map, Option.map_bind, Function.comp_def]
    congr 1
    funext root
    congr 1
    funext accept
    congr 1
    funext key
    congr 1
    funext creation
    split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-- Original public eligibility reads the same token presence and designation transcript. -/
theorem initial_j_map (f : A → B) (crypto : Pqxdh.Crypto)
    (wire : RegistrationNativeWire.Wire) (before : StateGI A source KemSK) :
    jH crypto wire (mapStateGI f before) = jH crypto wire before := by
  cases selected : before.selected with
  | none => simp [jH, mapStateGI, selected]
  | some held => simp [jH, mapStateGI, selected, mapDispatchGI, mapViewG]

/-- Original structural freshness ignores the mapped root and keeps all disclosed addresses. -/
theorem initial_structFresh_map {budget : PqxdhDeploymentInterface.Budget}
    (f : A → B) (held : WitnessH budget A) (history : History source KemSK) :
    StructFreshH (mapWitnessI f held) history ↔ StructFreshH held history := by
  rfl

/-- A successful decoder retains exactly the root of the same captured pre-Build token. -/
theorem initial_witness_captured (crypto : FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI A source KemSK) (held : WitnessH budget A)
    (found : witnessH crypto wire budget before = some held) :
    capturedRoot before = some held.root := by
  simp only [witnessH, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨dispatch, selected, root, token, accept, _accepted, key, _keyFound,
    creation, _creationFound, actual⟩ := found
  split at actual
  · split at actual
    · split at actual
      · have same : root = held.root := congrArg WitnessH.root (Option.some.inj actual)
        simp [capturedRoot, selected, token, same]
      · cases actual
    · cases actual
  · cases actual

#guard_full_output_values mapWitnessI includes [WitnessH.mk]
#guard_full_output_values initial_witness_map includes [Option.bind_map]
#guard_full_output_values initial_j_map includes [Option.isSome_map]
#guard_full_output_values initial_structFresh_map includes [Iff.rfl]
#guard_full_output_values initial_witness_captured includes [Option.bind_eq_some_iff]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.mapWitnessI' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.mapWitnessI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_witness_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_witness_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_j_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_j_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_structFresh_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_structFresh_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_witness_captured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_witness_captured

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
