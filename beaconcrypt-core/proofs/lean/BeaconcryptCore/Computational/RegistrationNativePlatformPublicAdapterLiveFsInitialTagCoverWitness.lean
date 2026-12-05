-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverLogRun
/-! Pure captured-coordinate facts of the unchanged original byte decision and witness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag
variable {n : Nat} {KemSK Root : Type} {source : RegistrationNativeMldsa.Source}

/-- A true original byte decision retains its actual original witness and selected address. -/
theorem byte_decision_target {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : StateGI RatchetChain source KemSK)
    (accepted : byteDecision crypto wire budget target winning guess bit value before = true) :
    ∃ held, byteWitness crypto wire budget before = some held ∧ held.session = target := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2).2

/-- Mapping the captured root changes no actual witness address or public-key coordinate. -/
theorem captured_witness_map (f : Root → RatchetChain)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : StateGI Root source KemSK) :
    witnessH crypto wire budget (projCI f before) = mapWitnessH f <$> witnessH crypto wire budget before := by
  cases chosen : before.selected with
  | none => simp [witnessH, projCI, chosen]
  | some held =>
    cases rooted : held.view.tokens held.session with
    | none => simp [witnessH, projCI, chosen, mapDispatchH, mapView, rooted]
    | some root =>
      cases ordinal : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
          (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore) held.session with
      | none => simp [witnessH, projCI, chosen, mapDispatchH, mapView, rooted, ordinal]
      | some accepted =>
        cases key : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
            (RegistrationNativeWire.ledgerCodec wire)
            (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore) held.session with
        | none => simp [witnessH, projCI, chosen, mapDispatchH, mapView, rooted, ordinal, key]
        | some publicKey =>
          cases coordinate : held.view.roster.keys.findIdx? (fun key => decide (key = publicKey)) with
          | none => simp [witnessH, projCI, chosen, mapDispatchH, mapView, rooted, ordinal, key, coordinate]
          | some creation =>
            by_cases ownerFits : creation < held.view.roster.keys.length <;>
              by_cases acceptFits : accepted < budget.accept <;>
                by_cases creationFits : creation < budget.capacity <;>
                  simp [witnessH, projCI, chosen, mapDispatchH, mapView, rooted, ordinal, key, coordinate,
                    ownerFits, acceptFits, creationFits, mapWitnessH]

/-- The original true byte decision supplies an actual opaque-root witness at that SAME address. -/
theorem byte_decision_captured {Value : Type} (f : Root → RatchetChain)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (value : Value) (before : StateGI Root source KemSK)
    (accepted : byteDecision crypto wire budget target winning guess bit value (projCI f before) = true) :
    ∃ held, witnessH crypto wire budget before = some held ∧ held.session = target := by
  obtain ⟨byte, found, target⟩ := byte_decision_target crypto wire budget target winning guess bit value _ accepted
  simp only [byteWitness, Option.map_eq_some_iff] at found
  obtain ⟨word, found, same⟩ := found
  rw [captured_witness_map] at found
  obtain ⟨original, found, mapped⟩ := Option.map_eq_some_iff.mp found
  refine ⟨original, found, ?_⟩
  have first : word.session = byte.session := congrArg
    (fun held : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget => held.session) same
  have second : original.session = word.session := congrArg
    (fun held : WitnessH budget RatchetChain => held.session) mapped
  exact second.trans (first.trans target)

/-- Every decoded witness retains its SAME captured token, transcript and selected public-key index. -/
theorem captured_witness_fields (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI Root source KemSK) (decoded : WitnessH budget Root)
    (found : witnessH crypto wire budget before = some decoded) :
    ∃ held, before.selected = some held ∧ ∃ root, held.view.tokens held.session = some root ∧
      ∃ publicKey,
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
          (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore) held.session = some decoded.session.1.val ∧
        RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
          (RegistrationNativeWire.ledgerCodec wire)
          (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore) held.session = some publicKey ∧
        held.view.roster.keys.findIdx? (fun key => decide (key = publicKey)) = some decoded.session.2.val ∧
        decoded.token = held.session ∧ decoded.owner = decoded.session.2.val ∧ decoded.root = root := by
  simp only [witnessH, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨held, chosen, root, rooted, accepted, ordinal, publicKey, key, creation, coordinate, final⟩ := found
  split_ifs at final with ownerFits acceptFits creationFits
  · have same := Option.some.inj final
    cases same
    exact ⟨held, chosen, root, rooted, publicKey, ordinal, key, coordinate, rfl, rfl, rfl⟩

/-- A true original byte decision supplies the SAME saved dispatch and its actual indexed public key. -/
theorem byte_decision_coordinates {Value : Type} (f : Root → RatchetChain)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool) (value : Value) (before : StateGI Root source KemSK)
    (accepted : byteDecision crypto wire budget target winning guess bit value (projCI f before) = true) :
    ∃ held, before.selected = some held ∧ ∃ root, held.view.tokens held.session = some root ∧
      ∃ publicKey,
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
          (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore) held.session = some target.1.val ∧
        RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
          (RegistrationNativeWire.ledgerCodec wire)
          (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore) held.session = some publicKey ∧
        held.view.roster.keys[target.2.val]? = some publicKey := by
  obtain ⟨decoded, found, same⟩ := byte_decision_captured f crypto wire budget target winning guess bit value before accepted
  obtain ⟨held, chosen, root, rooted, publicKey, ordinal, key, coordinate, _, _, _⟩ :=
    captured_witness_fields crypto wire budget before decoded found
  rw [same] at ordinal coordinate
  refine ⟨held, chosen, root, rooted, publicKey, ordinal, key, ?_⟩
  obtain ⟨bound, matching, _⟩ := List.findIdx?_eq_some_iff_getElem.mp coordinate
  rw [List.getElem?_eq_getElem bound]
  exact congrArg some (of_decide_eq_true matching)


#guard_full_output_values byte_decision_target includes [Bool.and_eq_true_iff, of_decide_eq_true]
#guard_full_output_values captured_witness_map includes [RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.witnessH]
#guard_full_output_values byte_decision_captured includes [byte_decision_target, captured_witness_map]
#guard_full_output_values captured_witness_fields includes [Option.some.inj]
#guard_full_output_values byte_decision_coordinates includes [byte_decision_captured, captured_witness_fields, List.findIdx?_eq_some_iff_getElem]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.byte_decision_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.byte_decision_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.captured_witness_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.captured_witness_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.byte_decision_captured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.byte_decision_captured

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.captured_witness_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.captured_witness_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.byte_decision_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.byte_decision_coordinates
