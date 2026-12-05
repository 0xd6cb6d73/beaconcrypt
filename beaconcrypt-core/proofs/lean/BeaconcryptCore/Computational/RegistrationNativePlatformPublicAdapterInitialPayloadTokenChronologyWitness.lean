-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology
/-! Every receipt read from the full source fold has an actual successful Accept closing in that same tape, with the exact source-opening ordinal, packet and registration. The lookup theorem is constructive and starts from the empty receipt table. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (State Receipt scan step close empty)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

def Closing (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) (handle : Nat) (receipt : Receipt) : Prop :=
  match query, reply with
  | .inl (.inr (.accept packet)), .ok (some selected, objects) =>
    ∃ token, objects.tokens selected = some token ∧ handle = selected ∧
      receipt = ⟨before.position, packet, token.registration⟩
  | _, _ => False

private theorem close_lookup (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) (handle : Nat) (receipt : Receipt)
    (recorded : (close query reply before).tokens handle = some receipt) :
    before.tokens handle = some receipt ∨ Closing query reply before handle receipt := by
  cases query with
  | inr refused => cases refused <;> exact Or.inl recorded
  | inl query => cases query with
    | inl coin => exact Or.inl recorded
    | inr command =>
      cases command
      case accept packet =>
        cases reply with
        | fail error | div => exact Or.inl recorded
        | ok pair =>
          rcases pair with ⟨optional, objects⟩
          cases optional with
          | none => exact Or.inl recorded
          | some selected =>
            cases found : objects.tokens selected with
            | none => left; simpa only [close, found] using recorded
            | some token =>
              by_cases different : handle ≠ selected
              · left
                simpa only [close, found, Function.update_of_ne different] using recorded
              · have same : handle = selected := by omega
                subst handle
                right
                refine ⟨token, found, rfl, ?_⟩
                have actual : some (⟨before.position, packet, token.registration⟩ : Receipt) = some receipt := by
                  simpa [close, found] using recorded
                exact (Option.some.inj actual).symm
      all_goals exact Or.inl recorded

def Witness (log : Log n KemSK R P) (seed : State) (handle : Nat) (receipt : Receipt) : Prop :=
  ∃ past event future, log = past ++ event :: future ∧
    match event with
    | .closed query reply _ => Closing query reply (scan past seed) handle receipt
    | _ => False

private theorem witness_append (first rest : Log n KemSK R P) (seed : State) (handle : Nat) (receipt : Receipt)
    (witness : Witness first seed handle receipt) : Witness (first ++ rest) seed handle receipt := by
  obtain ⟨past, event, future, rfl, actual⟩ := witness
  refine ⟨past, event, future ++ rest, ?_, actual⟩
  simp only [List.append_assoc, List.cons_append]

/-- Every folded authentication receipt is either in the supplied initial table or belongs to a literal reached Accept closing in this exact source tape. -/
theorem scan_lookup (log : Log n KemSK R P) (seed : State) (handle : Nat) (receipt : Receipt)
    (recorded : (scan log seed).tokens handle = some receipt) :
    seed.tokens handle = some receipt ∨ Witness log seed handle receipt := by
  induction log using List.reverseRecOn with
  | nil => exact Or.inl recorded
  | append_singleton prior event ih =>
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan_append] at recorded
    change (step event (scan prior seed)).tokens handle = some receipt at recorded
    cases event with
    | opened query stored =>
      rcases ih recorded with original | witness
      · exact Or.inl original
      · exact Or.inr (witness_append prior _ seed handle receipt witness)
    | stage actual =>
      rcases ih recorded with original | witness
      · exact Or.inl original
      · exact Or.inr (witness_append prior _ seed handle receipt witness)
    | closed query reply backend =>
      rcases close_lookup query reply (scan prior seed) handle receipt recorded with earlier | actual
      · rcases ih earlier with original | witness
        · exact Or.inl original
        · exact Or.inr (witness_append prior _ seed handle receipt witness)
      · right
        exact ⟨prior, .closed query reply backend, [], rfl, actual⟩

/-- Starting from the cold empty receipt table, every lookup identifies its actual Accept closing and exact source-authentication ordinal. -/
theorem empty_lookup (log : Log n KemSK R P) (handle : Nat) (receipt : Receipt)
    (recorded : (scan log empty).tokens handle = some receipt) : Witness log empty handle receipt := by
  rcases scan_lookup log empty handle receipt recorded with impossible | actual
  · cases impossible
  · exact actual


/-- A folded receipt identifies its literal successful source Accept, actual retained token and the exact full-tape prefix clock at authentication. -/
theorem accepted (log : Log n KemSK R P) (handle : Nat) (receipt : Receipt)
    (recorded : (scan log empty).tokens handle = some receipt) :
    ∃ past future packet objects backend token,
      log = past ++ [.closed (.inl (.inr (.accept packet))) (.ok (some handle, objects)) backend] ++ future ∧
      objects.tokens handle = some token ∧ receipt.registration = token.registration ∧
      receipt.packet = packet ∧ receipt.callback =
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan past
          RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).position := by
  obtain ⟨past, event, future, reached, actual⟩ := empty_lookup log handle receipt recorded
  cases event with
  | opened query stored | stage stage => exact actual.elim
  | closed query reply backend =>
    cases query with
    | inr refused => cases refused <;> exact actual.elim
    | inl query => cases query with
      | inl coin => exact actual.elim
      | inr command =>
        cases command
        case accept packet =>
          cases reply with
          | fail error | div => exact actual.elim
          | ok pair =>
            rcases pair with ⟨optional, objects⟩
            cases optional with
            | none => exact actual.elim
            | some selected =>
              obtain ⟨token, found, same, equal⟩ := actual
              subst handle
              subst receipt
              refine ⟨past, future, packet, objects, backend, token, ?_, found, rfl, rfl, ?_⟩
              · simpa only [List.append_assoc, List.singleton_append] using reached
              · exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.source_clock past empty
                  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty rfl
        all_goals exact actual.elim

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.scan_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.scan_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.empty_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.empty_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyWitness.accepted
