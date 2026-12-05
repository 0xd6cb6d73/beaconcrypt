-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow
/-! Successful source Accept closings record the actual returned token's registration at the source callback ordinal. The table survives Build consumption and contains no API-attempt clock. The maintained actual-source coverage invariant is established separately; this fold does not infer authentication merely from a handle supplied by a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

structure Receipt where
  callback : Nat
  packet : Slice U8
  registration : peer.ConsumedRegistration

structure State where
  position : Nat
  tokens : Nat → Option Receipt

def empty : State := ⟨0, fun _ => none⟩

noncomputable def close (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) : State :=
  match query, reply with
  | .inl (.inr (.accept packet)), .ok (some handle, objects) =>
    match objects.tokens handle with
    | none => before
    | some token => { before with tokens := (Function.update before.tokens handle
        (some ⟨before.position, packet, token.registration⟩)) }
  | _, _ => before

noncomputable def step (event : Event n KemSK R P) (before : State) : State :=
  match event with
  | .opened _ _ => { before with position := before.position + 1 }
  | .stage _ => before
  | .closed query reply _ => close query reply before

noncomputable def scan (log : Log n KemSK R P) (before : State := empty) : State :=
  log.foldl (fun current event => step event current) before

/-- Authentication receipts follow the actual full source tape and compose with every subsequent callback prefix. -/
theorem scan_append (first second : Log n KemSK R P) (before : State) :
    scan (first ++ second) before = scan second (scan first before) := List.foldl_append

/-- A real callback opening advances the source ordinal once, independently of reads or rejected outer challenge attempts. -/
theorem opened (query : Spec.Domain) (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P) (before : State) :
    step (.opened query stored) before = { before with position := before.position + 1 } := rfl

/-- Successful source acceptance records the actual retained token, not an accept-attempt index or a reconstructed root. -/
theorem accept (packet : Slice U8) (handle : Nat)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (before : State)
    (selected : objects.tokens handle = some token) :
    close (.inl (.inr (.accept packet))) (.ok (some handle, objects)) before =
      { before with tokens := Function.update before.tokens handle (some ⟨before.position, packet, token.registration⟩) } := by
  simp only [close, selected]

/-- Build moves its source token but never erases the historical authentication callback association. -/
theorem build (handle : Nat) (application : Option (Slice U8))
    (reply : RustM (Spec.Range (.inl (.inr (.build handle application))) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : State) : close (.inl (.inr (.build handle application))) reply before = before := by
  cases reply <;> simp only [close]

/-- An acceptance at another fresh session ordinal preserves the exact earlier authentication receipt. -/
theorem accept_other (packet : Slice U8) (handle other : Nat)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (before : State)
    (selected : objects.tokens handle = some token) (different : other ≠ handle) :
    (close (.inl (.inr (.accept packet))) (.ok (some handle, objects)) before).tokens other = before.tokens other := by
  rw [accept packet handle objects token before selected]
  exact Function.update_of_ne different _ _

/-- Source stage observations cannot alter authentication time or token provenance. -/
theorem stage (actual : RegistrationNativePlatformPublicAdapterSourceTrace.Stage) (before : State) :
    step (.stage actual : Event n KemSK R P) before = before := rfl

private theorem close_position (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) (before : State) :
    (close query reply before).position = before.position := by
  unfold close
  repeat' first | rfl | split

/-- The authentication fold uses exactly the same actual source-opening clock as the recorded key-lineage fold. -/
theorem source_clock (log : Log n KemSK R P) (before : State)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (same : before.position = shadow.position) :
    (scan log before).position = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan log shadow).position := by
  induction log generalizing before shadow with
  | nil => exact same
  | cons event rest ih =>
    apply ih
    cases event with
    | opened query stored => simpa only [step, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.step] using congrArg (· + 1) same
    | stage actual =>
      simp only [step, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.step,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.stage]
      split <;> exact same
    | closed query reply backend =>
      change (close query reply before).position =
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query reply shadow).position
      rw [close_position]
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close
      repeat' first | exact same | split

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.opened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.opened

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.accept_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.accept_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.source_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.source_clock
