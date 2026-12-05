-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls
/-! Separate actual payload protection from the reached effectful native frame writer. The exact source order, optional AEAD/hash failures, AD/tag checks and writer None are retained. The result contains only protected payload bytes; sequence and sender come from the same source input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame
open RawCtxSourceSeal

/-- The original inner source program ends after producing the actual protected payload. -/
def protect (input : RawCtxSourceSend.SealInput) : OracleComp SealSpec (Option Pqxdh.Bytes) := do
  let sealed ← SealSpec.query (.inl (aeadInput input))
  match sealed with
  | none => pure none
  | some (body, tag) =>
      if input.context.associatedData.length = 151 then
        if tag.length = 16 then do
          let digest ← SealSpec.query (.inr (.inl (hashInput input tag)))
          match digest with
          | none => pure none
          | some commitment => pure (some (body ++ tag ++ commitment))
        else pure none
      else pure none

/-- The complete actual seal calls the real writer exactly after the reached protected payload; all earlier rejection states are preserved. -/
theorem seal_factor {m : Type → Type} [Monad m] [LawfulMonad m]
    (service : QueryImpl SealSpec m) (input : RawCtxSourceSend.SealInput) :
    simulateQ service (sealInput input) = (do
      let payload ← simulateQ service (protect input)
      match payload with
      | none => pure none
      | some bytes => service (.inr (.inr ⟨input.sequence, input.context.senderId, bytes⟩))) := by
  unfold sealInput protect
  simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]
  apply bind_congr
  intro sealed
  cases sealed with
  | none => simp only [simulateQ_pure, pure_bind]
  | some pair =>
    rcases pair with ⟨body, tag⟩
    dsimp only
    split
    · split
      · simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]
        apply bind_congr
        intro digest
        cases digest <;> simp only [simulateQ_pure, pure_bind, simulateQ_spec_query, frame]
      · simp only [simulateQ_pure, pure_bind]
    · simp only [simulateQ_pure, pure_bind]

open Classical in
/-- The inner prefix invokes no frame writer and therefore cannot allocate or publish a failed attempt early. -/
theorem protect_no_writer (input : RawCtxSourceSend.SealInput) :
    (protect input).IsQueryBoundP (fun query => match query with | .inr (.inr _) => True | _ => False) 0 := by
  classical
  unfold protect
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp
  · intro sealed _
    cases sealed with
    | none => simp
    | some pair =>
      rcases pair with ⟨body, tag⟩
      dsimp only
      split
      · split
        · apply isQueryBoundP_bind (n := 0) (m := 0)
          · simp
          · intro digest _
            cases digest <;> simp
        · simp
      · simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.protect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.protect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.seal_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.seal_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.protect_no_writer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.protect_no_writer

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.protect includes [BeaconcryptCore.Computational.RawCtxSourceSeal.aeadInput, BeaconcryptCore.Computational.RawCtxSourceSeal.hashInput]
