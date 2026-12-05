-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal
/-! The exact ordinary payload prefix leaves the platform allocator untouched. The reached effectful writer is composed only after the actual protected payload, preserving its source frame and every optional result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal (cacheService)
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame (protect seal_factor)
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls (payloadWriter)
variable {P E : Type}

private theorem aead_apply (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSeal.AeadInput) (cache : CtxRomAuth.CtxRO.QueryCache) :
    (cacheService crypto reserve (.inl input)).run cache =
      pure (some (crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), cache) := rfl

private theorem hash_apply (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (bytes : Pqxdh.Bytes) (cache : CtxRomAuth.CtxRO.QueryCache) :
    (cacheService crypto reserve (.inr (.inl bytes))).run cache =
      (StateT.lift ((simulateQ CtxRomAuth.ctxRandomOracle
        (RawCtxCanonicalSeal.romAdapter crypto payloadWriter (.inr (.inl bytes)))).run cache) : StateT P ProbComp _) := rfl

/-- The actual inner prefix preserves the whole external platform state and the same authoritative ROM cache. -/
theorem protect_source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (cache : CtxRomAuth.CtxRO.QueryCache) :
    (simulateQ (cacheService crypto reserve) (protect input)).run cache =
      (StateT.lift ((simulateQ CtxRomAuth.ctxRandomOracle
        (simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter) (protect input))).run cache) : StateT P ProbComp _) := by
  simp only [protect, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [aead_apply]
  simp only [pure_bind]
  by_cases width : input.context.associatedData.length = 151
  · simp [RawCtxCanonicalSeal.romAdapter, RawCtxSourceSeal.aeadInput,
      width, crypto.aeadSeal_tag_length, StateT.run_bind, StateT.run_pure]
    rw [hash_apply]
    apply StateT.ext
    intro previous
    simp [RawCtxCanonicalSeal.romAdapter, StateT.run_bind, StateT.run_lift, StateT.run_pure]
  · simp [RawCtxCanonicalSeal.romAdapter, width, StateT.run_pure]
    apply StateT.ext
    intro previous
    simp only [StateT.run_lift, StateT.run_pure, pure_bind]

/-- The analysis payload writer returns the same protected bytes that the actual prefix computed; no wire writer or allocator is evaluated here. -/
theorem payload_prefix (crypto : Pqxdh.Crypto) (input : RawCtxSourceSend.SealInput) :
    simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter) (RawCtxSourceSeal.sealInput input) =
      simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter) (protect input) := by
  rw [seal_factor]
  calc
    _ = (simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter) (protect input) >>=
        (pure : Option Pqxdh.Bytes → OracleComp CtxRomAuth.CtxRO (Option Pqxdh.Bytes))) := by
      apply bind_congr
      intro payload
      cases payload <;> rfl
    _ = _ := bind_pure _

/-- Payload protection and the reached native writer have exactly the original result, cache and allocator poststate. -/
theorem seal_source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (cache : CtxRomAuth.CtxRO.QueryCache) :
    (simulateQ (cacheService crypto reserve) (RawCtxSourceSeal.sealInput input)).run cache = (do
      let protectedResult ← (StateT.lift ((simulateQ CtxRomAuth.ctxRandomOracle
        (simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter) (RawCtxSourceSeal.sealInput input))).run cache) : StateT P ProbComp _)
      match protectedResult.1 with
      | none => pure (none, protectedResult.2)
      | some payload => do
          let written ← RegistrationNativePlatformOrdinaryWriter.write reserve ⟨input.sequence, input.context.senderId, payload⟩
          pure (written, protectedResult.2)) := by
  rw [seal_factor, StateT.run_bind, protect_source, payload_prefix]
  apply bind_congr
  intro result
  rcases result with ⟨payload, afterCache⟩
  cases payload <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.protect_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.protect_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.payload_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.payload_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.seal_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.protect_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.protect]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.payload_prefix includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.seal_factor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.seal_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame.seal_factor, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect.protect_source, BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write]
