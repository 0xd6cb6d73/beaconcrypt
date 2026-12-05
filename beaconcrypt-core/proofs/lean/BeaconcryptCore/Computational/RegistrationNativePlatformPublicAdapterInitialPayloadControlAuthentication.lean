-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
/-! The reachable-run control implements source Ed parsing and attached opening with primitive contracts. Malformed-width public keys are rejected by the same checked verifier, and successful parsing preserves the exact original public bytes. This deliberately insecure fixture asserts no authenticity assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed

def parsed (input : Slice U8) : core.result.Result (Std.Array U8 32#usize) Unit :=
  match PqxdhServerAuthExperiment.toWord32 (TranscriptAuthParts.absSlice input) with
  | none => .Err ()
  | some key => .Ok key

/-- Individual parsing/opening operations satisfy the current source's functional contract on every byte string. -/
def functional : RegistrationNativePlatformAuthentication.EdFunctional
    RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto where
  parse := parsed
  publicKey := id
  parseRun input := by
    change (match PqxdhServerAuthExperiment.toWord32 (TranscriptAuthParts.absSlice input) with
      | none => RustM.ok (core.result.Result.Err ())
      | some key => RustM.ok (core.result.Result.Ok key)) = RustM.ok (parsed input)
    unfold parsed
    split <;> rfl
  parseKey := by
    intro input key accepted
    cases found : PqxdhServerAuthExperiment.toWord32 (TranscriptAuthParts.absSlice input) with
    | none => simp only [parsed, found] at accepted; cases accepted
    | some actual =>
      simp only [parsed, found, core.result.Result.Ok.injEq] at accepted
      subst key
      exact (PqxdhServerAuthExperiment.toWord32_some _ _ found).symm
  parseError := by
    intro input error rejected signed
    apply RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.malformed
    intro width
    simp only [parsed, PqxdhServerAuthExperiment.toWord32, dite_eq_left width] at rejected
    cases rejected
  verifyRun _ _ := rfl

/-- The original constructor's pin parser uses exactly the same width conversion and literal public-byte representation. -/
def pins : RegistrationNativePlatformPublicAdapterPinParsing.EdContract view where
  object := id
  error := ()
  operation input := by
    change (match PqxdhServerAuthExperiment.toWord32 (TranscriptAuthParts.absSlice input) with
      | none => RustM.ok (core.result.Result.Err ())
      | some key => RustM.ok (core.result.Result.Ok key)) = RustM.ok (parsed input)
    unfold parsed
    split <;> rfl
  publicBytes _ := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.pins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.pins
