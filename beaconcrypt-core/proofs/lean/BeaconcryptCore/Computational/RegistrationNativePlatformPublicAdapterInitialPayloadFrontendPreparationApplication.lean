-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality
/-! The actual right-application frontend executes the same left-application preparation and then its literal original service with only the admitted application field replaced. This equality executes the concrete source transcript hash and retains its public effects/state, every refusal and every remaining source leaf. It is not a service confidentiality assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationApplication
open RegistrationServerMaterialFrontend (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore (Prepared prepare resume)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality (application)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEqualityHash (normalize)
variable {n : Nat} {P : Type}

/-- The complete actual Build frontend, with its concrete transcript hash, is the common actual preparation and the same source service with only its admitted application changed. -/
theorem source (handle : Nat) (left right : Slice U8) (same : left.val.length = right.val.length) (before : State) :
    simulateQ (normalize (n := n) (P := P))
        ((RegistrationNativePlatformServerFrontendProgram.program handle (some right)).run before) =
      (do let prepared ← simulateQ normalize (prepare handle (some left) before)
          simulateQ normalize (resume (application right prepared))) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.program_source,
    simulateQ_bind,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.prepare handle left right same before, bind_map_left]

/-- An actual no-demand result/state is unchanged by the application replacement. -/
theorem finished (right : Slice U8)
    (reply : RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8)) (before : State) :
    resume (application right (.finished reply before)) = pure (reply, before) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationApplication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationApplication.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationApplication.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationApplication.finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationApplication.finished
