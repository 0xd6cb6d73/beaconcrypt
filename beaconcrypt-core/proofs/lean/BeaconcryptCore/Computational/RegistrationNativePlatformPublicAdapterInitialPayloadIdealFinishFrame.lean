-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
/-! A completed application is retained only in the terminal established phase, where every later Finish is refused. The literal original and masked Finish controllers therefore preserve the application quotient on both poststates, without changing any pending authentication, material demand, private application result or failure branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication (phase selected)
open RegistrationWorldAgreementCompiler (EnvState)
variable {source : RegistrationNativeMldsa.Source} {Auxiliary : Type}
variable {n : Nat} {KemSK I : Type} {base : OracleSpec I}

private theorem selected_idem (before : RegistrationBeaconReferenceCompiler.SelectedOwner source) :
    selected (selected before) = selected before := by
  simp only [selected, RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem]

def observe {A : Type} (result : (A × RegistrationBeaconReferenceCompiler.SelectedOwner source) × EnvState Auxiliary) :=
  ((result.1.1, selected result.1.2), result.2)

/-- The literal original corrected Finish consults only its phase tag when an earlier application is retained. Pending and failure branches are exactly the original source computation. -/
theorem original_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (packet : Option registration.ResponsePacket) (before : RegistrationBeaconReferenceCompiler.SelectedOwner source)
    (env : EnvState RegistrationServerRoleBackend.State) :
    observe <$> ((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup wire source packet).run before).run env =
      observe <$> ((RegistrationNativePlatformBeaconReferenceFinish.finish setup wire source packet).run (selected before)).run env := by
  cases before with
  | mk pin identity prekey kemHandle kemPublic worldOwner beforePhase history =>
    cases beforePhase with
    | fresh | freshWithCoins scalar | initSent pending oneTime | aborted aborted => rfl
    | established completed =>
      simp only [RegistrationNativePlatformBeaconReferenceFinish.finish, selected, phase,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure, observe]

/-- The actual masked Finish controller has the same operational frame, including its original preparation and material-demand callbacks. No new completion plaintext is forced equal. -/
theorem stage_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (packet : Option registration.ResponsePacket) (before : RegistrationBeaconReferenceCompiler.SelectedOwner source)
    (env : EnvState Auxiliary) :
    observe <$> ((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire selectedSlot knownKeys source packet).run before).run env =
      observe <$> ((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish setup wire selectedSlot knownKeys source packet).run (selected before)).run env := by
  cases before with
  | mk pin identity prekey kemHandle kemPublic worldOwner beforePhase history =>
    cases beforePhase with
    | fresh | freshWithCoins scalar | initSent pending oneTime | aborted aborted => rfl
    | established completed =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, selected, phase,
        StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure, observe]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame.original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame.original_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame.stage_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinishFrame.stage_source
