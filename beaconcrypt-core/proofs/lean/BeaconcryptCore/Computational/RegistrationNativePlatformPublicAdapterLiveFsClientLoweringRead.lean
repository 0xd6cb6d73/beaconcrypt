-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface
/-! Live reads use the current masked client and the existing pool reveal. A policy-stopped read retains history and raises the sticky flag; every other reply, including none and a locally refused reveal, is recorded once. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (getClient)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- Refusal is checked before issuing the optional pool query. -/
noncomputable def revealKem (refused : Option Nat) (handle : Nat) :
    OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) (Option (Secret source KemSK)) :=
  if refused = some handle then pure none
  else Option.map Secret.kem <$> (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inr handle)

noncomputable def answer (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (refused : Option Nat) (request : Request)
    (opening : RegistrationNativeKemServerState.State n source) :
    OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) (Option (Secret source KemSK)) :=
  match request with
  | .beacon index .kem => match opening.beacons[index]? with
    | none => pure none
    | some owner => if RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner then
        revealKem refused owner.kemHandle else pure none
  | request => pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
      (RegistrationNativeKemServerState.toNative opening PqxdhLiveKemBirth.empty))

noncomputable def afterRead (request : Request) (reply : Option (Secret source KemSK))
    (before : ClientState n source KemSK) : ClientState n source KemSK :=
  { before with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply before.history }

noncomputable def clientRead (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (request : Request) : StateT (ClientState n source KemSK)
      (OracleComp (Spec (n := n) (source := source) (KemSK := KemSK))) (Option (Secret source KemSK)) :=
  fun before => do
    let opening ← getClient
    if policy before.ledger.ledger.transcript opening request then
      pure (none, { before with flag := true })
    else do
      let reply ← answer created credential refused request opening
      pure (reply, afterRead request reply before)

#guard_full_output_values clientRead includes [getClient, answer, afterRead]
#guard_full_output_values answer includes [revealKem,
  RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive,
  RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read]
#guard_full_output_values clientRead excludes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead
