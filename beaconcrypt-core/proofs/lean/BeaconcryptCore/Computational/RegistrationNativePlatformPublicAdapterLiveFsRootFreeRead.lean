-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface
/-! The private callback record and template-level live read route. Selected KEM handles are refused locally before a reveal query. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeRead
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

structure Callback (n : Nat) (source : RegistrationNativeMldsa.Source) where
  ordinal : Nat
  command : Low.Domain
  opening : RegistrationNativeKemServerState.State n source
  reply : Low.Range command
  obs : Obs

/-- Read the current masked client, stopping locally on a live selected KEM handle. -/
noncomputable def templateRead (selected : Nat)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    OracleComp (Spec (n := n) (source := source) (KemSK := KemSK))
      (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × Bool) := do
  let client ← (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inr (.inl ())))
  match request with
  | .beacon index .kem => match client.beacons[index]? with
    | none => pure (none, false)
    | some owner =>
      if RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner then
        if owner.kemHandle = selected then pure (none, true)
        else (fun secret => (Option.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem secret, false)) <$>
          (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inr owner.kemHandle)
      else pure (none, false)
  | request => pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
      (RegistrationNativeKemServerState.toNative client PqxdhLiveKemBirth.empty), false)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeRead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeRead.templateRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeRead.templateRead
