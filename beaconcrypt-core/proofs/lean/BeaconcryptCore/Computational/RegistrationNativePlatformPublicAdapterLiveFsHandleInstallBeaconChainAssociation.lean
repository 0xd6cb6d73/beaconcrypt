-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconKdfRuns
/-! The maintained root reference supplies exactly the original Beacon send and receive initializer halves. The association follows tagged directions without requiring different bytes or an injective chain interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem beacon_reference_root (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native (sourceRoots crypto root before) ready).root =
      CellService.realize crypto (CellService.ofRoot crypto root) (before.roots ready.reference) := rfl

theorem beacon_reference_initials (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (first second : ChainH)
    (kind : rootReferenceKind (before.roots ready.reference))
    (found : initialChainsH crypto (before.roots ready.reference) = some (first, second)) :
    beaconInitialSourceChains crypto
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native (sourceRoots crypto root before) ready) =
        (renderChain crypto root second, renderChain crypto root first) := by
  have associated := initial_chains_source crypto root (before.roots ready.reference) kind
  rw [found] at associated
  simp only [Option.map_some, Option.some.injEq, Prod.map_def] at associated
  rw [beaconInitialSourceChains, beacon_reference_root]
  exact congrArg Prod.swap associated.symm

theorem beacon_known_root_kind (hmac : PqxdhSecretInputKdf.HmacSha512) (before : StateH n source P KemSK)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (invariant : InvW hmac before)
    (known : KnownH hmac before.2.1 ready.reference (before.1.1.roots ready.reference)) :
    rootReferenceKind (before.1.1.roots ready.reference) :=
  KnownH_kind hmac before.2.1 invariant.cacheKinds ready.reference (before.1.1.roots ready.reference) known

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_initials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_reference_initials
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_known_root_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_known_root_kind
