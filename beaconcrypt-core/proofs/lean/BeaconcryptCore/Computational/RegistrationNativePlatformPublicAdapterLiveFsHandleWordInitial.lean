-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
/-! Live Word initialization derives opaque directional chains and first-record material through the existing cell service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
/-! This shared first-record core performs cell derivation; source-specific accounting and seal/open publication belong to its callers. -/
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Root references contain a known root or the selected root, rather than a ratchet-lineage coordinate. -/
def rootReferenceKind : Handle → Prop
  | .known _ => True
  | .root => True
  | .lineage _ _ => False

/-- Both initial chains are opaque when their root is selected. Known roots use their original production initializer. -/
noncomputable def initialChainsH (source : FixedHkdfSha512NoSaltSource) : Handle → Option (ChainH × ChainH)
  | .known chain =>
      let halves := CellService.halves
        (PqxdhServerAuthKeySchedule.initializer source (RawCtxSelectedQueryTrace.rootVector chain))
      some ((Direction.serverToBeacon,
          RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.known
            (RawCtxFreshChainCut.concreteChain (halves .serverToBeacon))),
        (Direction.beaconToServer,
          RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.known
            (RawCtxFreshChainCut.concreteChain (halves .beaconToServer))))
  | .root => some ((.serverToBeacon, .lineage 0), (.beaconToServer, .lineage 0))
  | .lineage _ _ => none

/-- The original first Server send and matching successful Beacon opening have complementary counters and the same retained opposite chain. -/
def postBirthH (beacon : Bool) (nextFirst second : ChainH) : RustM KernelH :=
  if beacon then RefinedRatchet.from_counters RatchetMaterial 0#u64 1#u64 second nextFirst
  else RefinedRatchet.from_counters RatchetMaterial 1#u64 0#u64 nextFirst second

/-- This core returns the first message material and the actual post-first-step kernel shape, without revealing an initializer half or a next chain. -/
noncomputable def prepareBirthH (source : FixedHkdfSha512NoSaltSource) (beacon : Bool) (rootHandle : Handle) :
    OracleComp (CellService.Spec + unifSpec) (Option (RustM KernelH × RatchetMaterial)) :=
  match initialChainsH source rootHandle with
  | none => pure none
  | some (first, second) => do
      let (nextFirst, material) ← chainStep first
      pure (some (postBirthH beacon nextFirst second, material))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootReferenceKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootReferenceKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.postBirthH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.postBirthH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareBirthH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareBirthH
