-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The live FS witness is computed from a masked client snapshot and privately retained birth metadata. Its construction has no private KEM pool or source-log input; operational correspondence is proved separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open BeaconcryptCore.Refinement
open PqxdhDeploymentInterface (Budget Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Witness depthBound)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (RootInfo blockedOf)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

structure ClientSnapshot (n : Nat) (source : RegistrationNativeMldsa.Source) where
  scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope
  opening : RegistrationNativeKemServerState.State n source
  origin : Option RootInfo

private noncomputable abbrev canonical := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

noncomputable def clientKernel (snapshot : ClientSnapshot n source) : Option ratchet.concrete.ConcreteRatchetKernel :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (recordOwner snapshot.scope.handle)
    (RegistrationNativeKemServerState.toNative snapshot.opening (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool Unit))

noncomputable def clientLink (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : ClientSnapshot n source) : Option RegistrationNativePlatformPublicAdapterLiveFsWitness.Link := do
  let session ← match snapshot.scope.handle with
    | .peer _ => snapshot.origin.bind (·.session)
    | .owner index => RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession canonical transcript index
  RegistrationNativePlatformPublicAdapterLiveFsWitness.link crypto canonical transcript
    (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)
    (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle) snapshot.scope.handle session

noncomputable def clientWitness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : Budget)
    {Value : Type} (value : Value × RegistrationNativeLedger.State) (snapshots : List (ClientSnapshot n source))
    (_history : History source KemSK) : Option (Witness budget) := do
  let snapshot ← snapshots.head?
  let current ← clientKernel snapshot
  let origin ← snapshot.origin
  let linked ← clientLink crypto.crypto value.2.ledger.transcript snapshot
  if value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some snapshot.scope.handle then
    if depthFits : current.refined.control.send_sequence.val < depthBound budget then
      if acceptFits : linked.accept < budget.accept then
        if creationFits : linked.creation < budget.capacity then
          some { target := { session := (⟨linked.accept, acceptFits⟩, ⟨linked.creation, creationFits⟩),
                             direction := RegistrationNativePlatformPublicAdapterLiveFsWitness.direction snapshot.scope.handle,
                             depth := ⟨current.refined.control.send_sequence.val, depthFits⟩ },
                 owner := linked.owner, tokens := [linked.session],
                 blocked := blockedOf crypto origin.kind origin.root current.refined.control.send_sequence.val }
        else none
      else none
    else none
  else none

#guard_full_output_values clientWitness includes [clientKernel, clientLink, blockedOf]
#guard_full_output_values clientWitness excludes [
  RegistrationNativePlatformPublicAdapterLiveFsWitness.witness,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness
