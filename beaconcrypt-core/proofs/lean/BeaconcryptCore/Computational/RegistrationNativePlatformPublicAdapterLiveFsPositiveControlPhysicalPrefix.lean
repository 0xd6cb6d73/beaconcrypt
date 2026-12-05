-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalBuild
/-! The physical owner used by the actual prefix is the slot allocated by its own Create and advanced by its successful Bundle. Subsequent actual calls preserve that same slot and every other reached effect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {P KemSK E I : Type} {base : OracleSpec I}
section Generic
variable [AdapterSealPrimitive.Operations]

section Raw
variable {source : RegistrationNativeMldsa.Source} (cfg : Runtime n source P KemSK E base)

set_option backward.isDefEq.respectTransparency false in
/-- The original successful raw Create has the same complete successful typed result, with no replacement execution or reached state. -/
theorem raw_create_success_preimage (cells : QueryImpl CellSpec ProbComp)
    (index parsed owner : Nat) (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before after : StateH n source P KemSK)
    (supported : ((some owner, []), after) ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before))) :
    (.ok (some owner), after) ∈ support (simulateQ cells
      ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge edPin mlPin keyId).run before)) := by
  rw [raw_create_run, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  have reply := congrArg (fun point => point.1.1) same
  have state := congrArg Prod.snd same
  cases result : actual.1 with
  | fail error => simp only [result, RegistrationNativeRawAdapter.resultOption] at reply; cases reply
  | div => simp only [result, RegistrationNativeRawAdapter.resultOption] at reply; cases reply
  | ok value => cases value with
    | none => simp only [result, RegistrationNativeRawAdapter.resultOption] at reply; cases reply
    | some selected =>
      have indexEq : selected = owner := Option.some.inj (by
        simpa only [result, RegistrationNativeRawAdapter.resultOption] using reply.symm)
      subst selected
      have actualEq : (.ok (some owner), after) = actual := Prod.ext result.symm state
      rw [actualEq]
      exact called
end Raw

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
variable (cfg : Runtime n source P Unit E base)

/-- The actual owner returned by the same original Create is fresh at its genuinely allocated physical slot, derived from the complete supported result. -/
theorem control_created_owner_physical
    (cells : QueryImpl CellSpec ProbComp)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before after : StateH n source P Unit) (reply : RustM (Option Nat))
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (supported : (reply, after) ∈ support (simulateQ cells
      ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge edPin mlPin keyId).run before)))
    (found : after.1.1.beacons[before.1.1.beacons.length]? = some owner) :
    owner.phase = .fresh ∧ owner.worldOwner = (physicalRosterH before).length ∧
      (physicalRosterH after)[owner.worldOwner]? = some (.inactive .fresh) := by
  obtain ⟨identity, prekey, born, worldOwner, _returned, owners, allocated, roster⟩ :=
    control_create_physical_owner cfg cells edPin mlPin keyId before (reply, after) supported
  rw [owners] at found
  simp only [List.getElem?_concat_length] at found
  have same := (Option.some.inj found).symm
  subst owner
  refine ⟨rfl, allocated, ?_⟩
  change (physicalRosterH after)[worldOwner]? = some (.inactive .fresh)
  rw [allocated, roster]
  simp only [List.getElem?_concat_length]

end Control
end Generic

section Concrete
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable (initial : RegistrationNativeExperiment.Initial n Unit source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
local notation "cfg" => controlRuntime initial prepared

/-- The same actual raw Create and successful Bundle derive physical InitSent readiness internally from the allocated slot; no physical phase is a caller promise. -/
theorem control_publication_physical_ready
    (cells : QueryImpl CellSpec ProbComp) (index createParsed bundleParsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before createdAfter published : StateH n source Unit Unit) (bytes : Pqxdh.Bytes)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (created : ((some before.1.1.beacons.length, []), createdAfter) ∈ support (simulateQ cells
      ((lowH cfg index createParsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)))
    (bundled : ((some bytes, []), published) ∈ support (simulateQ cells
      ((lowH cfg index bundleParsed (.inl (.inr (.bundle before.1.1.beacons.length)))).run createdAfter)))
    (found : createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner) :
    owner.worldOwner = (physicalRosterH before).length ∧
      (physicalRosterH published)[owner.worldOwner]? = some (.inactive .initSent) := by
  let runtime := controlRuntime initial prepared
  have typedCreated := raw_create_success_preimage cfg cells index createParsed before.1.1.beacons.length
    edPin mlPin keyId before createdAfter created
  obtain ⟨fresh, allocated, physical⟩ := control_created_owner_physical cfg cells edPin mlPin keyId
    before createdAfter (.ok (some before.1.1.beacons.length)) owner typedCreated found
  obtain ⟨raw, _sameBytes, typedBundled⟩ := raw_bundle_success_preimage cfg cells index bundleParsed
    before.1.1.beacons.length createdAfter published bytes bundled
  have changed := concrete_bundle_physical_initSent runtime.setup runtime.checks runtime.representation runtime.created runtime.selected
    runtime.pairs runtime.publicKey runtime.challenge cells before.1.1.beacons.length owner createdAfter published raw
    found fresh physical typedBundled
  refine ⟨allocated, ?_⟩
  rw [changed, List.getElem?_set_self', physical]
  rfl

end Concrete

section Server
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {source : RegistrationNativeMldsa.Source} [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Every actual Accept and Build outcome retains the same existing physical InitSent slot. Its identity is carried by the same current owner's immutable metadata. -/
theorem accept_build_physical_ready
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (index token : Nat) (packet : registration.InitPacket) (exposed : Bool)
    (application : Option (Slice U8)) (before accepted built : StateH n source P KemSK)
    (acceptReply : RustM (Option Nat) × List (Option CellService.Handle))
    (buildReply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (owner current : RegistrationNativeBeaconFrontend.Owner source)
    (physical : (physicalRosterH before)[owner.worldOwner]? = some (.inactive .initSent))
    (metadata : RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner)
    (acceptedSupport : (acceptReply, accepted) ∈ support (simulateQ
      (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run before)))
    (builtSupport : (buildReply, built) ∈ support (simulateQ
      (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        token application).run accepted))) :
    (physicalRosterH built)[current.worldOwner]? = some (.inactive .initSent) := by
  have acceptedFrame := accept_physical_roster cfg exposed index packet
    (CellService.impl cfg.setup.source world stop + CellService.coins) before (acceptReply, accepted) acceptedSupport
  have builtFrame := build_physical_roster cfg world stop token application accepted (buildReply, built) builtSupport
  have sameSlot := congrArg RegistrationNativeBeaconFrontend.Owner.worldOwner metadata
  change current.worldOwner = owner.worldOwner at sameSlot
  rw [builtFrame, acceptedFrame, sameSlot]
  exact physical
end Server

section Beacon
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
variable {A : Type}

/-- Actual active preparation and the original adaptive Beacon driver preserve the same physical ready slot while retaining all genuine local, observation and reached H effects. The incoming readiness is the preceding actual publication boundary. -/
theorem prepared_driver_physical_ready
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (index rootIndex : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (preparedResult : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source P KemSK))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (physical : (physicalRosterH before.2)[owner.worldOwner]? = some (.inactive .initSent))
    (preparedSupport : preparedResult ∈ support (simulateQ cells
      ((((prepareFinishH setup index (some packet)).run owners).run environment).run before)))
    (driverSupport : result ∈ support (simulateQ cells
      ((((simulateQ (beaconDriverH setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
        preparedResult.1.1.2).run preparedResult.1.2).run preparedResult.2))) :
    (physicalRosterH result.2.2)[owner.worldOwner]? = some (.inactive .initSent) := by
  have preparedFrame := control_prepare_finish_physical_roster cells setup index owner oneTime pending packet
    owners environment before preparedResult found phase preparedSupport
  have drivenFrame := beacon_driver_program_physical_roster cells setup selected pairs publicKey challenge exposed
    owner oneTime rootIndex work preparedResult.1.1.2 preparedResult.1.2 preparedResult.2 result driverSupport
  rw [drivenFrame, preparedFrame]
  exact physical
end Beacon

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_success_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_success_preimage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_physical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_publication_physical_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_publication_physical_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_build_physical_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_build_physical_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepared_driver_physical_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepared_driver_physical_ready
