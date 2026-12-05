-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceDecode

/-! A decoded initial witness selects an actual owner and genuine generated row from the private pool at its unique physical Build opening. The owner-to-handle equality is derived from that initialized frozen source, including when multiple public keys alias. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)





/-- A deterministic decoded witness names an actual source owner and its generated KEM row in exactly the selected pre-Build pool. -/
theorem initialized_decoded_row (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool) (work : OracleComp Combined Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget) (w : Witness budget)
    (found : decode setup.source wire budget result.2.1.1.2.1 result.2.2 result.2.1.1.1.2 = some w) :
    ∃ clock frozen payload owner pair publicKey,
      result.2.2 = some clock ∧ result.2.1.1.2.2 = some frozen ∧
      frozen.1.1.1.1.beacons[w.owner]? = some owner ∧ owner.kemHandle = w.owner ∧
      openingAt clock.sourceOrdinal result.2.1.1.1.2 = some ⟨.inl (.inr (.build w.token (some payload))),
        RegistrationNativePlatformPublicAdapterSourceEvents.store
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)⟩ ∧
      (RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)).backend.1.pool.keys[w.owner]? = some pair ∧
      pair.1 = owner.kemPublic ∧ pair.1 = publicKey ∧
      pair ∈ support (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen) ∧
      ∃ dispatch,
        result.2.1.1.2.1.selected = some dispatch ∧ w.token = dispatch.session ∧
        RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey setup.source.crypto (RegistrationNativeWire.ledgerCodec wire)
          (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore) w.token = some publicKey := by
  let decoded := Classical.choice (decode_receipt setup.source wire budget _ _ _ w found)
  obtain ⟨clock, frozen, payload, timed, stored, session, _ordinal, _objects, opened⟩ :=
    initialized_opening configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bit work result called
      decoded.dispatch decoded.selected
  have sameClock : clock = decoded.marked := Option.some.inj (timed.symm.trans decoded.timed)
  have sameOpening : decoded.opened = ⟨.inl (.inr (.build clock.session (some payload))),
      RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)⟩ := by
    apply Option.some.inj
    rw [← decoded.opening, ← sameClock]
    exact opened
  have sameStore := congrArg Opening.stored sameOpening
  have count : (RegistrationNativePlatformPublicAdapterSourceEvents.store
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)).nextOwner =
      frozen.1.1.1.1.beacons.length := frozen.1.2.base.ownerCount
  have below : w.owner < frozen.1.1.1.1.beacons.length := by
    have bounded := decoded.ownerBound
    rw [sameStore, count] at bounded
    exact bounded
  let owner := frozen.1.1.1.1.beacons[w.owner]'below
  have ownerAt : frozen.1.1.1.1.beacons[w.owner]? = some owner := List.getElem?_eq_getElem below
  obtain ⟨handle, pair, row, publicOwner, generated⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.frozen_owner_row configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned bit work result called frozen stored w.owner owner ownerAt
  have sourceRow : (RegistrationNativePlatformPublicAdapterSourceEvents.store
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)).backend.1.pool.keys[w.owner]? = some pair := by
    rw [physical_pool]
    exact row
  have actualKey : (decoded.opened.stored.backend.1.pool.keys.map Prod.fst)[w.owner]? = some pair.1 := by
    rw [sameStore, List.getElem?_map, sourceRow]
    rfl
  have selectedRow := decoded.creation
  rw [← decoded.owner] at selectedRow
  obtain ⟨keyBound, keyFound, _minimal⟩ := List.findIdx?_eq_some_iff_getElem.mp selectedRow
  have selectedKey : (decoded.opened.stored.backend.1.pool.keys.map Prod.fst)[w.owner]? = some decoded.publicKey := by
    simpa [List.getElem?_eq_getElem keyBound] using keyFound
  have publicKey : pair.1 = decoded.publicKey := Option.some.inj (actualKey.symm.trans selectedKey)
  have tokenSession : clock.session = w.token := session.trans decoded.session.symm
  rw [tokenSession] at opened
  exact ⟨clock, frozen, payload, owner, pair, decoded.publicKey, timed, stored, ownerAt, handle, opened, sourceRow,
    publicOwner, publicKey, generated, decoded.dispatch, decoded.selected, decoded.session, decoded.encapsulation⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_decoded_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_decoded_row
