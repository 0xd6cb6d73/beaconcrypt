-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule
import BeaconcryptCore.Computational.RegistrationNativeKemRosterAlignment
/-! The stop policy is computed from the projected protocol transcript and the actual masked client. Native correspondence uses the maintained source roster invariant and the exact phase/pool read, without a caller read equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
open RegistrationNativePlatformPublicAdapterLiveFsKemInterface (kemLive phaseSecret_kem)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source} {budget : Budget}
private noncomputable abbrev canonical := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

noncomputable def clientStop (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (σ : Session budget) : Policy n source :=
  fun transcript opening => fun
    | .beacon index .kem => decide (index = σ.2.val) && (opening.beacons[index]?).any kemLive
    | .tokenRoot session =>
        RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession canonical transcript session σ.1.val &&
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.tokenRoot session)
            (RegistrationNativeKemServerState.toNative opening (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool Unit))).isSome
    | .tokenInput session =>
        RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession canonical transcript session σ.1.val &&
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.tokenInput session)
            (RegistrationNativeKemServerState.toNative opening (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool Unit))).isSome
    | _ => false

/-- Every retained owner has an actual pool row; the phase guard therefore exactly decides whether its KEM read returns a secret. -/
theorem beacon_available (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (native : RegistrationNativeExperiment.State n KemSK source)
    (aligned : RegistrationNativeKemRosterAlignment.Holds native) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : native.beacons[index]? = some owner) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (.beacon index .kem) native).isSome = kemLive owner := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, found, Option.bind_some, phaseSecret_kem]
  have within : owner.kemHandle < native.pool.keys.length := by
    simpa only [aligned.1, aligned.2 index owner found] using (List.getElem?_eq_some_iff.mp found).1
  simp [apply_ite, List.getElem?_eq_getElem within]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.beacon_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.beacon_available
