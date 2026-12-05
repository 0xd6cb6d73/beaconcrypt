-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
/-! Beacon Finish retains its local owners and environment outside the persistent opaque state until the original reached-state commit. World-only frontend callbacks use their source scope certificates; record markers and Beacon-specific primitive accounting therefore remain the original ones. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section FinishLayers
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

abbrev BM := StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT EnvH (OM (n := n) (source := source) (P := P) (KemSK := KemSK)))

/-- Persistent observed work preserves both local Beacon state layers. -/
noncomputable def beaconBaseH
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value :=
  StateT.lift (StateT.lift work)

/-- Complete Finish commits its returned local owners/environment onto the persistent state reached by every World, provider and root leaf. -/
noncomputable def beaconObservedWorkH
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := do
  let before ← liftObservedH getNativeH
  let result ← (work.run before.beacons).run (envPartH before.server.world)
  let current ← liftObservedH getNativeH
  liftObservedH (putNativeH { current with
    beacons := result.1.2
    server := { current.server with world := withEnvH current.server.world result.2 } })
  pure result.1.1

/-- A source-certified World-only frontend AST forwards every actual World effect and preserves the private observation state. -/
noncomputable def frontendObservedH
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := fun owners environment =>
  simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
      ((work.run owners).run environment) (quiet owners environment))

/-- The original Beacon record callback keeps local pre-call markers, World hashing and pure sampled KDF/opening behavior without Server native charges. -/
noncomputable def beaconRecordsH {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationRecordPrimitives.Spec
      (BM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query =>
  frontendObservedH (RegistrationNativeBeaconFrontend.record setup wire query)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet setup wire query)

end FinishLayers
#guard_full_output_values frontendObservedH includes [
  RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict, finishNativeH]
#guard_full_output_values beaconRecordsH includes [RegistrationNativeBeaconFrontend.record,
  RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet]
#guard_full_output_values beaconRecordsH excludes [primitiveH, recordCallbacksH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.BM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.BM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconObservedWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconObservedWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH
