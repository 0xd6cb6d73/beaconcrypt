-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildSupport
/-! The optional record Server is a separate projection from frontend ownership and root references. These local actual-handler frames preserve that complete opaque store while retaining every reached auxiliary, primitive, provider, receipt and platform effect. Source rendering maps the same store without assuming kernel injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The entire optional record Server is distinct from the frontend control, pin and token roster. -/
def serverStoreH (before : StateH n source P KemSK) :
    Option (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH) :=
  before.1.1.server.world.world.server

/-- The actual current uniform mask preserves every Server metadata and peer-store field. -/
theorem server_store_mask (before : StateH n source P KemSK) :
    serverStoreH ((maskNativeH before.1.1, before.1.2), before.2) = serverStoreH before := rfl

/-- Equality of the complete opaque store gives equality of its source rendering without injectivity. -/
theorem server_store_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before after : StateH n source P KemSK)
    (same : serverStoreH after = serverStoreH before) :
    (projW crypto root after).1.1.1.server.world.world.1.server =
      (projW crypto root before).1.1.1.server.world.world.1.server :=
  congrArg (Option.map (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer
    (renderKernel crypto root))) same

private theorem mapped_projection {I A Value S Field : Type} {spec : OracleSpec I}
    {work : OracleComp spec A} {finish : A → Value × S}
    (project : S → Field) (before : S) (result : Value × S)
    (supported : result ∈ support (finish <$> work))
    (preserves : ∀ actual, project (finish actual).2 = project before) :
    project result.2 = project before :=
  Exists.elim (OracleComp.mem_support_map_peel finish work supported)
    (fun actual fields => (congrArg (fun point => project point.2) fields.2).trans (preserves actual))

/-- Actual counted World sampling changes its real counters and caches while retaining the entire Server store. -/
theorem sampled_server_store {Value : Type} (work : ProbComp Value) (before : WorldH n)
    (result : Value × WorldH n) (supported : result ∈ support ((sampledH work).run before)) :
    result.2.server = before.server :=
  mapped_projection (fun state : WorldH n => state.server) before result
    (by simpa only [sampledH, StateT.run, bind_pure_comp] using supported) (fun _ => rfl)

/-- Every actual non-install administrative capability retains the full Server store. -/
theorem capability_server_store
    (query : (PqxdhRecordLiftInterface.CapabilitySpec n).Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet query)
    (before : WorldH n)
    (result : (PqxdhRecordLiftInterface.CapabilitySpec n).Range query × WorldH n)
    (supported : result ∈ support ((capabilityH query).run before)) :
    result.2.server = before.server := by
  cases query with
  | peerPresent key => exact congrArg (fun point => point.2.server) (OracleComp.eq_of_mem_support_pure _ supported)
  | ownerPresent owner => exact congrArg (fun point => point.2.server) (OracleComp.eq_of_mem_support_pure _ supported)
  | appendOwner sender identity phase => exact congrArg (fun point => point.2.server) (OracleComp.eq_of_mem_support_pure _ supported)
  | installServer key binding kernel | installBeacon owner shell kernel => exact quiet.elim
  | advanceOwner owner phase =>
      simp only [capabilityH, StateT.run] at supported
      split at supported <;> first
        | exact congrArg (fun point => point.2.server) (OracleComp.eq_of_mem_support_pure _ supported)
        | split at supported <;>
            exact congrArg (fun point => point.2.server) (OracleComp.eq_of_mem_support_pure _ supported)
  | hash bytes =>
      simp only [capabilityH, StateT.run, bind_pure_comp] at supported
      exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
        (fun actual fields => (congrArg (fun point => point.2.server) fields.2).trans
          (sampled_server_store _ before actual fields.1))

/-- The real pre-effect charge and every original non-install World branch preserve the full Server store. -/
theorem effects_server_store
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (quiet : match query with
      | .inl _ => True
      | .inr request => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet request)
    (before : WorldH n)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × WorldH n)
    (supported : result ∈ support ((effectsH query).run before)) :
    result.2.server = before.server := by
  cases query with
  | inl coin => exact sampled_server_store (unifSpec.query coin) (chargeKindH _ before) result supported
  | inr request => exact capability_server_store request quiet (chargeKindH _ before) result supported

/-- The actual World lens lifts a local full-store frame while retaining every reached World and outer state. -/
theorem world_server_store {Value : Type}
    (work : StateT (WorldH n)
      (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec)) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before.1.1.server.world.world),
      actual.2.server = before.1.1.server.world.world.server)
    (supported : result ∈ support ((worldWorkH work).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  exact Exists.elim supported (fun actual fields =>
    (congrArg (fun point : Value × StateH n source P KemSK => serverStoreH point.2) fields.2).symm.trans (frame actual fields.1))

/-- The actual private provider retains the entire Server store and its complete reached provider state. -/
theorem provider_server_store {Value : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  mapped_projection serverStoreH before result
    (by simpa only [providerWorkH, StateT.run] using supported) (fun _ => rfl)

/-- Stateful platform work preserves the entire Server store without constraining its platform effects. -/
theorem platform_server_store {Value : Type} (work : StateT P ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  mapped_projection serverStoreH before result
    (by simpa only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported)
    (fun _ => rfl)

/-- Every classical backend result keeps the full Server store while retaining its real auxiliary and mask effects. -/
theorem primitive_server_store {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  mapped_projection serverStoreH before result
    (by simpa only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map] using supported)
    (fun _ => rfl)

/-- The original post-call accounting mask preserves the full store already derived from the actual body. -/
theorem finish_native_server_store {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), serverStoreH actual.2 = serverStoreH before)
    (supported : result ∈ support ((finishNativeH work).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : Value × StateH n source P KemSK => serverStoreH point.2) fields.2).trans
        ((server_store_mask actual.2).trans (frame actual fields.1)))

/-- A restricted unchanged adaptive program composes local store frames through its complete reached states. -/
theorem simulate_server_store {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (allowed : spec.Domain → Prop)
    (frame : ∀ query, allowed query → ∀ before actual,
      actual ∈ support ((impl query).run before) → serverStoreH actual.2 = serverStoreH before)
    (work : OracleComp spec Value) (safe : work.AllQueriesSatisfy allowed)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      exact congrArg (fun point => serverStoreH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  | query_bind query next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at safe
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      exact supported.elim (fun middle fields =>
        (ih middle.1 (safe.2 middle.1) middle.2 result fields.2).trans
          (frame query safe.1 before middle fields.1))

/-- Fresh Beacon rejoin keeps the actual reached Server store rather than restoring an older World. -/
theorem rejoin_beacon_server_store (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) :
    serverStoreH (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH owners environment before) =
      serverStoreH before := rfl

/-- The original two local Beacon layers commit onto the fresh state reached by their actual body. -/
theorem beacon_work_server_store {Value : Type}
    (work : StateT (RegistrationNativeBeaconFrontend.State source) (StateT EnvH
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support
      (((work.run (maskNativeH before.1.1).beacons).run (envPartH (maskNativeH before.1.1).server.world)).run
        ((maskNativeH before.1.1, before.1.2), before.2)),
      serverStoreH actual.2 = serverStoreH before)
    (supported : result ∈ support ((beaconWorkH work).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : Value × StateH n source P KemSK => serverStoreH point.2) fields.2).trans
        ((rejoin_beacon_server_store actual.1.1.2 actual.1.2 actual.2).trans (frame actual fields.1)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.serverStoreH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.serverStoreH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_store_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_store_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_store_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_store_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.capability_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.capability_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effects_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effects_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rejoin_beacon_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rejoin_beacon_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_work_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_work_server_store
