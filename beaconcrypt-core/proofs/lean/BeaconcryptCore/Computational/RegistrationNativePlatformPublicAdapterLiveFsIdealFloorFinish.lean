-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl

/-! The complete original Finish controller supplies every preparation, agreement and post-opening floor internally. Its original observed wrapper merges the actual returned owners and environment over the SAME reached Native; all reply, observation and failure outcomes are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH server_table)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Every literal Finish query supplies its actual callback floor without a caller restriction. -/
theorem handler_floor (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed
      rootIndex index packet query).run owners).run environment).run before)) : ServerFloorH result.2.2.1.1 := by
  rcases query with preparation | ⟨owner, oneTime, query⟩
  · cases preparation
    exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.prepare_floor setup index packet
      owners environment before held result reached
  · rcases query with query | ready
    · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.driver_floor setup selected pairs
        publicKey challenge exposed owner oneTime rootIndex query owners environment before held result reached
    · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.post_floor setup.source index owner ready
        owners environment before held result reached

private theorem program_floor (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed
      rootIndex index packet) work).run owners).run environment).run before)) : ServerFloorH result.2.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have actual := handler_floor setup selected pairs publicKey challenge exposed rootIndex index packet query
        owners environment before held middle called
      exact ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 actual result continued

private theorem mask_floor (before : Native n source P) (held : ServerFloorH before) :
    ServerFloorH (maskNative before) := by
  apply (server_table _).mpr
  exact (server_table before).mp held

private theorem rejoin_floor (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1) :
    ServerFloorH (Component.BeaconFinish.rejoin owners environment before).1.1 := by
  apply (server_table _).mpr
  exact (server_table before.1.1).mp held

/-- The complete original observed Finish preserves its same reached Native and returned observations. -/
theorem observed_floor (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) : ServerFloorH result.2.2.1.1 := by
  rw [Component.BeaconFinish.observed_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have actualFloor := program_floor setup selected pairs publicKey challenge exposed rootIndex index packet
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2))
    (mask_floor before.2.1.1 held) actual called
  exact rejoin_floor actual.1.1.2 actual.1.2 actual.2.2 actualFloor

/-- The public Finish wrapper returns the original reply and observations with the actual Server floor. -/
theorem finish_floor (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.BeaconFinish.finish, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact observed_floor setup selected pairs publicKey challenge exposed rootIndex index packet
    ([], before) held actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.handler_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.handler_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.handler_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinishControl.prepare_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.observed_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.observed_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.observed_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.handler_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.finish_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.finish_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.finish_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.observed_floor]
