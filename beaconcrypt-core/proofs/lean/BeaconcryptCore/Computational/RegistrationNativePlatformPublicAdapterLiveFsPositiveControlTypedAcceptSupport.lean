-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnershipAuth
/-! The original typed Accept first increments the actual parsed-attempt counter through its native Get/Put boundary, then executes the same Current pin/authentication/replay/driver/retention action. Exact run equations retain every reached private state and observation rather than replacing the public wrapper or its source counter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- The actual typed-attempt update keeps its current mask and all unrelated observed/private state. -/
def observedTick {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : List (Option Handle) × StateH n source P KemSK) :=
  (before.1, ((maskNativeH {before.2.1.1 with parsedAccepts := before.2.1.1.parsedAccepts + 1}, before.2.1.2), before.2.2))

/-- The literal Current tick increments the actual pre-call attempt counter and retains its complete reached state. -/
theorem current_tick_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (before : List (Option Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary .tick) before = pure ((), observedTick before) := by
  simp only [currentRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, acceptHandlerH, serverSideH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run,
    pure_bind, map_pure, simulateQ_pure]
  rfl

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual typed Accept derives supported allocation after the original counter update and its own same-packet pin/authentication branch. -/
theorem control_current_typed_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧ after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_accept_supported initial prepared exposed index world stop
    packet identity keys identityRead tupleRead (observedTick before) empty
  refine ⟨ready, after, ?_, fields⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, current_bind_run, current_tick_run, pure_bind]
  exact member

/-- The actual public H Accept wrapper returns the literal typed SDK reply followed by its complete root observations and actual reached state. -/
theorem accept_h_current_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (before : StateH n source P KemSK) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run before) =
      (fun actual => ((actual.1, actual.2.1), actual.2.2)) <$>
        currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) ([], before) := by
  simp only [acceptH, runObservedH, acceptObservedH, StateT.run, simulateQ_map, currentRun]

/-- Actual H Accept has a supported same-pin token and exact capability append, retaining both its root observations and full reached state. -/
theorem control_accept_h_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : StateH n control Unit Unit) (empty : before.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready observed after, ((.ok (some before.1.1.server.sessions.length), observed), after) ∈ support
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
            cfg.challenge exposed cfg.reserveRegistration index packet).run before)) ∧
      after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      after.1.1.server.pin = before.1.1.server.pin ∧ after.1.1.server.control = before.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_typed_supported initial prepared exposed index world stop
    packet identity keys identityRead tupleRead ([], before) empty
  refine ⟨ready, after.1, after.2, ?_, fields⟩
  rw [accept_h_current_run, support_map]
  exact ⟨(.ok (some before.1.1.server.sessions.length), after), member, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observedTick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observedTick

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_tick_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_tick_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_typed_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_typed_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_current_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_current_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_h_supported
