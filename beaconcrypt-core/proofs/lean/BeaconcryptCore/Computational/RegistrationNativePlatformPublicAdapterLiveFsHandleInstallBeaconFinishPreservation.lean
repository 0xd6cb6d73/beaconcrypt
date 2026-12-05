-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFinishRaw
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRawSource
/-! The actual public Finish retains every private invariant through typed and raw reply maps and the original view-layer observation transport. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput)



/-- The actual observed typed Finish preserves all private fields on every supported result. -/
theorem finish_typed_inv (exposed : Bool) (publicIndex : Nat) (packet : Option registration.ResponsePacket)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support
      ((runObservedH (typedH cfg index exposed (.inr (.finish publicIndex packet)))).run before)) :
    InvW cfg.setup.hmac result.2 := by
  simp only [runObservedH, StateT.run, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact finish_observed_inv cfg index exposed
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    publicIndex packet ([], before) actual prior first

/-- Actual raw Finish preserves the private invariant, including the input-conversion failure branch. -/
theorem low_finish_inv (parsed publicIndex : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.finish publicIndex raw)))).run before)) :
    InvW cfg.setup.hmac result.2 := by
  rw [low_finish_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact finish_typed_inv cfg index _ publicIndex _ before actual prior first

/-- Actual cell interpretation keeps each supported raw Finish poststate and its invariant. -/
theorem low_finish_inv_simulated (service : QueryImpl CellSpec ProbComp) (parsed publicIndex : Nat)
    (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ service
      ((lowH cfg index parsed (.inl (.inr (.finish publicIndex raw)))).run before))) :
    InvW cfg.setup.hmac result.2 :=
  low_finish_inv cfg index parsed publicIndex raw before result prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset service _ supported)

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (tau lower)

/-- The original view-layer observation transport changes no reached Finish state. -/
theorem tau_finish_inv (root : PqxdhSecretInputKdf.RootOutput) (f : Handle → ratchet.RatchetChain)
    (parsed publicIndex : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target)
        (tau f (.low parsed (.inl (.inr (.finish publicIndex raw)))))).run before))) :
    InvW cfg.setup.hmac result.2 := by
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact low_finish_inv_simulated cfg index (cells cfg root) parsed publicIndex raw before actual prior first

/-- Full public Finish satisfies the original view-layer source equation with complete reply, observations and reached state. -/
theorem finish_word (root : PqxdhSecretInputKdf.RootOutput) (parsed publicIndex : Nat) (raw : Slice U8)
    (before : StateH n source P KemSK) (prior : InvW cfg.setup.hmac before) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target)
        (tau (interp cfg root) (.low parsed (.inl (.inr (.finish publicIndex raw)))))).run before) =
      (wordB cfg index target root (.low parsed (.inl (.inr (.finish publicIndex raw))))).run
        (projW cfg.setup.source root before) := by
  have compared := low_finish_source cfg index root parsed publicIndex raw before prior
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map,
    Functor.map_map, wordB, lower, Prod.map_def, id_eq] at compared ⊢
  convert compared using 1
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_typed_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_typed_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_inv_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_inv_simulated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.tau_finish_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.tau_finish_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_word
