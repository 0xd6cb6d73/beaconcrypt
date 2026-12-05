-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildRaw
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildInvariant
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRawSource
/-! The actual public Build retains every private invariant through typed and raw reply maps and the original view-layer observation transport. -/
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



/-- The actual observed typed Build preserves all private fields on every supported result. -/
theorem build_typed_inv (exposed : Bool) (token : Nat) (application : Option (Slice U8))
    (before : StateH n source P KemSK)
    (result : (RustM (Option (U64 × Pqxdh.Bytes)) × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support
      ((runObservedH (typedH cfg index exposed (.inr (.build token application)))).run before)) :
    InvW cfg.setup.hmac result.2 := by
  simp only [typedH, runObservedH_lift, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact build_inv cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
    token application before actual prior first

/-- Actual raw Build preserves the private invariant, including the input-conversion failure branch. -/
theorem low_build_inv (parsed token : Nat) (payload : Option (Slice U8)) (before : StateH n source P KemSK)
    (result : (Option PqxdhServerRegistrationPublication.Response × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before)) :
    InvW cfg.setup.hmac result.2 := by
  rw [low_build_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact build_typed_inv cfg index _ token _ before actual prior first

/-- Actual cell interpretation keeps each supported raw Build poststate and its invariant. -/
theorem low_build_inv_simulated (service : QueryImpl CellSpec ProbComp) (parsed token : Nat)
    (payload : Option (Slice U8)) (before : StateH n source P KemSK)
    (result : (Option PqxdhServerRegistrationPublication.Response × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ service
      ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before))) :
    InvW cfg.setup.hmac result.2 :=
  low_build_inv cfg index parsed token payload before result prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset service _ supported)

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (tau lower)

/-- The original view-layer observation transport changes no reached Build state. -/
theorem tau_build_inv (root : PqxdhSecretInputKdf.RootOutput) (f : Handle → ratchet.RatchetChain)
    (parsed token : Nat) (payload : Option (Slice U8)) (before : StateH n source P KemSK)
    (result : (Option PqxdhServerRegistrationPublication.Response × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target)
        (tau f (.low parsed (.inl (.inr (.build token payload)))))).run before))) :
    InvW cfg.setup.hmac result.2 := by
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact low_build_inv_simulated cfg index (cells cfg root) parsed token payload before actual prior first

/-- Full public Build satisfies the original view-layer source equation with complete reply, observations and reached state. -/
theorem build_word (root : PqxdhSecretInputKdf.RootOutput) (parsed token : Nat) (payload : Option (Slice U8))
    (before : StateH n source P KemSK) (prior : InvW cfg.setup.hmac before) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target)
        (tau (interp cfg root) (.low parsed (.inl (.inr (.build token payload)))))).run before) =
      (wordB cfg index target root (.low parsed (.inl (.inr (.build token payload))))).run
        (projW cfg.setup.source root before) := by
  have compared := low_build_source cfg index root parsed token payload before prior
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map,
    Functor.map_map, wordB, lower, Prod.map_def, id_eq] at compared ⊢
  convert compared using 1
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_typed_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_typed_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_inv_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_inv_simulated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.tau_build_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.tau_build_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_word
