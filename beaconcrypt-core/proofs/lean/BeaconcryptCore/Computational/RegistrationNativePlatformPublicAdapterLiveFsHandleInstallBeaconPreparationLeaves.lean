-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Finish preparation derives the original safe authentication certificate after its local phase move. Every rejected result runs the original physical abort while retaining both local states and the complete projected observed state. -/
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
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)



/-- Local phase movement and the complete original response-authentication AST satisfy the existing safe-prefix certificate. -/
theorem prepare_prefix_safe (publicIndex : Nat) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    RegistrationNativeBeaconPrefixSafe.Work
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
        (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
        cfg.setup publicIndex pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
  apply RegistrationNativeBeaconPrefixSafe.bind_safe
  · intro owners environment
    exact allQueriesSatisfy_pure _ _
  · intro unused
    exact RegistrationNativeBeaconPrefixSafe.simulate_safe _
      (RegistrationNativeBeaconPrefixSafe.authentication_safe cfg.setup) _

/-- The actual phase move and mandatory authentication retain their exact original source result and every local field. -/
theorem prepare_prefix_source (publicIndex : Nat) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((frontendObservedH
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare cfg.setup publicIndex pending aborted packet)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet cfg.setup publicIndex pending aborted packet)).run
          owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare cfg.setup publicIndex pending aborted packet)
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet cfg.setup publicIndex pending aborted packet)).run
            owners).run environment)).run (projectObserved cfg.setup.source root before) :=
  frontend_source_of_safe cfg index root exposed _ _ (prepare_prefix_safe cfg publicIndex pending aborted packet)
    owners environment before

/-- Every actual rejection advances the saved physical owner and retains the original reply and all reached state. -/
theorem beacon_rejected_source {Value : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconRejectedH owner reply).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)).run owners).run environment)).run
            (projectObserved cfg.setup.source root before) := by
  apply frontend_source cfg index root exposed _ _ ?_ owners environment before
  intro current localEnv
  change ((liftM ((PqxdhRecordLiftInterface.EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted))) >>=
    fun _ => pure ((reply, current), localEnv)) : OracleComp (PqxdhRecordLiftInterface.EnvEffects n)
      ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH)).AllQueriesSatisfy FinishWorldAllowed
  rw [allQueriesSatisfy_query_bind_iff]
  exact ⟨trivial, fun _ => trivial⟩

/-- Preparation's local phase move and authentication retain all persistent root-reference fields. -/
theorem prepare_prefix_frame (publicIndex : Nat) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((frontendObservedH
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare cfg.setup publicIndex pending aborted packet)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet cfg.setup publicIndex pending aborted packet)).run
          owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := frontend_frame _ _ owners environment before result supported

omit primitives in
/-- Actual physical abort changes no persistent root reference, live token, root cache or immutable receipt. -/
theorem beacon_rejected_frame {Value : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((beaconRejectedH owner reply).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := frontend_frame _ _ owners environment before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_prefix_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_prefix_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_prefix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_prefix_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_rejected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_rejected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_prefix_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_prefix_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_rejected_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_rejected_frame
