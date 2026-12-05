-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedFactor
/-! Filtering only actual Stage notes from an arbitrarily richer source log commutes with the complete native Finish factor. The reply, complete environment, original oracle tree and all abort branches are retained. This does not infer root equality from ciphertext or returned-token equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection
open RegistrationNativeBeaconFrontend (Owner Trusted)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open RegistrationNativePlatformPublicAdapterFinishLoggedFactor (M)
variable {n : Nat} {I KemSK Auxiliary A B Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : Stage → Log) (select : Log → Option Stage) (faithful : ∀ stage, select (note stage) = some stage)

def project (before : EnvState Auxiliary × List Log) : EnvState Auxiliary × List Stage :=
  (before.1, before.2.filterMap select)

private theorem lift_project (work : RegistrationNativeBeaconPhaseCommutation.Lower n KemSK Auxiliary A)
    (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$> (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.lift work : M n KemSK Auxiliary Log A).run before =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.lift work : M n KemSK Auxiliary Stage A).run (project select before) := by
  simp only [RegistrationNativePlatformPublicAdapterFinishLoggedFactor.lift, project, StateT.run, Functor.map_map, Prod.map_def, id_eq]

private theorem pure_project (value : A) (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$> (pure value : M n KemSK Auxiliary Log A).run before =
      (pure value : M n KemSK Auxiliary Stage A).run (project select before) := by
  simp only [StateT.run_pure, map_pure]
  rfl

private theorem bind_project (work : M n KemSK Auxiliary Log A) (original : M n KemSK Auxiliary Stage A)
    (next : A → M n KemSK Auxiliary Log B) (later : A → M n KemSK Auxiliary Stage B)
    (first : ∀ before, Prod.map id (project select) <$> work.run before = original.run (project select before))
    (rest : ∀ value before, Prod.map id (project select) <$> (next value).run before = (later value).run (project select before))
    (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$> (work >>= next).run before = (original >>= later).run (project select before) := by
  rw [StateT.run_bind, map_bind, StateT.run_bind, ← first before, bind_map_left]
  apply bind_congr
  rintro ⟨value, after⟩
  exact rest value after

private theorem map_project (observe : A → B) (work : M n KemSK Auxiliary Log A) (original : M n KemSK Auxiliary Stage A)
    (same : ∀ before, Prod.map id (project select) <$> work.run before = original.run (project select before))
    (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$> (observe <$> work).run before = (observe <$> original).run (project select before) := by
  have law := congrArg (fun operation => (Prod.map observe id) <$> operation) (same before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using law

include faithful

/-- Filtering the reached record descriptor retains its literal initializer, actual record result and complete updated environment. -/
theorem first (initial : registration.BeaconInitialKdf) (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$>
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.firstRecord (n := n) setup wire note initial).run before =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.firstRecord (n := n) setup wire id initial).run (project select before) := by
  simp only [RegistrationNativePlatformPublicAdapterFinishLoggedFactor.firstRecord, project, StateT.run,
    bind_pure_comp, Functor.map_map, Prod.map_def, id_eq, List.filterMap_append, List.filterMap_cons,
    faithful, List.filterMap_nil]

/-- Initializer failure, divergence and non-Beacon agreement outcomes preserve exactly the same filtered tape. -/
theorem agreement (result : RustM agreement.AgreementEffect) (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$>
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAgreement (n := n) setup wire note result).run before =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAgreement (n := n) setup wire id result).run (project select before) := by
  cases result with
  | fail error | div => exact pure_project select _ before
  | ok effect => cases effect with
    | BeaconComplete agreed =>
      unfold RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAgreement
      cases started : registration.begin_beacon_completion agreed with
      | ok initial =>
        simp only [started]
        exact map_project select RegistrationNativeFinishFactor.collapse _ _ (first setup wire note select faithful initial) before
      | fail error | div =>
        simp only [started]
        exact pure_project select _ before
    | _ => exact pure_project select _ before

/-- The actual complete agreement computation followed by first-record work commutes with source-log filtering. -/
theorem accepted (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$>
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.accepted (n := n) setup wire note owner scalar authenticated).run before =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.accepted (n := n) setup wire id owner scalar authenticated).run (project select before) :=
  bind_project select _ _ _ _ (lift_project select _) (agreement setup wire note select faithful) before

/-- Authentication refusal and failure retain every original observable outcome before filtering only private notes. -/
theorem authentication (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$>
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAuthentication (n := n) setup wire note owner scalar reply).run before =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.afterAuthentication (n := n) setup wire id owner scalar reply).run (project select before) := by
  cases reply with
  | fail error | div => exact pure_project select _ before
  | ok result => cases result with
    | Err control => cases control <;> exact pure_project select _ before
    | Ok authenticated => exact map_project select _ _ _ (accepted setup wire note select faithful owner scalar authenticated) before

/-- The complete actual Finish factor has the identical free trusted tree and full environment when a richer original log is projected to its reached Stage entries. -/
theorem body (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (before : EnvState Auxiliary × List Log) :
    Prod.map id (project select) <$>
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body (n := n) setup wire note pending packet owner scalar).run before =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body (n := n) setup wire id pending packet owner scalar).run (project select before) :=
  bind_project select _ _ _ _ (lift_project select _) (authentication setup wire note select faithful owner scalar) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.body
