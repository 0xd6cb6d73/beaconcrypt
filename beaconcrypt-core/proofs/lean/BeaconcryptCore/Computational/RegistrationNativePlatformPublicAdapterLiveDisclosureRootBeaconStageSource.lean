-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceEvents
/-! Filtering the actual full source event tape preserves the identical reached Beacon first-record Stage together with its full native/platform sample. Open/close source receipts remain on the original tape and are not supplied to the extra Stage observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {I KemSK R P Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform] [ed : AdapterInitEdPrimitive.Operations]
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P

def select : RegistrationNativePlatformPublicAdapterSourceEvents.Event n KemSK R P → Option Stage
  | .stage stage => some stage
  | _ => none

def stages (log : Log) : List Stage := log.filterMap select

/-- The actual current observed body has exactly the same Stage tree when only its source open/close receipts are filtered from its full private log. -/
theorem factor (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (environment : EnvState Auxiliary) (past : Log) :
    (fun result => (result.1, (result.2.1, stages result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body (n := n) setup wire
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage pending packet owner oneTime).run (environment, past) =
      (RegistrationNativePlatformPublicAdapterFinishLoggedFactor.body (n := n) setup wire id pending packet owner oneTime).run (environment, stages past) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTapeProjection.body setup wire
    RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage select (fun _ => rfl) pending packet owner oneTime (environment, past)

/-- Filtering actual SourceEvents leaves the identical native body packet, full persistent P and exact private Stage sample jointly. -/
theorem sample (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (pending : registration.BeaconPending)
    (packet : Option registration.ResponsePacket) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (before : RegistrationNativeExperiment.State n KemSK source) (previous : P) (past : Log) :
    (fun result => (result.1, stages result.2)) <$>
      RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage
        coins checks representation created pending packet owner oneTime before previous past =
      RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire id
        coins checks representation created pending packet owner oneTime before previous (stages past) := by
  have raw := factor setup wire pending (RegistrationNativePlatformExtractedSdkFinish.decodedPacket packet) owner oneTime
    (RegistrationWorldAgreementCompiler.erase before.server.world) past
  have interpreted := congrArg (fun work => (simulateQ coins ((simulateQ
    (RegistrationNativeExperiment.trusted setup checks representation created source) work).run before)).run previous) raw
  simp only [simulateQ_map, StateT.run_map] at interpreted
  have projected := congrArg (Functor.map (fun result => ((((result.1.1.1, result.1.1.2.1), result.1.2), result.2), result.1.1.2.2))) interpreted
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample
  simp only [Functor.map_map] at projected ⊢
  exact projected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource.sample
