-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorldSeal
/-! The actual deployment frame logger and the exact ordinary seal injection retain the same full attempted-writer journal. This structural law connects the selected seal journal to original World logging before any optional ciphertext or formatter result is observed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog
open RegistrationNativePlatformOrdinaryWorldSeal (inject)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate (frameLog)
variable {A : Type}

/-- Every actual seal, shared hash and frame-write leaf has the identical source journal under the literal native injection. -/
theorem query (request : RawCtxSourceSeal.SealSpec.Domain) :
    (PqxdhDeploymentNative.frameLog ∘ₛ inject) request =
      (inject.mapStateTBase frameLog) request := by
  funext past
  change (simulateQ PqxdhDeploymentNative.frameLog (inject request)).run past =
    simulateQ inject ((frameLog request).run past)
  rcases request with sealing | (bytes | frame)
  all_goals
    simp only [inject, simulateQ_spec_query, PqxdhDeploymentNative.frameLog, frameLog,
      StateT.run_lift, bind_pure_comp, simulateQ_map]
  all_goals simp only [StateT.run, simulateQ_map, simulateQ_spec_query, inject]
  all_goals rfl

/-- Arbitrary adaptive seal programs preserve every original attempted frame through the actual deployment logger and injection. -/
theorem program (work : OracleComp RawCtxSourceSeal.SealSpec A) (past : List PqxdhDeploymentNative.Frame) :
    (simulateQ PqxdhDeploymentNative.frameLog (simulateQ inject work)).run past =
      simulateQ inject ((simulateQ frameLog work).run past) := by
  rw [← QueryImpl.simulateQ_compose, QueryImpl.simulateQ_mapStateTBase_run]
  have same : PqxdhDeploymentNative.frameLog ∘ₛ inject = inject.mapStateTBase frameLog := by
    funext request
    exact query request
  rw [same]

/-- The original source logged wrapper starts from its literal empty frame history and retains formatter refusals unchanged. -/
theorem logged (work : OracleComp RawCtxSourceSeal.SealSpec A) :
    PqxdhDeploymentNative.logged (simulateQ inject work) =
      simulateQ inject ((simulateQ frameLog work).run []) := program work []

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.logged
