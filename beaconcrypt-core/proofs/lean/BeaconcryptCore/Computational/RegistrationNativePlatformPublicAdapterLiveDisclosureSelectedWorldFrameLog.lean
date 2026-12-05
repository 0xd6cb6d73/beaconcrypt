-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
/-! Actual native frame logging commutes with the saved key-free ordinary primitive compiler. Every frame handed to the original writer is recorded, including formatter refusal, and the full dynamic platform coordinate and shared component computation remain unchanged. No frame is reconstructed from a successful ciphertext reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog
variable {P E A : Type}
abbrev Frames := List PqxdhDeploymentNative.Frame
abbrev M (P A : Type) := StateT Frames (StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)) A
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

noncomputable def handler : QueryImpl RawCtxMixedOwner.NativeSpec (M P)
  | .inr (.inr (.inr (.inr frame))) => do
      modify fun frames => frames ++ [frame]
      StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve (.inr (.inr (.inr (.inr frame)))))
  | query => StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve query)

/-- Each exact native leaf retains its compiler call and original writer-frame note, before observing the writer's optional result. -/
theorem query (request : RawCtxMixedOwner.NativeSpec.Domain) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve).mapStateTBase
      PqxdhDeploymentNative.frameLog) request = handler source reserve request := by
  funext frames
  change simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve)
    ((PqxdhDeploymentNative.frameLog request).run frames) = (handler source reserve request).run frames
  rcases request with query | (sealing | (opening | (bytes | frame)))
  all_goals
    simp only [PqxdhDeploymentNative.frameLog, handler,
      StateT.run_lift, StateT.run_bind, StateT.run_modify, pure_bind,
      bind_pure_comp, simulateQ_map, simulateQ_spec_query]
  all_goals simp only [StateT.run, simulateQ_map, simulateQ_spec_query]

/-- Adaptive native programs retain the same complete free component computation, platform state and all attempted writer frames. -/
theorem program (work : OracleComp RawCtxMixedOwner.NativeSpec A) (frames : Frames) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve)
      ((simulateQ PqxdhDeploymentNative.frameLog work).run frames) =
      (simulateQ (handler source reserve) work).run frames := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  have same : (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve).mapStateTBase
      PqxdhDeploymentNative.frameLog = handler source reserve := by
    funext request
    exact query source reserve request
  rw [same]

/-- The actual deployment logging wrapper starts with its literal empty history and records writer attempts even when formatting refuses. -/
theorem logged (work : OracleComp RawCtxMixedOwner.NativeSpec A) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve)
      (PqxdhDeploymentNative.logged work) =
      (simulateQ (handler source reserve) work).run [] := program source reserve work []

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldFrameLog.logged
