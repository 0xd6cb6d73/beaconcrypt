-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The actual root collector and complete source tape count the same callback openings. Their joined execution maintains this clock equality and actual token authentication coverage through every malformed, refused and successful source callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



local notation "State" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (scan empty)

noncomputable def Clock (current : State) : Prop := current.2.2.position = (scan current.1.2 empty).position

/-- Every actual joint callback increments both the root collector and the literal source tape by the same single opening, including failed and malformed callbacks. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Clock configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct selected).run before)) :
    Clock configuration created credential after := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct selected before after reply supported
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback
    configuration created credential selected before.1 after.1 reply empty paired.1
  have sourcePosition : (scan after.1.2 empty).position = (scan before.1.2 empty).position + 1 := by
    rw [source]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close
    repeat' first | rfl | split
  have collected : (reply, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation selected).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) := by
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] using paired.2
  have rootPosition := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_clock setup checks rootImplementation selected
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)
    (reply, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) collected).1
  unfold Clock at prior ⊢
  exact rootPosition.trans ((congrArg (fun position => position + 1) prior).trans sourcePosition.symm)

noncomputable def Invariant (current : State) : Prop := Clock configuration created credential current ∧
  RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.Invariant configuration created credential empty current.1

/-- The same callback preserves both source-clock agreement and complete actual token authentication provenance. -/
theorem query_invariant (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct selected).run before)) :
    Invariant configuration created credential after :=
  ⟨query configuration created credential correct selected before after reply prior.1 supported,
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.query configuration created credential
      selected before.1 after.1 reply empty prior.2
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
          configuration created credential correct selected before after reply supported).1⟩

/-- Arbitrary adaptive original low work retains its full actual authentication table and the exact same root/source callback clock. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before after : State) (reply : A)
    (prior : Invariant configuration created credential before)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct) work).run before)) :
    Invariant configuration created credential after :=
  PqxdhRecordLiftFlat.support_keep_oracle
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct)
    (Invariant configuration created credential)
    (fun selected current held actual called => query_invariant configuration created credential correct selected current actual.2 actual.1 held called)
    work before prior (reply, after) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.query_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.program
