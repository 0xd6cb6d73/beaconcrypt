-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration
/-! Sending-counter ceilings through every callback of the maintained logged dispatcher. The ceiling cost of a lower callback is one for a Server or Beacon send attempt (including the private oversized-refusal attempts) and zero for every other callback. Non-installing callbacks are handled on the native marginal of their actual sampled callback packet (`LiveFsCeilingNative.raw_step`); Build and Finish are handled on their actual source operation (`LiveFsCeilingSource.build`/`finish`) and transported through both current Carrier endpoints. Since Build installs at counter one, the ceiling must be at least one. These are operational source facts derived from the same supported callback, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld (WorldCeiling)
open RegistrationNativePlatformPublicAdapterLiveFsCeilingSource (SourceCeiling)
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "SourceState" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential

/-- The ceiling cost of one lower callback: one for a Server or Beacon send attempt, zero otherwise. -/
def lowCost (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Nat :=
  RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.rawCost (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)

/-- The native World of the maintained logged dispatcher state has sending counters at most `ceiling`. -/
def Invariant (ceiling : Nat) (before : Base) : Prop :=
  WorldCeiling ceiling before.1.1.1.1.server.world.world.1

omit [PublicWrapperPlatform.CryptoOperations] in
private theorem low_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.Quiet query)
    (before after : RegistrationNativeExperiment.State n KemSK source × P)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (ceiling : Nat)
    (invariant : WorldCeiling ceiling before.1.server.world.world.1)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before)) :
    WorldCeiling (ceiling + lowCost query) after.1.server.world.world.1 := by
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel at supported
  rw [QueryImpl.apply_compose] at supported
  cases query with
  | inl query => cases query with
    | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.raw_step setup configuration created credential
        (.inl coin) trivial ceiling before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
    | inr command =>
      have allowed : RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.RawQuiet
          (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) := by
        cases command <;> first | exact quiet.elim | trivial
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.raw_step setup configuration created credential
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) allowed ceiling before.1 before.2
        ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
  | inr refused => cases refused with
    | serverSend identifier bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.raw_step setup configuration created credential
        (.inr (.serverSend identifier bytes)) trivial ceiling before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)
    | beaconSend owner bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.raw_step setup configuration created credential
        (.inr (.beaconSend owner bytes)) trivial ceiling before.1 before.2 ((reply, after.1), after.2) invariant
        ((RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mp supported)

private theorem native_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuietStep.Quiet query)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (ceiling : Nat)
    (invariant : Invariant configuration created credential ceiling before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    Invariant configuration created credential (ceiling + lowCost query) after := by
  have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simp only [simulateQ_spec_query] at erased
  have sdk : (reply, after.1) ∈ support
      ((RegistrationNativePlatformExtractedSdkPublic.handler Private model calls query).run before.1) := by
    rw [← erased, support_map]
    exact ⟨(reply, after), supported, rfl⟩
  have audit : (reply, after.1.1) ∈ support ((model query).run before.1.1) := by
    have law := RegistrationNativePlatformExtractedSdkPublic.query Private model calls query before.1
    simp only [RegistrationNativePlatformExtractedSdkPublic.project] at law
    rw [← law, support_map]
    exact ⟨(reply, after.1), sdk, rfl⟩
  have core : (reply, after.1.1.1) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before.1.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterAuditLowModel.native_query configuration created credential query before.1.1, support_map]
    exact ⟨(reply, after.1.1), audit, rfl⟩
  exact low_step configuration created credential query quiet before.1.1.1 after.1.1.1 reply ceiling invariant core

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem callback (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (operation : SourceState → ProbComp (RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)))
    (before : SourceState) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (objects : Objects) (backend : Backend n KemSK × (P × Log)) (ceiling : Nat)
    (keeps : ∀ first answer actualObjects next,
      (.ok (answer, actualObjects), next) ∈ support (operation first) →
      SourceCeiling configuration.views ceiling (RegistrationNativePlatformPublicAdapterSourceRuntime.objects first) →
      SourceCeiling configuration.views ceiling actualObjects)
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterSourceEvents.callback query operation before))
    (prior : SourceCeiling configuration.views ceiling (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    SourceCeiling configuration.views ceiling objects := by
  simp only [RegistrationNativePlatformPublicAdapterSourceEvents.callback, bind_pure_comp, support_map] at supported
  obtain ⟨⟨word, currentBackend⟩, called, same⟩ := supported
  have wordEq : word = .ok (reply, objects) := congrArg Prod.fst same
  rw [wordEq] at called
  exact keeps _ reply objects currentBackend called prior

private theorem source_build (before : SourceState) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × Log)) (ceiling : Nat) (birth : 1 ≤ ceiling)
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.build handle payload)))) before))
    (prior : SourceCeiling configuration.views ceiling (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    SourceCeiling configuration.views ceiling objects := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply callback configuration (.inl (.inr (.build handle payload))) _ before reply objects backend ceiling _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome,
    ← RegistrationNativePlatformPublicAdapterBuildLoggedActualSource.operation_source configuration first handle payload] at called
  exact RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.build
    configuration first handle payload answer actualObjects next called ceiling birth held

private theorem source_finish (before : SourceState) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects) (backend : Backend n KemSK × (P × Log)) (ceiling : Nat)
    (supported : (.ok (reply, objects), backend) ∈ support
      (run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created
        (.inl (.inr (.finish index input)))) before))
    (prior : SourceCeiling configuration.views ceiling (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    SourceCeiling configuration.views ceiling objects := by
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_callback] at supported
  apply callback configuration (.inl (.inr (.finish index input))) _ before reply objects backend ceiling _ supported prior
  intro first answer actualObjects next called held
  rw [RegistrationNativePlatformPublicAdapterLoggedDispatcher.stages,
    RegistrationNativePlatformPublicAdapterSourceLogLift.run_outcome] at called
  exact RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.finish
    configuration created first index input answer actualObjects next called ceiling held

private theorem build (before after : Base) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (ceiling : Nat) (birth : 1 ≤ ceiling)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.build handle payload)))).run before))
    (prior : Invariant configuration created credential ceiling before) :
    Invariant configuration created credential ceiling after := by
  have old := RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_source credential
    configuration.view configuration.views created before.1.1.1 before.1.2.base ceiling prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.build handle payload))) before after reply supported
  have actual := source_build configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    handle payload reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend
    ceiling birth called old
  exact RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_world credential
    configuration.view configuration.views created after.1.1.1 after.1.2.base ceiling actual

private theorem finish (before after : Base) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (ceiling : Nat)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential
        (.inl (.inr (.finish index input)))).run before))
    (prior : Invariant configuration created credential ceiling before) :
    Invariant configuration created credential ceiling after := by
  have old := RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_source credential
    configuration.view configuration.views created before.1.1.1 before.1.2.base ceiling prior
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source configuration created credential
    (.inl (.inr (.finish index input))) before after reply supported
  have actual := source_finish configuration created
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before)
    index input reply (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after))
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential after).backend
    ceiling called old
  exact RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_world credential
    configuration.view configuration.views created after.1.1.1 after.1.2.base ceiling actual

/-- Every supported maintained logged callback raises the native World ceiling by at most its cost, provided the ceiling is at least the Build birth counter one. -/
theorem query (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (ceiling : Nat) (birth : 1 ≤ ceiling)
    (prior : Invariant configuration created credential ceiling before)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before)) :
    Invariant configuration created credential (ceiling + lowCost selected) after := by
  cases selected with
  | inr refused =>
    exact native_step configuration created credential (.inr refused) trivial before after reply ceiling prior supported
  | inl selected => cases selected with
    | inl coin =>
      exact native_step configuration created credential (.inl (.inl coin)) trivial before after reply ceiling prior supported
    | inr command => cases command with
      | build handle payload =>
        exact build configuration created credential before after handle payload reply ceiling birth supported prior
      | finish owner bytes =>
        exact finish configuration created credential before after owner bytes reply ceiling supported prior
      | create edPin mlPin keyId =>
        exact native_step configuration created credential (.inl (.inr (.create edPin mlPin keyId))) trivial before after reply ceiling prior supported
      | bundle owner =>
        exact native_step configuration created credential (.inl (.inr (.bundle owner))) trivial before after reply ceiling prior supported
      | accept packet =>
        exact native_step configuration created credential (.inl (.inr (.accept packet))) trivial before after reply ceiling prior supported
      | hmac key message =>
        exact native_step configuration created credential (.inl (.inr (.hmac key message))) trivial before after reply ceiling prior supported
      | hash bytes =>
        exact native_step configuration created credential (.inl (.inr (.hash bytes))) trivial before after reply ceiling prior supported
      | serverSend key bytes =>
        exact native_step configuration created credential (.inl (.inr (.serverSend key bytes))) trivial before after reply ceiling prior supported
      | serverRaw bytes =>
        exact native_step configuration created credential (.inl (.inr (.serverRaw bytes))) trivial before after reply ceiling prior supported
      | beaconSend owner bytes =>
        exact native_step configuration created credential (.inl (.inr (.beaconSend owner bytes))) trivial before after reply ceiling prior supported
      | beaconRaw owner bytes =>
        exact native_step configuration created credential (.inl (.inr (.beaconRaw owner bytes))) trivial before after reply ceiling prior supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.lowCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.lowCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.Invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.query
