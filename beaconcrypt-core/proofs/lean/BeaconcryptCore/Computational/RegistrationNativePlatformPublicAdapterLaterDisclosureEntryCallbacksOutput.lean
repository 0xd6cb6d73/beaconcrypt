-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial
import BeaconcryptCore.Computational.RegistrationBoundSource
import BeaconcryptCore.Computational.RegistrationBeaconBoundSource
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual Server and Beacon first-record consumers accept the complete108 schedule instead of private root bytes. Their operational source equations preserve the current completed bindings, all primitive refusals and the entire shared state. This is the local output cut; persistent entry storage and whole callback factoring are separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
variable {Auxiliary : Type}

/-- The original Server seal, commitment hash and write continuation at an entry value. -/
noncomputable def server (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : Output) :
    StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp
      (RustM RegistrationServerRecordExecutor.Result) :=
  simulateQ (RegistrationRecordPrimitives.implementation source writer)
    (RegistrationBoundKeySchedule.factored initial output)

/-- Native Server restoration derives its pending role internally; every source result and shared poststate factors through the complete entry. -/
theorem server_source (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (state : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (simulateQ (RegistrationRecordPrimitives.implementation source writer)
      (RegistrationServerRecordExecutor.fromInitial
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial))).run state =
      (server source writer initial
        (fromRoot source (RegistrationBoundSource.rootValue (roots reference)))).run state := by
  apply RegistrationBoundSource.initial_factored
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native,
    RegistrationBoundSource.root_value_array]

/-- The original Beacon opening and completion continuation at an entry value. -/
noncomputable def beacon (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : Output) :
    StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp
      (RustM RegistrationBeaconRecordExecutor.Result) :=
  RegistrationBeaconBoundSource.fromOutput source writer descriptor output

/-- Completed binding, malformed ciphertext, refused opening and the entire shared state survive the Beacon output cut. -/
theorem beacon_source (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (erased : Array U8 227#usize) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (root : PqxdhSecretInputKdf.RootOutput) (state : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (RegistrationBeaconRecordExecutor.execute source writer
      (RegistrationBeaconBoundSource.atRoot descriptor root)).run state =
      (beacon source writer descriptor (fromRoot source root)).run state := by
  exact congrArg (fun work => work.run state)
    (RegistrationBeaconBoundSource.source_factor source writer erased descriptor root)

private def adProgram (pending : RegistrationBoundKeySchedule.PublicAd) (output : Output) :
    OracleComp RegistrationRecordPrimitives.Spec (RustM RegistrationServerRecordExecutor.Result) :=
  RegistrationServerRecordExecutor.continueWith
    (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request fun request => do
    let reply ← RegistrationRecordPrimitives.Spec.query (.adHash request)
    RegistrationServerRecordExecutor.continueResult
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending reply)
      (fun initial => RegistrationBoundKeySchedule.factored initial output)

private theorem continue_public (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (output : Output)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState)) :
    RegistrationServerRecordExecutor.continueResult
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference) action)
      (fun initial => RegistrationBoundKeySchedule.factored (RegistrationBoundKeySchedule.publicInitial initial) output) =
    RegistrationServerRecordExecutor.continueResult action
      (fun initial => RegistrationBoundKeySchedule.factored initial output) := by
  cases action
  all_goals try rfl
  case ok result => cases result <;> rfl

/-- The actual transcript hash precedes its owned optional resume and the entry-valued Server continuation. -/
noncomputable def serverAd (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (pending : RegistrationBoundKeySchedule.PublicAd) (output : Output) :
    StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp
      (RustM RegistrationServerRecordExecutor.Result) :=
  simulateQ (RegistrationRecordPrimitives.implementation source writer) (adProgram pending output)

/-- Actual AD hashing, optional failure and every later Server source effect factor through the same complete entry without a caller hash law. -/
theorem server_ad_source (source : FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (pending : RegistrationBoundKeySchedule.PublicAd)
    (state : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (simulateQ (RegistrationRecordPrimitives.implementation source writer)
      (RegistrationServerRecordExecutor.fromAd
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd roots reference pending))).run state =
      (serverAd source writer pending
        (fromRoot source (RegistrationBoundSource.rootValue (roots reference)))).run state := by
  rw [RegistrationBoundSource.ad_factored]
  apply congrArg (fun work => (simulateQ (RegistrationRecordPrimitives.implementation source writer) work).run state)
  unfold RegistrationBoundSource.fromAd adProgram
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_request_source,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_resume_source]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd,
    RegistrationBoundKeySchedule.restoreAd, RegistrationBoundSource.root_value_array]
  simp only [continue_public]

#guard_full_output_values server includes [RegistrationBoundKeySchedule.factored,
  RegistrationRecordPrimitives.implementation]
#guard_full_output_values beacon includes [RegistrationBeaconBoundSource.fromOutput]
#guard_full_output_values serverAd includes [RegistrationRecordPrimitives.implementation,
  RegistrationRecordPrimitives.Request.adHash, registration.ServerAdHash.request,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume]
#guard_full_output_values server_source includes [RegistrationBoundSource.initial_factored]
#guard_full_output_values beacon_source includes [RegistrationBeaconBoundSource.source_factor,
  RegistrationBeaconBoundSource.owner_factor, RegistrationBeaconBoundSource.receive_source]
#guard_full_output_values server_ad_source includes [RegistrationBoundSource.ad_factored,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_resume_source,
  RegistrationBoundSource.initial_factored]
#guard_full_output_values server excludes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.record]
#guard_full_output_values beacon excludes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.record]
#guard_full_output_values serverAd excludes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.record]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.serverAd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.serverAd

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.server_ad_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput.server_ad_source
