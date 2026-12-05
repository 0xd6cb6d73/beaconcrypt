-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePrefixMask
/-! The original Build frontend shares its actual hash and reserve prefix before the masked service and deterministic publication. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}
variable {I : Type} {base : OracleSpec I}

variable {K C : Type} (keep : Pqxdh.Bytes → K)
variable (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
variable (decode sourceDecode : RawDecoder) (crypto : Pqxdh.Crypto)
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat) (fits : Fits keep direction position)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "Front" => RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
local notation "N" => StateT Bool (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))

include respects fits in
/-- The actual terminal service result retains its missing-component bit and deterministic original frontend commit. -/
theorem build_service_commit_payload_masked
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (left right : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : left.candidate = right.candidate) (binding : left.binding = right.binding)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left.application) (TranscriptAuthParts.absSlice right.application))
    (frontend : Front) (missing : Bool) (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let publish := fun actual =>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit
        (buildServiceOutcome missing actual.1).1 frontend, (buildServiceOutcome missing actual.1).2), actual.2)
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (publish <$> (erasedBuildService (source := source) kdf sourceDecode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference left).run beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (publish <$> (erasedBuildService (source := source) kdf sourceDecode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference right).run beforeWord)
      next counter seen before := by
  dsimp only
  rw [masked_service_seen_map, masked_service_seen_map]
  exact (build_service_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference
    left right candidate binding agree beforeWord next counter seen before).map _

/-- Execute the actual occupancy stage with the original callbacks and all three reached state layers. -/
noncomputable def buildOccupancyWork
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) (frontend : Front) (missing : Bool) (beforeWord : SlotViewType n source P KemSK) :=
  let implementation := erasedBuildFrontendQueries (n := n) (source := source) (KemSK := KemSK)
    kdf sourceDecode allocation credential reservePeer helper writer
  (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
    (fun request => StateT.lift (implementation (.inl request)))
    (StateT.lift (implementation (.inr (.inl ()))))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
      (fun control reference initial => implementation (.inr (.inr (.inr (control, reference, initial))))))
    control lookup occupied).run frontend).run missing).run beforeWord

include respects fits in
/-- Actual hash/reserve execution is shared; both continuations receive their application from that SAME result. -/
theorem build_occupancy_payload_masked
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (right : Slice U8) (occupied : Bool)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice lookup.application) (TranscriptAuthParts.absSlice right))
    (frontend : Front) (missing : Bool) (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (buildOccupancyWork sourceDecode kdf allocation credential reservePeer helper writer control lookup occupied frontend missing beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (buildOccupancyWork sourceDecode kdf allocation credential reservePeer helper writer control {lookup with application := right}
        occupied frontend missing beforeWord) next counter seen before := by
  have lengths := payload_agree_length keep direction position fits _ _ agree
  have resumeRight := build_lookup_resume_application_map lookup right occupied lengths
  have resumeSelf := build_lookup_resume_application_map lookup lookup.application occupied rfl
  unfold buildOccupancyWork RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  dsimp only
  rw [← resumeRight]
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error => exact EvalDistEq.refl _
  | div => exact EvalDistEq.refl _
  | ok result =>
    cases result with
    | Err previous => exact EvalDistEq.refl _
    | Ok pending =>
      rw [resumed] at resumeSelf
      have application : pending.application = lookup.application := by
        change RustM.ok (core.result.Result.Ok {pending with application := lookup.application}) = .ok (core.result.Result.Ok pending) at resumeSelf
        exact (congrArg (fun value : RegistrationBoundKeySchedule.PublicAd => value.application)
          (core.result.Result.Ok.inj (RustM.ok.inj resumeSelf))).symm
      simp only [RawCtxMaterialInterpretation.rust_map_ok, RegistrationPublicationKernelErasure.mapOk]
      let hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Front N) :=
        fun request => StateT.lift (erasedBuildFrontendQueries (source := source) kdf sourceDecode allocation
          credential reservePeer helper writer (.inl request))
      have leftMap := build_public_ad_derive_application_map hash pending pending.application
      have rightMap := build_public_ad_derive_application_map hash pending right
      rw [← leftMap, ← rightMap]
      simp only [StateT.run_bind, bind_map_left]
      apply masked_service_seen_bind_congr keep stamp decode crypto kdf world stop direction position
      intro actual next counter seen before
      rcases actual with ⟨⟨⟨hashed, currentFrontend⟩, currentMissing⟩, currentWord⟩
      cases hashed with
      | fail error => exact EvalDistEq.refl _
      | div => exact EvalDistEq.refl _
      | ok result =>
        cases result with
        | Err previous => exact EvalDistEq.refl _
        | Ok initial =>
          simp only [RawCtxMaterialInterpretation.rust_map_ok, RegistrationPublicationKernelErasure.mapOk,
            StateT.run_bind, StateT.run_lift]
          apply masked_service_seen_bind_congr keep stamp decode crypto kdf world stop direction position
          intro actual next counter seen before
          rcases actual with ⟨⟨⟨admitted, currentFrontend⟩, currentMissing⟩, currentWord⟩
          cases admitted with
          | false => exact EvalDistEq.refl _
          | true =>
            simp only [ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished,
              StateT.run_bind, StateT.run_lift]
            have pure_apply {A : Type} (value : A) (flag : Bool) (state : SlotViewType n source P KemSK) :
                (pure value : N A) flag state = pure ((value, flag), state) := rfl
            have map_apply {A B : Type} (f : A → B)
                (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
                (state : SlotViewType n source P KemSK) :
                (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state := by
              change (f <$> work).run state = _
              rw [StateT.run_map]
              rfl
            simp only [erasedBuildFrontendQueries, StateT.run, pure_apply, map_apply, bind_pure_comp, Functor.map_map]
            exact build_service_commit_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
              allocation credential helper writer control lookup.ready.reference
              {initial with application := pending.application} {initial with application := right} rfl rfl
              (by simpa only [application] using agree) currentFrontend currentMissing currentWord next counter seen before

/-- Execute the actual pin/size/presence admission with its original three state layers. -/
noncomputable def buildPinWork
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (frontend : Front) (missing : Bool) (beforeWord : SlotViewType n source P KemSK) :=
  let implementation := erasedBuildFrontendQueries (n := n) (source := source) (KemSK := KemSK)
    kdf sourceDecode allocation credential reservePeer helper writer
  (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
    (fun request => StateT.lift (implementation (.inl request)))
    (StateT.lift (implementation (.inr (.inl ()))))
    (fun keyId => StateT.lift (implementation (.inr (.inr (.inl keyId)))))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
      (fun control reference initial => implementation (.inr (.inr (.inr (control, reference, initial))))))
    control ready application pin).run frontend).run missing).run beforeWord

include respects fits in
/-- The actual public admissions use only equal lengths and preserve one shared presence callback. -/
theorem build_pin_payload_masked
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (left right : Slice U8) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (frontend : Front) (missing : Bool) (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (buildPinWork sourceDecode kdf allocation credential reservePeer helper writer control ready left pin frontend missing beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (buildPinWork sourceDecode kdf allocation credential reservePeer helper writer control ready right pin frontend missing beforeWord)
      next counter seen before := by
  have lengths := payload_agree_length keep direction position fits _ _ agree
  unfold buildPinWork RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  dsimp only
  cases pin with
  | fail error => exact EvalDistEq.refl _
  | div => exact EvalDistEq.refl _
  | ok pin =>
    cases pin with
    | none => exact EvalDistEq.refl _
    | some pin =>
      dsimp only
      have beginRight := build_lookup_begin_application_map control pin ready left right
      have beginSelf := build_lookup_begin_application_map control pin ready left left
      rw [← beginRight]
      cases begun : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready left with
      | fail error => exact EvalDistEq.refl _
      | div => exact EvalDistEq.refl _
      | ok result =>
        cases result with
        | Err previous => exact EvalDistEq.refl _
        | Ok lookup =>
          rw [begun] at beginSelf
          have application : lookup.application = left := by
            change RustM.ok (core.result.Result.Ok {lookup with application := left}) = .ok (core.result.Result.Ok lookup) at beginSelf
            exact (congrArg (fun value : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup => value.application)
              (core.result.Result.Ok.inj (RustM.ok.inj beginSelf))).symm
          simp only [RawCtxMaterialInterpretation.rust_map_ok, RegistrationPublicationKernelErasure.mapOk]
          rw [← build_preflight_length_congr left right lookup.keyId lengths]
          by_cases admitted : RegistrationServerSdkSource.preflight left lookup.keyId
          · simp only [ite_eq_left admitted, StateT.run_bind]
            apply masked_service_seen_bind_congr keep stamp decode crypto kdf world stop direction position
            intro actual next counter seen before
            rcases actual with ⟨⟨⟨occupied, currentFrontend⟩, currentMissing⟩, currentWord⟩
            exact build_occupancy_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
              allocation credential reservePeer helper writer control lookup right occupied
              (by simpa only [application] using agree) currentFrontend currentMissing currentWord next counter seen before
          · simp only [ite_eq_right admitted]
            exact EvalDistEq.refl _

include respects fits in
/-- The original one-use frontend consumes the SAME handle and runs the internally proved admissions. -/
theorem build_frontend_program_payload_masked
    (handle : Nat) (left right : Slice U8)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (frontend : Front) (missing : Bool) (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let implementation := erasedBuildFrontendQueries (n := n) (source := source) (KemSK := KemSK)
      kdf sourceDecode allocation credential reservePeer helper writer
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (((simulateQ implementation (buildFrontendWork handle (some left) frontend)).run missing).run beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      (((simulateQ implementation (buildFrontendWork handle (some right) frontend)).run missing).run beforeWord)
      next counter seen before := by
  dsimp only
  rw [build_frontend_fold, build_frontend_fold]
  unfold buildFrontendCore
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle frontend with
  | mk optional current =>
    cases optional with
    | none => exact EvalDistEq.refl _
    | some ready =>
      simp only
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run]
      simp only [StateT.run_bind]
      exact build_pin_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
        allocation credential reservePeer helper writer current.control ready left right (.ok (.Some current.pin))
        agree current missing beforeWord next counter seen before

include respects fits in
/-- Actual component refusal and frontend publication retain the same whole masked result. -/
theorem build_frontend_payload_masked
    (handle : Nat) (left right : Slice U8)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (frontend : Front) (beforeWord : SlotViewType n source P KemSK)
    (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedBuildFrontend (source := source) kdf sourceDecode allocation credential reservePeer helper writer
        handle (some left) frontend).run beforeWord) next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedBuildFrontend (source := source) kdf sourceDecode allocation credential reservePeer helper writer
        handle (some right) frontend).run beforeWord) next counter seen before := by
  simp only [erasedBuildFrontend, StateT.run_map]
  rw [masked_service_seen_map, masked_service_seen_map]
  exact (build_frontend_program_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    allocation credential reservePeer helper writer handle left right agree frontend false beforeWord next counter seen before).map _

include respects fits in
/-- The full original Build masks initially and commits only over its SAME reached state. -/
theorem build_payload_masked
    (handle : Nat) (left right : Slice U8)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C) (seen : Bool)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some left)).run beforeWord)
      next counter seen before =ᵈ
    maskedServiceRunSeen keep stamp decode crypto kdf world stop direction position
      ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some right)).run beforeWord)
      next counter seen before := by
  simp only [erasedBuild, StateT.run]
  rw [masked_service_seen_map, masked_service_seen_map]
  exact (build_frontend_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    allocation credential reservePeer helper writer handle left right agree _ _ next counter seen before).map _

include respects fits in
/-- A fresh query observer is the original Build masked service law, with no changed incoming stamp. -/
theorem build_payload_masked_fresh
    (handle : Nat) (left right : Slice U8)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedServiceRun keep stamp decode crypto kdf world stop direction position
      ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some left)).run beforeWord)
      next counter before =ᵈ
    maskedServiceRun keep stamp decode crypto kdf world stop direction position
      ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some right)).run beforeWord)
      next counter before :=
  build_payload_masked keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    allocation credential reservePeer helper writer handle left right agree beforeWord next counter false before

include respects fits in
/-- The actual safe Build supplies the erased compiler transport internally on the SAME full projected seed. -/
theorem build_payload_erased_masked
    (handle : Nat) (left right : Slice U8)
    (agree : PayloadAgree keep (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right))
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some left)).run beforeWord)))
      next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some right)).run beforeWord)))
      next counter (before.1, receiveView keep before.2) := by
  rw [← masked_service_erased keep stamp respects decode crypto kdf world stop direction position fits
      ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some left)).run beforeWord)
      (erased_build_queries kdf sourceDecode allocation credential reservePeer helper writer handle (some left) beforeWord),
    ← masked_service_erased keep stamp respects decode crypto kdf world stop direction position fits
      ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle (some right)).run beforeWord)
      (erased_build_queries kdf sourceDecode allocation credential reservePeer helper writer handle (some right) beforeWord)]
  exact build_payload_masked_fresh keep stamp respects decode sourceDecode crypto kdf world stop direction position fits
    allocation credential reservePeer helper writer handle left right agree beforeWord next counter before

#guard_full_output_values build_service_commit_payload_masked includes [build_service_payload_masked]
#guard_full_output_values buildOccupancyWork includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy]
#guard_full_output_values build_occupancy_payload_masked includes [build_public_ad_derive_application_map, masked_service_seen_bind_congr, build_service_commit_payload_masked]
#guard_full_output_values buildPinWork includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
#guard_full_output_values build_pin_payload_masked includes [build_preflight_length_congr, build_occupancy_payload_masked]
#guard_full_output_values build_frontend_program_payload_masked includes [build_frontend_fold, build_pin_payload_masked]
#guard_full_output_values build_frontend_payload_masked includes [build_frontend_program_payload_masked]
#guard_full_output_values build_payload_masked includes [build_frontend_payload_masked]
#guard_full_output_values build_payload_masked_fresh includes [build_payload_masked]
#guard_full_output_values build_payload_erased_masked includes [erased_build_queries, masked_service_erased, build_payload_masked_fresh]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_payload_masked_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_payload_masked_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_payload_erased_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_payload_erased_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildPinWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms buildPinWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_pin_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_pin_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_program_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_frontend_program_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_frontend_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_service_commit_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_service_commit_payload_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildOccupancyWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms buildOccupancyWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_occupancy_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms build_occupancy_payload_masked
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
