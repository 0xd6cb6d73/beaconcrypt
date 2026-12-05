-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildBody

/-! Literal one-use Build admission keeps token, component-refusal and complete Word states. Its original hash, occupancy, reservation and actual body are counted at the states they really reach. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK X Y : Type}
private abbrev FrontM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK X : Type) :=
  StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State (StateT Bool (ServiceM n source P KemSK)) X

private theorem front_pure_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (value : X) (count : Nat) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool) (before : State n source P KemSK) :
    ((((pure value : FrontM n source P KemSK X).run front).run seen).run before).IsQueryBoundP predicate count := by
  exact isQueryBoundP_pure _ _ _

private theorem front_bind_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (work : FrontM n source P KemSK X) (next : X → FrontM n source P KemSK Y) (first rest : Nat)
    (bounded : ∀ front seen before, (((work.run front).run seen).run before).IsQueryBoundP predicate first)
    (continued : ∀ value front seen before, ((((next value).run front).run seen).run before).IsQueryBoundP predicate rest)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool) (before : State n source P KemSK) :
    (((((work >>= next).run front).run seen).run before)).IsQueryBoundP predicate (first + rest) := by
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (bounded front seen before) ?_
  intro actual _supported
  exact continued actual.1.1.1 actual.1.1.2 actual.1.2 actual.2

private theorem front_derive_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM n source P KemSK)) (count : Nat)
    (bounded : ∀ request front seen before, ((((hash request).run front).run seen).run before).IsQueryBoundP predicate count)
    (pending : RegistrationBoundKeySchedule.PublicAd)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool) (before : State n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending).run front).run seen).run before).IsQueryBoundP predicate count := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  cases (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
  | fail error => exact front_pure_bound _ _ _ _ _ _
  | div => exact front_pure_bound _ _ _ _ _ _
  | ok request =>
    rw [← Nat.add_zero count]
    exact front_bind_bound predicate _ _ count 0 (bounded request)
      (fun _ => front_pure_bound predicate _ 0) front seen before

private theorem front_occupancy_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM n source P KemSK)) (reserve : FrontM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontM n source P KemSK) (alloc.vec.Vec U8)) (hashCost bodyCost : Nat)
    (hashBound : ∀ request front seen before, ((((hash request).run front).run seen).run before).IsQueryBoundP predicate hashCost)
    (reserveBound : ∀ front seen before, (((reserve.run front).run seen).run before).IsQueryBoundP predicate 0)
    (bodyBound : ∀ control reference initial front seen before,
      ((((finish control reference initial).run front).run seen).run before).IsQueryBoundP predicate bodyCost)
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool) (before : State n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied).run front).run seen).run before).IsQueryBoundP
      predicate (hashCost + bodyCost) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error => exact front_pure_bound _ _ _ _ _ _
  | div => exact front_pure_bound _ _ _ _ _ _
  | ok result => cases result with
    | Err previous => exact front_pure_bound _ _ _ _ _ _
    | Ok pending =>
      apply front_bind_bound predicate _ _ hashCost bodyCost
        (front_derive_bound predicate hash hashCost hashBound pending)
      intro actual current bit reached
      cases actual with
      | fail error => exact front_pure_bound _ _ _ _ _ _
      | div => exact front_pure_bound _ _ _ _ _ _
      | ok result => cases result with
        | Err previous => exact front_pure_bound _ _ _ _ _ _
        | Ok initial =>
          dsimp only
          rw [← Nat.zero_add bodyCost]
          apply front_bind_bound predicate _ _ 0 bodyCost reserveBound
          intro admitted current bit reached
          cases admitted
          · exact front_pure_bound _ _ _ _ _ _
          · exact bodyBound control lookup.ready.reference initial current bit reached

private theorem front_pin_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM n source P KemSK))
    (reserve : FrontM n source P KemSK Bool) (present : U64 → FrontM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontM n source P KemSK) (alloc.vec.Vec U8))
    (hashCost bodyCost : Nat)
    (hashBound : ∀ request front seen before, ((((hash request).run front).run seen).run before).IsQueryBoundP predicate hashCost)
    (reserveBound : ∀ front seen before, (((reserve.run front).run seen).run before).IsQueryBoundP predicate 0)
    (presentBound : ∀ keyId front seen before, ((((present keyId).run front).run seen).run before).IsQueryBoundP predicate 0)
    (bodyBound : ∀ control reference initial front seen before,
      ((((finish control reference initial).run front).run seen).run before).IsQueryBoundP predicate bodyCost)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (seen : Bool) (before : State n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result).run front).run seen).run before).IsQueryBoundP predicate (hashCost + bodyCost) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error => exact front_pure_bound _ _ _ _ _ _
  | div => exact front_pure_bound _ _ _ _ _ _
  | ok pin => cases pin with
    | none => exact front_pure_bound _ _ _ _ _ _
    | some pin =>
      dsimp only
      cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
      | fail error => exact front_pure_bound _ _ _ _ _ _
      | div => exact front_pure_bound _ _ _ _ _ _
      | ok result => cases result with
        | Err previous => exact front_pure_bound _ _ _ _ _ _
        | Ok lookup =>
          dsimp only
          split
          · rw [← Nat.zero_add (hashCost + bodyCost)]
            exact front_bind_bound predicate _ _ 0 (hashCost + bodyCost) (presentBound lookup.keyId)
              (fun occupied => front_occupancy_bound predicate hash reserve finish hashCost bodyCost hashBound reserveBound bodyBound control lookup occupied)
              front seen before
          · exact front_pure_bound _ _ _ _ _ _

private theorem front_lift_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (work : StateT Bool (ServiceM n source P KemSK) X) (count : Nat)
    (bounded : ∀ seen before, ((work.run seen).run before).IsQueryBoundP predicate count)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (seen : Bool) (before : State n source P KemSK) :
    ((((StateT.lift work : FrontM n source P KemSK X).run front).run seen).run before).IsQueryBoundP predicate count := by
  simpa only [StateT.run_lift, StateT.run_bind, StateT.run_pure, StateT.run_map, bind_pure_comp, isQueryBoundP_map_iff] using bounded seen before

private theorem front_finished_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8)) (cost : Nat)
    (bounded : ∀ control reference initial seen before,
      (((service control reference initial).run seen).run before).IsQueryBoundP predicate cost)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (seen : Bool) (before : State n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial).run front).run seen).run before).IsQueryBoundP predicate cost := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  rw [← Nat.add_zero cost]
  apply front_bind_bound predicate _ _ cost 0
    (front_lift_bound predicate _ cost (bounded control reference initial))
  intro result current bit reached
  exact isQueryBoundP_pure _ _ _

private theorem front_build_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8)) (hashCost bodyCost : Nat)
    (hashBound : ∀ request seen before, (((hash request).run seen).run before).IsQueryBoundP predicate hashCost)
    (pinBound : ∀ value seen before, (((pin value).run seen).run before).IsQueryBoundP predicate 0)
    (reserveBound : ∀ seen before, ((reserve.run seen).run before).IsQueryBoundP predicate 0)
    (presentBound : ∀ keyId seen before, (((present keyId).run seen).run before).IsQueryBoundP predicate 0)
    (bodyBound : ∀ control reference initial seen before,
      (((service control reference initial).run seen).run before).IsQueryBoundP predicate bodyCost)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (seen : Bool) (before : State n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application).run front).run seen).run before).IsQueryBoundP predicate (hashCost + bodyCost) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front with
  | mk ready current => cases ready with
    | none => exact isQueryBoundP_pure _ _ _
    | some ready => cases application with
      | none => exact isQueryBoundP_pure _ _ _
      | some application =>
        unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
        rw [← Nat.zero_add (hashCost + bodyCost)]
        apply front_bind_bound predicate _ _ 0 (hashCost + bodyCost)
          (front_lift_bound predicate _ 0 (pinBound current.pin))
        intro actual next bit reached
        exact front_pin_bound predicate _ _ _ _ hashCost bodyCost
          (fun request => front_lift_bound predicate _ hashCost (hashBound request))
          (front_lift_bound predicate _ 0 reserveBound)
          (fun keyId => front_lift_bound predicate _ 0 (presentBound keyId))
          (front_finished_bound predicate service bodyCost bodyBound)
          current.control ready application actual next bit reached

variable {E : Type}
private theorem front_word_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem actual_frontend_bound (predicate : ServiceSpec.Domain → Prop) [DecidablePred predicate]
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hashCost bodyCost : Nat)
    (hashBound : ∀ bytes before, ((responseHash bytes : ServiceM n source P KemSK CtxDigest).run before).IsQueryBoundP predicate hashCost)
    (reserveBound : ∀ before, ((platformWork reservePeer : ServiceM n source P KemSK Bool).run before).IsQueryBoundP predicate 0)
    (presentBound : ∀ keyId before, ((worldWork (effects (.inr (.peerPresent keyId))) : ServiceM n source P KemSK Bool).run before).IsQueryBoundP predicate 0)
    (bodyBound : ∀ control reference initial before,
      ((Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
        credential writer control reference initial : ServiceM n source P KemSK _).run before).IsQueryBoundP predicate bodyCost)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) :
    (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run front).run before).IsQueryBoundP predicate (hashCost + bodyCost) := by
  unfold Build.frontend
  simp only [bind_pure_comp]
  simp only [StateT.run, front_word_map_apply, isQueryBoundP_map_iff]
  apply front_build_bound predicate _ _ _ _ _ hashCost bodyCost
  · intro request seen current
    change ((do
      let digest ← responseHash (RegistrationInputs.hashBytes request)
      pure (core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest), seen) : ServiceM n source P KemSK _).run current).IsQueryBoundP predicate hashCost
    simpa only [StateT.run_bind, StateT.run_pure, StateT.run_map, bind_pure_comp, isQueryBoundP_map_iff] using hashBound _ current
  · intro pin seen current
    exact isQueryBoundP_pure _ _ _
  · intro seen current
    simpa only [StateT.run_lift, StateT.run_bind, StateT.run_pure, StateT.run_map, bind_pure_comp, isQueryBoundP_map_iff] using reserveBound current
  · intro keyId seen current
    change ((StateT.lift (worldWork (effects (.inr (.peerPresent keyId)))) : StateT Bool (ServiceM n source P KemSK) Bool).run seen).run current |>.IsQueryBoundP predicate 0
    simpa only [StateT.run_lift, StateT.run_bind, StateT.run_pure, StateT.run_map, bind_pure_comp, isQueryBoundP_map_iff] using presentBound keyId current
  · intro control reference initial seen current
    change (((fun value => _) <$> Build.service crypto decode allocation
      (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial).run current).IsQueryBoundP predicate bodyCost
    simpa only [StateT.run_map, isQueryBoundP_map_iff] using bodyBound control reference initial current

/-- Actual pin, size, occupancy and reservation admission adds one AD hash before the real two-hash/one-seal body. -/
theorem build_frontend_class (kind : QueryClass)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) :
    (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run front).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 3 | .seal => 1 | .raw => 0) := by
  have result := actual_frontend_bound (servicePredicate kind) crypto decode allocation credential reservePeer helper writer
    (match kind with | .hash => 1 | _ => 0) (match kind with | .hash => 2 | .seal => 1 | .raw => 0)
    (response_hash_class kind) (platform_class_bound kind reservePeer)
    (fun keyId current => world_work_class_bound kind _ 0 (fun record => effects_class_bound kind (.inr (.peerPresent keyId)) record) current)
    (fun control reference initial => build_service_class kind crypto decode allocation _ credential writer control reference initial)
    handle application front before
  cases kind <;> exact result

/-- Actual admission has no selected plaintext of its own; the literal body supplies its slice bound internally. -/
theorem build_frontend_fits
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) :
    (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run front).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  apply (isQueryBoundP_zero_iff _ _).mp
  exact actual_frontend_bound _ crypto decode allocation credential reservePeer helper writer 0 0
    (fun bytes current => (isQueryBoundP_zero_iff _ _).mpr
      (no_seals_plaintext_fits _ _ (response_hash_class .seal bytes current)))
    (fun current => (isQueryBoundP_zero_iff _ _).mpr
      (no_seals_plaintext_fits _ _ (platform_class_bound .seal reservePeer current)))
    (fun keyId current => (isQueryBoundP_zero_iff _ _).mpr
      (no_seals_plaintext_fits _ _ (world_work_class_bound .seal _ 0
        (fun record => effects_class_bound .seal (.inr (.peerPresent keyId)) record) current)))
    (fun control reference initial current => (isQueryBoundP_zero_iff _ _).mpr
      (build_service_fits crypto decode allocation _ credential writer control reference initial current))
    handle application front before

/-- Complete actual Build commits the returned frontend over the actual reached Word at three hashes, one seal and no raw opening. -/
theorem build_class (kind : QueryClass)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) :
    ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 3 | .seal => 1 | .raw => 0) := by
  rw [Build.build_run]
  rw [← Nat.add_zero (match kind with | .hash => 3 | .seal => 1 | .raw => 0)]
  refine isQueryBoundP_bind
    (build_frontend_class kind crypto decode allocation credential reservePeer helper writer handle application _ _) ?_
  intro actual _supported
  exact isQueryBoundP_pure _ _ _

/-- Complete Build needs no caller allocation or plaintext-size certificate, including every refused path and fresh commit. -/
theorem build_fits
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) :
    ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  rw [Build.build_run]
  apply allQueriesSatisfy_bind
    (build_frontend_fits crypto decode allocation credential reservePeer helper writer handle application _ _)
  intro actual
  trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.response_hash_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_fits,
  OracleComp.isQueryBoundP_zero_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_frontend_fits]
