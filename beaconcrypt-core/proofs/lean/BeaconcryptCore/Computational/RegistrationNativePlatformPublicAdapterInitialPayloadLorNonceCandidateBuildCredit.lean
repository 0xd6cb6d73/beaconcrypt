-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordBuild
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomSessionCredit
/-! The current corrected-platform Server Build removes its one-use capability before pin lookup, transcript AD hashing, reservation and publication. Completion never modifies that retained capability roster. This module proves the exact frame for the literal controller, instantiates its actual symbolic source body and derives the spent atom-credit identity through any stateful source interpreter. Every optional refusal and primitive failure is retained; no callback success, AD value or whole-run law is supplied. This is the Build cut of the later full frontend credit invariant, not a nonce probability bound. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit
open RegistrationNativeSecretWordMessage (Message ServerReady ServerState)
open RegistrationNativePlatformSecretWordBuildControl (Service)
open RegistrationNativePlatformServerMaterialFrontend (Result AdHash)
variable {m : Type → Type} [Monad m] [LawfulMonad m] {Encoded : Type}
variable (deriveAd : AdHash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
private def retain (sessions : List (Option ServerReady)) (result : Result Encoded × ServerState) :
    Result Encoded × ServerState := (result.1, { result.2 with sessions := sessions })

private theorem afterResult_frame (control : pqxdh.ServerState) (reference : Message)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState))
    (before : ServerState) :
    retain before.sessions <$>
      (RegistrationNativePlatformSecretWordBuildControl.afterResult reserve service control reference action).run before =
      (RegistrationNativePlatformSecretWordBuildControl.afterResult reserve service control reference action).run before := by
  cases action with
  | fail error | div => simp only [RegistrationNativePlatformSecretWordBuildControl.afterResult, StateT.run_pure, map_pure, retain]
  | ok answer =>
    cases answer with
    | Err previous => simp only [RegistrationNativePlatformSecretWordBuildControl.afterResult, StateT.run_pure, map_pure, retain]
    | Ok selected =>
      simp only [RegistrationNativePlatformSecretWordBuildControl.afterResult, StateT.run_bind, StateT.run_lift,
        bind_pure_comp, bind_map_left, map_bind]
      refine bind_congr fun admitted => ?_
      cases admitted <;> simp only [Bool.false_eq_true, ite_false, ite_true, StateT.run_pure,
        map_pure, retain, StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
      refine bind_congr fun published => ?_
      cases published <;> simp only [StateT.run, map_pure,
        RegistrationNativePlatformSecretWordBuildControl.finish, retain]
      case ok value => cases value <;> rfl

private theorem afterOccupancy_frame (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (reference : Message) (occupied : Bool) (before : ServerState) :
    retain before.sessions <$>
      (RegistrationNativePlatformSecretWordBuildControl.afterOccupancy deriveAd reserve service control lookup reference occupied).run before =
      (RegistrationNativePlatformSecretWordBuildControl.afterOccupancy deriveAd reserve service control lookup reference occupied).run before := by
  cases resumed : lookup.resume occupied <;> simp only [RegistrationNativePlatformSecretWordBuildControl.afterOccupancy,
    resumed, StateT.run_pure, map_pure, retain]
  case ok value =>
    cases value with
    | Err previous => simp only [StateT.run_pure, map_pure, retain]
    | Ok pending =>
      simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left,
        map_bind, afterResult_frame]

private theorem afterPin_frame (control : pqxdh.ServerState) (ready : ServerReady) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : ServerState) :
    retain before.sessions <$>
      (RegistrationNativePlatformSecretWordBuildControl.afterPin deriveAd reserve present service control ready application current).run before =
      (RegistrationNativePlatformSecretWordBuildControl.afterPin deriveAd reserve present service control ready application current).run before := by
  cases current <;> simp only [RegistrationNativePlatformSecretWordBuildControl.afterPin, StateT.run,
    map_pure, retain]
  case ok optional =>
    cases optional <;> simp only [map_pure, retain]
    split <;> try simp only [map_pure, retain]
    split <;> try simp only [map_pure, retain]
    split
    · simp only [map_bind]
      refine bind_congr fun occupied => ?_
      exact afterOccupancy_frame deriveAd reserve service control _ ready.reference occupied before
    · simp only [map_pure, retain]

/-- The literal current completion keeps every retained capability across all callbacks and failures. -/
theorem complete_frame (ready : ServerReady) (application : Slice U8) (before : ServerState) :
    retain before.sessions <$>
      (RegistrationNativePlatformSecretWordBuildControl.complete deriveAd pin reserve present service ready application).run before =
      (RegistrationNativePlatformSecretWordBuildControl.complete deriveAd pin reserve present service ready application).run before := by
  simp only [RegistrationNativePlatformSecretWordBuildControl.complete, StateT.run, map_bind]
  exact bind_congr fun current => afterPin_frame deriveAd reserve present service before.control ready application current before

/-- Build removes the selected capability before every later callback, cancellation and failure. -/
theorem build_frame (handle : Nat) (application : Option (Slice U8)) (before : ServerState) :
    retain (RegistrationNativeSecretWordServerMaterial.take handle before).2.sessions <$>
      (RegistrationNativePlatformSecretWordBuildControl.build deriveAd pin reserve present service handle application).run before =
      (RegistrationNativePlatformSecretWordBuildControl.build deriveAd pin reserve present service handle application).run before := by
  unfold RegistrationNativePlatformSecretWordBuildControl.build
  cases moved : RegistrationNativeSecretWordServerMaterial.take handle before with
  | mk selected current =>
    cases selected <;> cases application <;>
      simp only [StateT.run, moved, map_pure, retain]
    exact complete_frame deriveAd pin reserve present service _ _ current

section Actual
variable {n : Nat} {Platform E : Type} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (reserve : StateT Platform ProbComp Bool)

/-- The concrete symbolic source body retains exactly its moved roster and all remaining public-state effects. -/
theorem body_frame (handle : Nat) (application : Option (Slice U8)) (before : ServerState)
    (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    (fun result => (retain (RegistrationNativeSecretWordServerMaterial.take handle before).2.sessions result.1, result.2)) <$>
      (((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reserve handle application).run before).run previous) =
      (((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reserve handle application).run before).run previous) := by
  have framed := build_frame
    (fun pending => RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformServerRestrictedService.adHash pending))
    (fun current => RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformServerRestrictedService.pin current))
    (RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformBoundCompiler.liftPlatform
      (RegistrationNativePlatformEffectCompiler.compile reserve)))
    (fun keyId => RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformEffectCompiler.effect (.inr (.peerPresent keyId))))
    (RegistrationNativePlatformSecretWordBuild.service (n := n) source view failure allocation erased helper sign writer)
    handle application before
  have applied := congrArg (fun action => action.run previous) framed
  simpa only [RegistrationNativePlatformSecretWordBuild.body, StateT.run_map] using applied

/-- Every interpreted actual source outcome has the roster after the real initial take. -/
theorem body_sessions {J S : Type} {spec : OracleSpec J}
    (implementation : QueryImpl (RegistrationNativePlatformSecretWordBuild.Spec n) (StateT S (OracleComp spec)))
    (handle : Nat) (application : Option (Slice U8)) (before : ServerState)
    (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) (initial : S)
    (result : ((Result (alloc.vec.Vec U8) × ServerState) × RegistrationNativePlatformBoundCompiler.PublicState Platform) × S)
    (supported : result ∈ support
      ((simulateQ implementation
        (((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reserve handle application).run before).run previous)).run initial)) :
    result.1.1.2.sessions = (RegistrationNativeSecretWordServerMaterial.take handle before).2.sessions := by
  have raw := OracleComp.support_simulateQ_run'_subset implementation
    (((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reserve handle application).run before).run previous)
    initial (by
      rw [StateT.run'_eq, support_map]
      exact Set.mem_image_of_mem Prod.fst supported)
  rw [← body_frame source view failure allocation erased helper sign writer reserve handle application before previous,
    support_map] at raw
  obtain ⟨actual, _possible, equal⟩ := raw
  exact (congrArg (fun value => value.1.2.sessions) equal).symm

/-- The actual interpreted Build spends its moved atom credit before AD hashing and every later outcome. -/
theorem body_credit {J S : Type} {spec : OracleSpec J}
    (implementation : QueryImpl (RegistrationNativePlatformSecretWordBuild.Spec n) (StateT S (OracleComp spec)))
    (handle : Nat) (application : Option (Slice U8)) (before : ServerState)
    (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) (initial : S)
    (result : ((Result (alloc.vec.Vec U8) × ServerState) × RegistrationNativePlatformBoundCompiler.PublicState Platform) × S)
    (supported : result ∈ support
      ((simulateQ implementation
        (((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reserve handle application).run before).run previous)).run initial)) :
    RegistrationNativeSecretWordAtomSessionCredit.count result.1.1.2.sessions +
      RegistrationNativeSecretWordAtomSessionCredit.weight (RegistrationNativeSecretWordServerMaterial.take handle before).1 =
      RegistrationNativeSecretWordAtomSessionCredit.count before.sessions := by
  rw [body_sessions source view failure allocation erased helper sign writer reserve implementation handle application before previous initial result supported]
  exact RegistrationNativeSecretWordAtomSessionCredit.take_credit handle before
end Actual
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.complete_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.complete_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.build_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.build_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_credit
