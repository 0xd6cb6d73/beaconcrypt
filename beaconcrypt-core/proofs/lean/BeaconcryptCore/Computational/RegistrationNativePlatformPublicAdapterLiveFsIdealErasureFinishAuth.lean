-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishBody

/-! Actual Finish authentication factors through the entering owner/Word view. Its original hash retains the actual charge, cache, digest and current mask; pure verification uses the unchanged request and source. No source or handler frame is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual detached frontend/Env/observation coordinates with the prescribed owner and full slot projections. -/
abbrev FinishViewM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateT (List (OwnerViewType n source P)) (StateT Env
    (StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec)))

/-- Original authentication on the kept state: the real hash is evaluated once and pure signature checks retain their original semantics. -/
noncomputable def erasedFinishAuthentication {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) :
    QueryImpl RegistrationAuthenticationExecutor.Spec (FinishViewM n source P KemSK)
  | .hash request => fun owners environment before =>
      (fun result => (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), owners), environment),
        (before.1, result.2))) <$>
          (erasedHashWord (source := source) (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)).run before.2
  | .mldsa request => pure (RegistrationAuthenticationShared.verifyMldsa source.verify request)
  | .ed25519 request => pure (RegistrationAuthenticationShared.verifyEd25519 setup.source.crypto request)

/-- Every actual authentication query retains its original reply and full reached view from the entering kept locals alone. -/
theorem finish_authentication_query_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (direction : Direction) (position : Nat)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((authentication setup query).run owners).run environment).run before) =
    ((((erasedFinishAuthentication setup query).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  cases query with
  | mldsa request => rfl
  | ed25519 request => rfl
  | hash request =>
    have actual := hash_word_view direction position
      (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request) before.2
    let post := fun result : CtxDigest × SlotViewType n source P KemSK =>
      (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1),
        projectedOwners direction position before.2.1.1 owners), environment), (before.1, result.2))
    have lifted := congrArg (fun work : OracleComp ServiceSpec (CtxDigest × SlotViewType n source P KemSK) => post <$> work) actual
    calc
      _ = post <$> (Prod.map id (slotView direction position) <$>
        (World.maskedQueries (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))).run before.2) := by
        simp only [authentication, StateT.run, Functor.map_map, post]
        simp only [World.maskedQueries, World.queries, worldWork, nativeWork, effects,
          effectKind, capability, publicHash, finishNative, StateT.run, bind_pure_comp,
          Functor.map_map, projectFinishLocals, projectedOwners]
        rfl
      _ = _ := by
        simpa only [erasedFinishAuthentication, StateT.run, post] using lifted

/-- The same query law threads through every original authentication program without a caller state frame. -/
theorem finish_authentication_program_view {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (direction : Direction) (position : Nat)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((simulateQ (authentication setup) work).run owners).run environment).run before) =
    ((((simulateQ (erasedFinishAuthentication setup) work).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  revert owners environment before
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro owners environment before
      rfl
  | query_bind query next ih =>
      intro owners environment before
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← finish_authentication_query_view setup direction position query owners environment before]
      simp only [bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro result supported
      exact ih result.1.1.1 result.1.1.2 result.1.2 result.2

/-- The actual aborted-phase write on the projected local owner list retains every other coordinate. -/
def finishAbortOwners (index : Nat) (aborted : pqxdh.BeaconAborted)
    (owners : List (OwnerViewType n source P)) : List (OwnerViewType n source P) :=
  match owners[index]? with
  | none => owners
  | some owner => owners.set index (owner.1, owner.2.1, owner.2.2.1, owner.2.2.2.1,
      owner.2.2.2.2.1, owner.2.2.2.2.2.1, owner.2.2.2.2.2.2.1, .inl (.aborted aborted),
      owner.2.2.2.2.2.2.2.2)

/-- The real preparation phase write needs no owner alignment, uniqueness or incoming phase promise. -/
theorem projected_owners_abort_phase (direction : Direction) (position : Nat)
    (before : Native n source P) (index : Nat) (aborted : pqxdh.BeaconAborted)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    projectedOwners direction position before (finishPhaseOwners index (.aborted aborted) owners) =
      finishAbortOwners index aborted (projectedOwners direction position before owners) := by
  unfold finishPhaseOwners finishAbortOwners projectedOwners
  rw [List.getElem?_map]
  cases selected : owners[index]? with
  | none => simp only [Option.map_none]
  | some owner =>
      simp only [Option.map_some, List.map_set]
      rfl

/-- Complete actual prepareAuthentication factors through entering views, including its preceding local abort phase and all real authentication branches. -/
theorem finish_prepare_authentication_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (direction : Direction) (position index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) =
    ((((simulateQ (erasedFinishAuthentication setup)
      (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))).run
      (finishAbortOwners index aborted (projectedOwners direction position before.2.1.1 owners))).run environment).run
      (before.1, slotView direction position before.2)) := by
  rw [finish_authentication_run, finish_authentication_program_view, projected_owners_abort_phase]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.FinishViewM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.FinishViewM
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishAuthentication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishAbortOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishAbortOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_abort_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_abort_phase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_authentication_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_authentication_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_query_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_authentication_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_authentication_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_abort_phase]
