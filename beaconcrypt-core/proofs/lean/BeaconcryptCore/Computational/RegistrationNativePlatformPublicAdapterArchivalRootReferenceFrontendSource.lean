-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal
/-! Native World state is interpreted outside the root-reference frontend. These source equations retain the same actual stored-pin selection and AD hash, complete first-record callback and SDK control commit while the executable frontend stores only public state and reference tokens. This is an operational source interpretation, not independence of the retained native World. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (State)
variable {n : Nat} {Encoded Value : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

def restore (roots : Roots) (front : State) (nativeWorld : RegistrationServerRootCompiler.Local n) :
    RegistrationServerFrontendCompiler.State n :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots (fun _ => nativeWorld) front

def output (roots : Roots) (result : (Value × State) × RegistrationServerRootCompiler.Local n) :
    Value × RegistrationServerFrontendCompiler.State n := (result.1.1, restore roots result.1.2 result.2)

def service (roots : Roots) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT (RegistrationServerRootCompiler.Local n) m) Encoded := fun control reference initial =>
  finish control (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial)

omit [LawfulMonad m] in
private theorem world_run (roots : Roots) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n)
    (work : StateT (RegistrationServerRootCompiler.Local n) m Value) :
    (RegistrationNativePlatformServerSdk.world work).run (restore roots front nativeWorld) =
      (fun result => (result.1, restore roots front result.2)) <$> work.run nativeWorld := rfl

/-- The actual AD transcript request uses the existing shared capability-hash cache. -/
noncomputable def adHash (coins : QueryImpl unifSpec m) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT (RegistrationServerRootCompiler.Local n) m) := fun request => do
  let digest ← RegistrationNativePlatformServerCompletion.capability coins
    (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))
  pure (.Some (RegistrationAuthenticationShared.digestArray digest))

noncomputable def pin (coins : QueryImpl unifSpec m) (current : session.ServerAuthenticationPin) :
    StateT (RegistrationServerRootCompiler.Local n) m (RustM (core.option.Option session.ServerAuthenticationPin)) := fun before =>
  (fun result => (result.1, {before with world := (result.2, before.world.2)})) <$>
    simulateQ coins ((RegistrationNativeServerPinRecompute.native current.binding current.public_key).run before.world.1)

theorem pin_source (coins : QueryImpl unifSpec m) (roots : Roots) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) :
    (fun result => (result.1, restore roots front result.2)) <$> (pin coins front.pin).run nativeWorld =
      (RegistrationNativePlatformSourceBuild.pin coins).run (restore roots front nativeWorld) := by
  simp only [pin, RegistrationNativePlatformSourceBuild.pin, StateT.run, Functor.map_map]
  rfl

omit [LawfulMonad m] in
theorem present_source (coins : QueryImpl unifSpec m) (roots : Roots) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) (keyId : U64) :
    (fun result => (result.1, restore roots front result.2)) <$>
      (RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId)).run nativeWorld =
      (RegistrationNativePlatformCompletionSdk.nativePresent coins keyId).run (restore roots front nativeWorld) :=
  (world_run roots front nativeWorld _).symm

theorem finished_source (roots : Roots) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) :
    output roots <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished (service roots finish)
        control reference initial).run front).run nativeWorld =
      (RegistrationNativePlatformCompletionSdk.fromInitial finish control
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial)).run
        (restore roots front nativeWorld) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
    RegistrationNativePlatformCompletionSdk.fromInitial
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
  rw [world_run, bind_map_left]
  unfold service
  apply bind_congr
  intro result
  change output roots <$> (pure
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result.1 front, result.2) : m _) = _
  simpa only [map_pure, output, restore, Prod.map_def, id_eq] using
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit_source
      (m := m) roots result.2 result.1 front)

/-- Actual SDK AD hashing and the root-free hash client retain identical complete Local/frontend poststates. -/
theorem adHash_source (coins : QueryImpl unifSpec m) (roots : Roots) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) (reference : RegistrationNativeSecretWord.Key)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    (RegistrationNativePlatformCompletionSdk.nativeAdHash coins
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd roots reference pending)).run
        (restore roots front nativeWorld) =
      (fun result => (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference) result.1,
        restore roots front result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive (adHash coins) pending).run nativeWorld := by
  change (RegistrationNativePlatformServerSdk.world
    (RegistrationServerAdHash.runWith (adHash coins)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd roots reference pending))).run
      (restore roots front nativeWorld) = _
  rw [world_run, RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive_source,
    StateT.run_map, Functor.map_map]


private theorem map_apply {S A B : Type} (observe : A → B) (work : StateT S m A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before :=
  StateT.run_map observe work before

private theorem derive_lift {Front : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
        (fun request => StateT.lift (hash request)) pending =
      (StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) :
        StateT Front m _) := by
  funext before
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive,
    requested, map_apply, StateT.lift, bind_pure_comp, Functor.map_map, map_pure, Prod.map_def, id_eq]
  all_goals rfl

theorem afterOccupancy_source (coins : QueryImpl unifSpec m) (roots : Roots)
    (reserve : m Bool) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool)
    (front : State) (nativeWorld : RegistrationServerRootCompiler.Local n) :
    output roots <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
        (fun request => StateT.lift (adHash coins request)) (StateT.lift (StateT.lift reserve))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished (service roots finish))
        control lookup occupied).run front).run nativeWorld =
      (RegistrationNativePlatformCompletionSdk.afterOccupancy (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (StateT.lift reserve) finish control
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native roots lookup) occupied).run
        (restore roots front nativeWorld) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
    RegistrationNativePlatformCompletionSdk.afterOccupancy
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume_source]
  cases outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
      StateT.run_pure, map_pure]; rfl
  | ok result => cases result with
    | Err previous =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, StateT.run_pure, map_pure]
      rfl
    | Ok pending =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, derive_lift,
        StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
      rw [adHash_source, bind_map_left]
      apply bind_congr
      rintro ⟨hashed, afterHash⟩
      cases hashed with
      | fail error | div =>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
          StateT.run_pure, map_pure]
        rfl
      | ok result => cases result with
        | Err previous =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, StateT.run_pure, map_pure]
          rfl
        | Ok initial =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
            StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
          refine bind_congr (fun admitted => ?_)
          cases admitted with
          | false => simp only [Bool.false_eq_true, ite_false, StateT.run_pure, map_pure, output]
          | true => simpa only [ite_true] using
            finished_source roots finish control lookup.ready.reference initial front afterHash

theorem afterPin_source (coins : QueryImpl unifSpec m) (roots : Roots)
    (reserve : m Bool) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin))
    (front : State) (nativeWorld : RegistrationServerRootCompiler.Local n) :
    output roots <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (adHash coins request)) (StateT.lift (StateT.lift reserve))
        (fun keyId => StateT.lift (RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId)))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished (service roots finish))
        control ready application current).run front).run nativeWorld =
      (RegistrationNativePlatformCompletionSdk.afterPin (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (StateT.lift reserve)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins) finish control
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token roots ready)
        application current).run (restore roots front nativeWorld) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
    RegistrationNativePlatformCompletionSdk.afterPin
  cases current with
  | fail error | div => simp only [StateT.run_pure, map_pure]; rfl
  | ok pin =>
      cases pin with
      | none => simp only [StateT.run_pure, map_pure]; rfl
      | some pin =>
          dsimp only
          rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin_source]
          cases obtained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
          | fail error | div => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
              StateT.run_pure, map_pure]; rfl
          | ok result =>
              cases result with
              | Err previous =>
                  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
                    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
                    StateT.run_pure, map_pure]
                  rfl
              | Ok lookup =>
                  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
                    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
                    RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.request_source]
                  split
                  · simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
                    rw [← present_source coins roots front nativeWorld lookup.keyId, bind_map_left]
                    apply bind_congr
                    intro occupied
                    exact afterOccupancy_source coins roots reserve finish control lookup occupied.1 front occupied.2
                  · simp only [StateT.run_pure, map_pure]; rfl

theorem complete_source (coins : QueryImpl unifSpec m) (roots : Roots)
    (reserve : m Bool) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (ready : Server) (application : Slice U8) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) :
    output roots <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete (adHash coins) (pin coins)
        (StateT.lift reserve) (fun keyId => RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId))
        (service roots finish) ready application).run front).run nativeWorld =
      (RegistrationNativePlatformCompletionSdk.complete
        (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reserve)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins) finish
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token roots ready)
        application).run (restore roots front nativeWorld) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run,
    RegistrationNativePlatformCompletionSdk.complete_run, StateT.run_bind, map_bind,
    ← pin_source coins roots front nativeWorld, bind_map_left]
  apply bind_congr
  intro current
  exact afterPin_source coins roots reserve finish front.control ready application current.1 front current.2

omit [LawfulMonad m] in
private theorem sdk_build_run
    (deriveAd : RegistrationNativePlatformCompletionSdk.AdHash n m)
    (pin : StateT (RegistrationServerFrontendCompiler.State n) m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : RegistrationServerFrontendCompiler.State n) :
    (RegistrationNativePlatformCompletionSdk.build deriveAd pin reserve present finish handle application).run before =
      match RegistrationServerSdkSource.take handle before with
      | (none, current) => pure (.ok none, current)
      | (some token, current) => match application with
        | none => pure (.ok none, current)
        | some application => (RegistrationNativePlatformCompletionSdk.complete deriveAd pin reserve present finish token application).run current := rfl

theorem build_source (coins : QueryImpl unifSpec m) (roots : Roots)
    (reserve : m Bool) (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (handle : Nat) (application : Option (Slice U8)) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) :
    output roots <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build (adHash coins) (pin coins)
        (StateT.lift reserve) (fun keyId => RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId))
        (service roots finish) handle application).run front).run nativeWorld =
      (RegistrationNativePlatformCompletionSdk.build
        (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reserve)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins) finish handle application).run
        (restore roots front nativeWorld) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run, sdk_build_run]
  unfold restore
  rw [← RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source roots (fun _ => nativeWorld) handle front]
  cases selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front with
  | mk chosen current =>
      cases chosen with
      | none => simp only [Prod.map, Option.map_none, StateT.run_pure, map_pure]; rfl
      | some ready =>
          cases application with
          | none => simp only [Prod.map, Option.map_some, StateT.run_pure, map_pure]; rfl
          | some application => exact complete_source coins roots reserve finish ready application current nativeWorld

open BeaconcryptCore.Refinement
variable {E I KemSK Reader ResponseType : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

theorem native_build_source (coins : QueryImpl unifSpec m) (roots : Roots)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader ResponseType)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m) (erased : commitment.CommitmentTranscript)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (handle : Nat) (application : Option (Slice U8)) (front : State)
    (nativeWorld : RegistrationServerRootCompiler.Local n) :
    output roots <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build (adHash coins) (pin coins)
        (StateT.lift reserve) (fun keyId => RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId))
        (service roots (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
          (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
          (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer))
        handle application).run front).run nativeWorld =
      (RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reserve sign helper writer handle application).run
        (restore roots front nativeWorld) := by
  unfold RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformSourceBuild.buildSource
  exact build_source coins roots reserve _ handle application front nativeWorld

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.present_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.present_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.finished_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.finished_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.afterOccupancy_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.afterOccupancy_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.afterPin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.afterPin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.complete_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.complete_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.native_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.native_build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash_source
