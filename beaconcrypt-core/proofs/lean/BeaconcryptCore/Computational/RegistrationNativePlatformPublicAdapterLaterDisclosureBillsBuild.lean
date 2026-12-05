-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsHash
/-! The literal root-reference Build frontend has one AD transcript hash and the source-derived four-hash completion allowance. Every admission and failure path is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env M)
variable {source : RegistrationNativeMldsa.Source}
variable {n : Nat} {P E I KemSK : Type} {base : OracleSpec I}
private theorem pure_apply {T X : Type} {m : Type → Type} [Monad m] (value : X) (state : T) :
    (pure value : StateT T m X) state = pure (value, state) := rfl
private theorem bind_apply {T X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT T m X) (next : X → StateT T m Y) (state : T) :
    (work >>= next) state = work state >>= fun result => next result.1 result.2 := rfl
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (change : X → Y) (work : StateT T m X) (state : T) :
    (change <$> work) state = Prod.map change id <$> work state := StateT.run_map change work state

variable [primitive : AdapterSealPrimitive.Operations]

/-- The actual Build callback has at most five shared-hash requests: one transcript and the four-hash source completion bill. -/
theorem build_hash (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P →
    RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8)) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure
      allocation erased reservePeer helper writer hmac handle application) 5 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
  simp only [StateT.run, isQueryBoundP_map_iff]
  generalize taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front = moved
  rcases moved with ⟨_ | ready, current⟩
  · change (pure _ : Env n _).IsQueryBoundP Hash 5
    trivial
  · cases application with
    | none =>
      change (pure _ : Env n _).IsQueryBoundP Hash 5
      trivial
    | some payload =>
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin
      dsimp [StateT.lift]
      simp only [pure_bind]
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      dsimp only
      cases looked : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin current.control current.pin ready payload with
      | fail error | div =>
          change (pure _ : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n _).IsQueryBoundP (Hash (n := n)) 5
          trivial
      | ok outcome => cases outcome with
        | Err previous =>
            change (pure _ : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n _).IsQueryBoundP (Hash (n := n)) 5
            trivial
        | Ok lookup =>
            dsimp only
            split
            · simp only [StateT.run_bind, StateT.run_lift,
                RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present,
                bind_map_left, bind_pure_comp]
              apply isQueryBoundP_bind (n := 0) (m := 5)
              · simp [StateT.lift, bind_pure_comp, Hash]
              · rintro ⟨occupied, previous⟩ _
                dsimp only
                unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
                cases admitted : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
                | fail error | div =>
                    exact isQueryBoundP_pure (Hash (n := n)) _ 5
                | ok outcome => cases outcome with
                  | Err control => exact isQueryBoundP_pure (Hash (n := n)) _ 5
                  | Ok pending =>
                      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
                      dsimp only
                      cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
                      | fail error | div =>
                          simp only [StateT.run_pure, pure_bind]
                          exact isQueryBoundP_pure (Hash (n := n)) _ 5
                      | ok request =>
                          simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]
                          apply isQueryBoundP_bind (n := 1) (m := 4)
                          · simpa only [StateT.lift, bind_pure_comp, isQueryBoundP_map_iff] using ad_hash (n := n) request
                          · rintro ⟨digest, state⟩ _
                            dsimp only
                            cases hashed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending digest with
                            | fail error | div => exact isQueryBoundP_pure (Hash (n := n)) _ 4
                            | ok outcome => cases outcome with
                              | Err control => exact isQueryBoundP_pure (Hash (n := n)) _ 4
                              | Ok initial =>
                                  simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]
                                  apply isQueryBoundP_bind (n := 0) (m := 4)
                                  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve,
                                      StateT.run, isQueryBoundP_map_iff]
                                    exact coins_hash _
                                  · rintro ⟨admitted, placed⟩ _
                                    cases admitted with
                                    | false => exact isQueryBoundP_pure (Hash (n := n)) _ 4
                                    | true =>
                                        simp only [ite_true]
                                        unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
                                        simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp]
                                        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
                                        split
                                        · simp only [StateT.run, bind_apply, map_apply, pure_apply,
                                            bind_pure_comp, Functor.map_map, isQueryBoundP_map_iff]
                                          exact branch_hash _ _ _ _ _ _ _ _ _ _ _ _
                                        · exact isQueryBoundP_pure (Hash (n := n)) _ 4

            · change (pure _ : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n _).IsQueryBoundP (Hash (n := n)) 5
              trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.build_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.build_hash
