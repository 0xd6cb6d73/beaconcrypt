-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformHiddenAllocationBuildCaps

/-! The World-external Build callback changes only the registration frontend, signing receipts, platform and entry-use history. Its actual supplied-material completion performs no owner allocation. These facts preserve the source owner-index list and record World owner count through every refusal and completion branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

private def Free {S α : Type} (work : StateT S (Env n) α) : Prop :=
  ∀ s, (work.run s).AllQueriesSatisfy Frozen

private theorem free_pure {S α : Type} (value : α) : Free (n := n) (pure value : StateT S (Env n) α) :=
  fun _ => allQueriesSatisfy_pure _ _

private theorem free_bind {S α β : Type} (work : StateT S (Env n) α) (next : α → StateT S (Env n) β)
    (first : Free work) (later : ∀ a, Free (next a)) : Free (work >>= next) := by
  intro s
  rw [StateT.run_bind]
  exact allQueriesSatisfy_bind (first s) (fun r => later r.1 r.2)

private theorem free_map {S α β : Type} (f : α → β) (work : StateT S (Env n) α) (first : Free work) : Free (f <$> work) := by
  intro s
  rw [StateT.run_map]
  exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (first s)

private theorem free_lift {S α : Type} (work : Env n α) (frozen : work.AllQueriesSatisfy Frozen) :
    Free (StateT.lift work : StateT S (Env n) α) := by
  intro s
  rw [StateT.run_lift]
  exact allQueriesSatisfy_bind frozen (fun _ => allQueriesSatisfy_pure _ _)

private theorem collapse_free {S α : Type}
    (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) α)
    (safe : RegistrationNativePlatformHiddenAllocationPublication.Quiet work) :
    Free (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse work) := by
  intro s
  apply RegistrationNativeHiddenAllocationCore.simulation
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
    RegistrationNativePlatformHiddenAllocationPublication.Allowed Frozen _ (work.run s)
  · exact safe s
  · intro query allowed
    rcases query with query | coin
    · exact (allQueriesSatisfy_query_iff _ _).mpr allowed
    · exact (allQueriesSatisfy_query_iff _ _).mpr rfl

private def Free2 {S T α : Type} (work : StateT S (StateT T (Env n)) α) : Prop :=
  ∀ s, Free (work.run s)

private theorem free2_pure {S T α : Type} (value : α) :
    Free2 (n := n) (pure value : StateT S (StateT T (Env n)) α) :=
  fun _ => free_pure _

private theorem free2_bind {S T α β : Type} (work : StateT S (StateT T (Env n)) α)
    (next : α → StateT S (StateT T (Env n)) β) (first : Free2 work) (later : ∀ a, Free2 (next a)) :
    Free2 (work >>= next) := by
  intro s
  rw [StateT.run_bind]
  exact free_bind _ _ (first s) (fun r => later r.1 r.2)

private theorem free2_lift {S T α : Type} (work : StateT T (Env n) α) (free : Free work) :
    Free2 (StateT.lift work : StateT S (StateT T (Env n)) α) := by
  intro s
  rw [StateT.run_lift]
  exact free_bind _ _ free (fun _ => free_pure _)

section Generic
variable {S T Encoded : Type}
local notation "M₂" => StateT S (StateT T (Env n))

private theorem derive_free (hash : registration.HashRequest → M₂ RegistrationServerAdHash.DigestReply)
    (hashFree : ∀ request, Free2 (hash request)) (pending : RegistrationBoundKeySchedule.PublicAd) :
    Free2 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  exact free2_bind _ _ (hashFree _) (fun _ => free2_pure _)

private theorem occupancy_free (hash : registration.HashRequest → M₂ RegistrationServerAdHash.DigestReply)
    (reserve : M₂ Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish M₂ Encoded)
    (hashFree : ∀ request, Free2 (hash request)) (reserveFree : Free2 reserve)
    (finishFree : ∀ control reference initial, Free2 (finish control reference initial))
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    Free2 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  cases action : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div => exact free2_pure _
  | ok result => cases result with
    | Err previous => exact free2_pure _
    | Ok pending =>
      apply free2_bind _ _ (derive_free hash hashFree pending)
      intro hashed
      cases hashed with
      | fail error | div => exact free2_pure _
      | ok result => cases result with
        | Err previous => exact free2_pure _
        | Ok initial =>
          apply free2_bind _ _ reserveFree
          intro admitted
          cases admitted
          · exact free2_pure _
          · exact finishFree control lookup.ready.reference initial

private theorem afterPin_free (hash : registration.HashRequest → M₂ RegistrationServerAdHash.DigestReply)
    (reserve : M₂ Bool) (present : U64 → M₂ Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish M₂ Encoded)
    (hashFree : ∀ request, Free2 (hash request)) (reserveFree : Free2 reserve)
    (presentFree : ∀ key, Free2 (present key))
    (finishFree : ∀ control reference initial, Free2 (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Free2 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error | div => exact free2_pure _
  | ok optional => cases optional with
    | none => exact free2_pure _
    | some pin =>
      dsimp only
      cases action : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
      | fail error | div => exact free2_pure _
      | ok selected => cases selected with
        | Err previous => exact free2_pure _
        | Ok lookup =>
          dsimp only
          split
          · exact free2_bind _ _ (presentFree lookup.keyId)
              (occupancy_free hash reserve finish hashFree reserveFree finishFree control lookup)
          · exact free2_pure _

private theorem complete_free (hash : registration.HashRequest → M₂ RegistrationServerAdHash.DigestReply)
    (pin : M₂ (RustM (core.option.Option session.ServerAuthenticationPin))) (reserve : M₂ Bool) (present : U64 → M₂ Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish M₂ Encoded)
    (hashFree : ∀ request, Free2 (hash request)) (pinFree : Free2 pin) (reserveFree : Free2 reserve)
    (presentFree : ∀ key, Free2 (present key))
    (finishFree : ∀ control reference initial, Free2 (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    Free2 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash pin reserve present finish control ready application) :=
  free2_bind _ _ pinFree (afterPin_free hash reserve present finish hashFree reserveFree presentFree finishFree control ready application)

private theorem finished_free
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service (StateT T (Env n)) Encoded)
    (serviceFree : ∀ control reference initial, Free (service control reference initial))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Free2 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) := by
  apply free2_bind _ _ (free2_lift _ (serviceFree control reference initial))
  intro result before
  exact free_pure _

private theorem frontend_build_free
    (hash : registration.HashRequest → StateT T (Env n) RegistrationServerAdHash.DigestReply)
    (pin : session.ServerAuthenticationPin → StateT T (Env n) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT T (Env n) Bool) (present : U64 → StateT T (Env n) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service (StateT T (Env n)) Encoded)
    (hashFree : ∀ request, Free (hash request)) (pinFree : ∀ current, Free (pin current)) (reserveFree : Free reserve)
    (presentFree : ∀ key, Free (present key)) (serviceFree : ∀ control reference initial, Free (service control reference initial))
    (handle : Nat) (application : Option (Slice U8)) :
    Free2 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application) := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
  dsimp only [StateT.run]
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk optional current => cases optional with
    | none => exact free_pure _
    | some ready => cases application with
      | none => exact free_pure _
      | some application =>
        exact complete_free _ _ _ _ _
          (fun request => free2_lift _ (hashFree request)) (free2_lift _ (pinFree current.pin))
          (free2_lift _ reserveFree) (fun key => free2_lift _ (presentFree key))
          (finished_free service serviceFree) current.control ready application current

end Generic

section Build
variable [primitive : AdapterSealPrimitive.Operations]
variable (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (e : State n mlSource KemSK P)

private theorem service_free (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Free (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service hide source view failure allocation erased
      helper sign writer hmac e control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
  split
  · exact collapse_free _ (RegistrationNativePlatformHiddenAllocationBuildCaps.branch source view failure allocation erased
      helper sign writer control initial _)
  · exact free_pure _

private theorem actual_frontend_free (reservePeer : StateT P ProbComp Bool) (handle : Nat) (application : Option (Slice U8)) :
    Free2 (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend hide source view failure allocation erased
      reservePeer sign helper writer hmac e handle application) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
  apply frontend_build_free
  · intro request
    apply free_lift
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr rfl) (fun _ => allQueriesSatisfy_pure _ _)
  · intro current
    exact free_pure _
  · intro previous
    exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (coins_frozen _)
  · intro key
    exact free_lift _ ((allQueriesSatisfy_query_iff _ _).mpr rfl)
  · exact service_free hide source view failure allocation erased helper sign writer hmac e

end Build
section Actual
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual reference-based Build preserves every source owner index and allocates no World owner. -/
theorem build_indices
    (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8)) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure
      allocation erased reservePeer helper writer hmac handle application) := by
  intro before
  constructor
  · intro r reached
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build, StateT.run, support_map] at reached
    obtain ⟨inner, _called, rfl⟩ := reached
    rfl
  · change AllQueriesSatisfy ((fun result => (result.1.1, _)) <$>
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend hide setup.source view failure allocation erased
        reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac before handle application).run
          before.front).run (before.world.world.2, before.platform)) Frozen
    exact RegistrationNativeHiddenAllocationCore.mapped _ _ _
      (actual_frontend_free hide setup.source view failure allocation erased helper (RegistrationNativeMldsa.owned mlSource credential)
        writer hmac before reservePeer handle application before.front (before.world.world.2, before.platform))

end Actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.build_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.build_indices
