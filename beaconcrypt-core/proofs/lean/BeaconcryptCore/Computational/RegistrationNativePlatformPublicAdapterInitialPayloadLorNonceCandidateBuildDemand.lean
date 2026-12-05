-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomSessionCredit
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordBuildControl
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordCapsTransport
/-! Every material demand reached by the actual corrected Server Build carries precisely the descriptor owned by the token moved at its initial take. Pin, occupancy, transcript AD hashing, reservation and all publication outcomes remain in their actual source order. The actual body therefore has at most the moved token’s atom weight many opaque-atom demands, including attempts that later fail before installation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand
open RegistrationNativeSecretWordMessage (Message ServerReady ServerState)
open RegistrationNativePlatformSecretWordBuildControl
variable {J S A B Encoded : Type} {spec : OracleSpec J}
private def Safe (p : J → Prop) (work : StateT S (OracleComp spec) A) : Prop :=
  ∀ before, (work.run before).AllQueriesSatisfy p
private theorem safe_pure (p : J → Prop) (value : A) : Safe p (pure value : StateT S (OracleComp spec) A) :=
  fun _ => allQueriesSatisfy_pure _ _
private theorem safe_bind (p : J → Prop) (work : StateT S (OracleComp spec) A)
    (next : A → StateT S (OracleComp spec) B) (first : Safe p work) (later : ∀ value, Safe p (next value)) :
    Safe p (work >>= next) := by
  intro before
  rw [StateT.run_bind]
  exact allQueriesSatisfy_bind (first before) (fun result => later result.1 result.2)
variable (p : J → Prop)
    (deriveAd : RegistrationNativePlatformServerMaterialFrontend.AdHash (StateT S (OracleComp spec)))
    (pin : session.ServerAuthenticationPin → StateT S (OracleComp spec) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S (OracleComp spec) Bool) (present : U64 → StateT S (OracleComp spec) Bool)
    (service : Service (StateT S (OracleComp spec)) Encoded)
private theorem afterResult_safe (reserved : Safe p reserve)
    (control : pqxdh.ServerState) (reference : Message)
    (serviced : ∀ initial, Safe p (service control initial reference))
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState)) (before : ServerState) :
    Safe p ((afterResult reserve service control reference action).run before) := by
  cases action with
  | fail error | div => exact safe_pure _ _
  | ok result => cases result with
    | Err previous => exact safe_pure _ _
    | Ok initial =>
      simp only [afterResult, StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
      apply safe_bind _ _ _ reserved
      intro admitted
      cases admitted with
      | false => exact safe_pure _ _
      | true =>
        simp only [ite_true, StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
        exact safe_bind _ _ _ (serviced initial) (fun _ => safe_pure _ _)
private theorem afterOccupancy_safe (reserved : Safe p reserve) (hashed : ∀ pending, Safe p (deriveAd pending))
    (control : pqxdh.ServerState) (lookup : peer.CompletionLookup) (reference : Message) (occupied : Bool)
    (serviced : ∀ initial, Safe p (service control initial reference)) (before : ServerState) :
    Safe p ((afterOccupancy deriveAd reserve service control lookup reference occupied).run before) := by
  unfold afterOccupancy
  cases lookup.resume occupied with
  | fail error | div => exact safe_pure _ _
  | ok answer => cases answer with
    | Err previous => exact safe_pure _ _
    | Ok pending =>
      simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
      exact safe_bind _ _ _ (hashed pending) (fun _ => afterResult_safe p reserve service reserved control reference serviced _ before)
private theorem afterPin_safe (reserved : Safe p reserve) (hashed : ∀ pending, Safe p (deriveAd pending))
    (presented : ∀ keyId, Safe p (present keyId))
    (control : pqxdh.ServerState) (ready : ServerReady) (application : Slice U8)
    (serviced : ∀ initial, Safe p (service control initial ready.reference))
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : ServerState) :
    Safe p ((afterPin deriveAd reserve present service control ready application current).run before) := by
  cases current with
  | fail error | div => exact safe_pure _ _
  | ok current => cases current with
    | none => exact safe_pure _ _
    | some pin =>
      unfold afterPin
      dsimp only [StateT.run]
      cases beginning : peer.begin_completion_lookup control pin (RegistrationNativeSecretWordServerMaterial.token ready) application with
      | fail error | div => exact safe_pure _ _
      | ok answer => cases answer with
        | Err previous => exact safe_pure _ _
        | Ok lookup =>
          dsimp only
          cases requested : lookup.request with
          | fail error | div => exact safe_pure _ _
          | ok keyId =>
            dsimp only
            split
            · exact safe_bind _ _ _ (presented keyId) (fun _ => afterOccupancy_safe p deriveAd reserve service reserved hashed control lookup ready.reference _ serviced before)
            · exact safe_pure _ _
private theorem complete_safe (reserved : Safe p reserve) (hashed : ∀ pending, Safe p (deriveAd pending))
    (pinned : ∀ current, Safe p (pin current)) (presented : ∀ keyId, Safe p (present keyId))
    (ready : ServerReady) (application : Slice U8)
    (serviced : ∀ control initial, Safe p (service control initial ready.reference)) (before : ServerState) :
    Safe p ((complete deriveAd pin reserve present service ready application).run before) := by
  simp only [complete, StateT.run]
  exact safe_bind _ _ _ (pinned before.pin) (fun current => afterPin_safe p deriveAd reserve present service reserved hashed presented before.control ready application (serviced before.control) current before)
section Actual
variable {n : Nat} {Platform E Value : Type}
/-- Every material query uses exactly the descriptor owned by the actual moved token. -/
def DemandFrom (selected : Option ServerReady) : (RegistrationNativePlatformSecretWordBuild.Spec n).Domain → Prop
  | .inl message => ∃ ready, selected = some ready ∧ message = ready.reference
  | .inr _ => True
private theorem effects_safe (selected : Option ServerReady)
    (work : StateT (RegistrationNativePlatformBoundCompiler.PublicState Platform)
      (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) Value) :
    Safe (DemandFrom selected) (RegistrationNativePlatformSecretWordBuild.liftEffects work) := by
  intro before
  change (simulateQ RegistrationNativePlatformSecretWordBuild.embed (work.run before)).AllQueriesSatisfy (DemandFrom selected)
  induction work.run before using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformSecretWordBuild.embed]
    exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePeer : StateT Platform ProbComp Bool)
private theorem service_safe (ready : ServerReady) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Safe (DemandFrom (some ready))
      (RegistrationNativePlatformSecretWordBuild.service (n := n) source view failure allocation erased helper sign writer control initial ready.reference) := by
  intro before
  simp only [RegistrationNativePlatformSecretWordBuild.service, StateT.run_bind, StateT.run_lift,
    bind_pure_comp, bind_map_left]
  refine (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨⟨ready, rfl, rfl⟩, ?_⟩
  intro selected
  cases selected with
  | none => exact allQueriesSatisfy_pure _ _
  | some choice => exact effects_safe (some ready) _ before
/-- The literal corrected Build can demand only the descriptor of its own actual moved token. -/
theorem body_from (handle : Nat) (application : Option (Slice U8)) (before : ServerState)
    (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reservePeer
      handle application).run before).run previous)).AllQueriesSatisfy
      (DemandFrom (RegistrationNativeSecretWordServerMaterial.take handle before).1) := by
  simp only [RegistrationNativePlatformSecretWordBuild.body, build, StateT.run]
  rcases taken : RegistrationNativeSecretWordServerMaterial.take handle before with ⟨selected, current⟩
  cases selected with
  | none => exact allQueriesSatisfy_pure _ _
  | some ready => cases application with
    | none => exact allQueriesSatisfy_pure _ _
    | some application =>
      dsimp only
      refine complete_safe (DemandFrom (some ready))
        (fun pending => RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformServerRestrictedService.adHash pending))
        (fun pin => RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformServerRestrictedService.pin pin))
        (RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformBoundCompiler.liftPlatform
          (RegistrationNativePlatformEffectCompiler.compile reservePeer)))
        (fun keyId => RegistrationNativePlatformSecretWordBuild.liftEffects (RegistrationNativePlatformEffectCompiler.effect (.inr (.peerPresent keyId))))
        (RegistrationNativePlatformSecretWordBuild.service source view failure allocation erased helper sign writer)
        ?_ ?_ ?_ ?_ ready application ?_ current previous
      · exact effects_safe _ _
      · intro pending; exact effects_safe _ _
      · intro pin; exact effects_safe _ _
      · intro keyId; exact effects_safe _ _
      · exact service_safe source view failure allocation erased helper sign writer ready
/-- The material demand syntactically carries the opaque selected KEM word. -/
def IsAtomDemand : (RegistrationNativePlatformSecretWordBuild.Spec n).Domain → Prop
  | .inl message => message.kem = RegistrationNativeSecretWord.Word.atom
  | .inr _ => False
private instance atomDecidable : DecidablePred (IsAtomDemand (n := n)) := fun query => by
  cases query <;> dsimp only [IsAtomDemand] <;> infer_instance
omit primitive in
private theorem zero_of_noatom (work : OracleComp (RegistrationNativePlatformSecretWordBuild.Spec n) Value)
    (quiet : work.AllQueriesSatisfy (fun query => ¬ IsAtomDemand query)) :
    work.IsQueryBoundP IsAtomDemand 0 := by
  simpa only [not_not] using (isQueryBoundP_zero_iff work (fun query => ¬ IsAtomDemand query)).mpr quiet
omit primitive in
private theorem from_bound (work : OracleComp (RegistrationNativePlatformSecretWordBuild.Spec n) Value) (selected : Option ServerReady)
    (one : work.IsQueryBoundP RegistrationNativePlatformSecretWordCapsTransport.IsBuildDemand 1)
    (provenance : work.AllQueriesSatisfy (DemandFrom selected)) :
    work.IsQueryBoundP IsAtomDemand (RegistrationNativeSecretWordAtomSessionCredit.weight selected) := by
  cases selected with
  | none =>
    apply zero_of_noatom
    apply provenance.mono
    intro query allowed
    cases query with
    | inl message =>
      obtain ⟨ready, impossible, _same⟩ := allowed
      cases impossible
    | inr effect => exact id
  | some ready =>
    cases shape : ready.reference.kem with
    | atom =>
      simp only [RegistrationNativeSecretWordAtomSessionCredit.weight, shape]
      exact one.of_imp (fun query counted => by cases query <;> trivial)
    | literal value =>
      simp only [RegistrationNativeSecretWordAtomSessionCredit.weight, shape]
      apply zero_of_noatom
      apply provenance.mono
      intro query allowed
      cases query with
      | inl message =>
        obtain ⟨other, same, rfl⟩ := allowed
        cases Option.some.inj same
        simp only [IsAtomDemand, shape, reduceCtorEq, not_false_eq_true]
      | inr effect => exact id
/-- The actual Build has at most its moved token's atom-weight many opaque-atom demands, even on failed publication paths. -/
theorem body_atom_bound (handle : Nat) (application : Option (Slice U8)) (before : ServerState)
    (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((((RegistrationNativePlatformSecretWordBuild.body (n := n) source view failure allocation erased helper sign writer reservePeer
      handle application).run before).run previous)).IsQueryBoundP IsAtomDemand
      (RegistrationNativeSecretWordAtomSessionCredit.weight (RegistrationNativeSecretWordServerMaterial.take handle before).1) := by
  exact from_bound _ _
    (RegistrationNativePlatformSecretWordCapsTransport.body_bound source view failure allocation erased helper sign writer reservePeer handle application before previous)
    (body_from source view failure allocation erased helper sign writer reservePeer handle application before previous)
end Actual
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.DemandFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.DemandFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_from

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.IsAtomDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.IsAtomDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_atom_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_atom_bound
