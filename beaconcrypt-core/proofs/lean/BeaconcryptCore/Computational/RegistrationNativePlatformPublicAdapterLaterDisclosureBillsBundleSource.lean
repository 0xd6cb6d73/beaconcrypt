-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsTrusted
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublicationHashBounds
/-! The actual generic Init bundle counts its one transcript digest through the trusted source embedding and extracted stateful writer. Attached Ed signatures are pure and the writer occupies its external branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I E KemSK X : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Exactly actual trusted World hashes in the joint Init frontend and mutable writer source language. -/
def BundleHash : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain → Prop
  | .inl query => TrustedHash (KemSK := KemSK) query
  | .inr _ => False

/-- The joint bundle source hash tag is decidable from its public request constructor. -/
instance bundleHashDecidable : DecidablePred (BundleHash (E := E) (n := n) (KemSK := KemSK)) := fun query => by
  cases query with
  | inl query => exact trustedHashDecidable (KemSK := KemSK) query
  | inr query => simp only [BundleHash]; infer_instance

private theorem bundle_lift_hash (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State X)
    (cap : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (bounded : ((work.run owners).run environment).IsQueryBoundP (TrustedHash (KemSK := KemSK)) cap) :
    (((RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E)) work).run
      owners).run environment).IsQueryBoundP (BundleHash (E := E) (KemSK := KemSK)) cap := by
  apply bounded.simulateQ_of_step
  · intro query counted
    simp only [RegistrationNativePlatformGenericBundle.trustedLift, isQueryBoundP_query_iff, BundleHash]
    exact fun _ => Nat.le_refl 1
  · intro query uncounted
    simp only [RegistrationNativePlatformGenericBundle.trustedLift, isQueryBoundP_query_iff, BundleHash]
    exact fun counted => False.elim (uncounted counted)

private theorem outgoing_source_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : RegistrationBeaconInitExecutor.Spec.Domain) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner query).run owners).run environment).IsQueryBoundP
      (TrustedHash (KemSK := KemSK))
      (if RegistrationNativePlatformBeaconPublicationHashBounds.IsHash (E := E) (.inl query) then 1 else 0) := by
  cases query with
  | inl signing => cases signing with
    | hash request =>
      simp only [RegistrationNativeBeaconFrontend.outgoing, RegistrationNativeBeaconFrontend.hash,
        RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, StateT.run_map,
        Functor.map_map, isQueryBoundP_map_iff, isQueryBoundP_query_iff, TrustedHash, Hash,
        RegistrationNativePlatformBeaconPublicationHashBounds.IsHash, ite_true]
      exact fun _ => Nat.le_refl 1
    | sign request payload digest =>
      simp only [RegistrationNativeBeaconFrontend.outgoing, StateT.run_pure]
      trivial
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · simp only [RegistrationNativeBeaconFrontend.logEd, StateT.run_bind, StateT.run_modify,
        StateT.run_pure, pure_bind]
      trivial
    · trivial

private noncomputable def publicationImpl (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) :
    QueryImpl (RegistrationNativePlatformWriter.Spec E)
      (RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)))
  | .inl query => RegistrationNativePlatformGenericBundle.liftLegacy
      (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
      (RegistrationNativeBeaconFrontend.outgoing setup source index owner query)
  | .inr query => StateT.lift (StateT.lift
      ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inr query)))

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (state : S) :
    (work >>= next) state = work state >>= fun result => next result.1 result.2 := rfl
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (state : S) :
    (pure value : StateT S m A) state = pure (value, state) := rfl
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] (work : m A) (state : S) :
    (StateT.lift work : StateT S m A) state = work >>= fun value => pure (value, state) := rfl

private theorem writer_simulate (work : OracleComp (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) X) :
    simulateQ (fun query => (StateT.lift (StateT.lift
        ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inr query))) :
      RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) _)) work =
      StateT.lift (StateT.lift (simulateQ RegistrationNativePlatformGenericBundle.writerLift work)) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    funext owners environment
    simp only [bind_apply, lift_apply, pure_apply, bind_assoc, pure_bind,
      RegistrationNativePlatformGenericBundle.writerLift]
    rfl


private theorem publication_source_eq (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    simulateQ (publicationImpl (E := E) (n := n) setup index owner)
      (RegistrationNativePlatformWriter.begin E control inputs coins pin) =
      RegistrationNativePlatformBeaconPublication.begin
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy
          (RegistrationNativePlatformGenericBundle.trustedLift (E := E))
          (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
        (RegistrationNativePlatformGenericBundle.encoder E) control inputs coins pin := by
  rw [RegistrationNativePlatformWriter.begin_interpret]
  congr 1
  funext view
  simp only [publicationImpl]
  exact writer_simulate _

private theorem publication_step_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : (RegistrationNativePlatformWriter.Spec E).Domain) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    ((((publicationImpl (E := E) (n := n) setup index owner query).run owners).run environment)).IsQueryBoundP
      (BundleHash (E := E) (KemSK := KemSK))
      (if RegistrationNativePlatformBeaconPublicationHashBounds.IsHash (E := E) query then 1 else 0) := by
  cases query with
  | inl query =>
    exact bundle_lift_hash _ _ owners environment
      (outgoing_source_hash (E := E) setup index owner query owners environment)
  | inr query =>
    simp [publicationImpl, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map,
      BundleHash, RegistrationNativePlatformBeaconPublicationHashBounds.IsHash]

/-- The literal effectful Init publication retains its one digest through attached signing and the actual mutable writer, from arbitrary incoming owner/environment states. -/
theorem bundle_publication_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformBeaconPublication.begin
      (fun query => RegistrationNativePlatformGenericBundle.liftLegacy
        (RegistrationNativePlatformGenericBundle.trustedLift (E := E) (n := n))
        (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
      (RegistrationNativePlatformGenericBundle.encoder E) control inputs coins pin).run owners).run environment).IsQueryBoundP
        (BundleHash (E := E) (KemSK := KemSK)) 1 := by
  let impl := (publicationImpl (E := E) (n := n) setup index owner).flattenStateT
  have bounded := (RegistrationNativePlatformBeaconPublicationHashBounds.begin_bound (E := E) control inputs coins pin).simulateQ_run_of_step
    (impl := impl) (q := BundleHash (E := E) (n := n) (KemSK := KemSK))
    (fun query counted state => by
      simpa only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
        isQueryBoundP_map_iff, counted, ite_true] using publication_step_hash (E := E) (n := n) setup index owner query state.1 state.2)
    (fun query uncounted state => by
      simpa only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
        isQueryBoundP_map_iff, uncounted, ite_false] using publication_step_hash (E := E) (n := n) setup index owner query state.1 state.2)
    (owners, environment)
  dsimp only [impl] at bounded
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  rw [publication_source_eq] at bounded
  exact bounded

private theorem sample_frontend_hash (work : ProbComp X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) work).run owners).run environment).IsQueryBoundP
      (TrustedHash (KemSK := KemSK)) 0 := by
  let impl : QueryImpl unifSpec (RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State) :=
    fun query => RegistrationNativeBeaconFrontend.effect (.inl query)
  have bounded := (isQueryBoundP_false work 0).simulateQ_run_of_step (impl := impl.flattenStateT)
    (q := TrustedHash (n := n) (KemSK := KemSK)) (fun _ impossible _ => impossible.elim)
    (fun query _ state => by
      simp [impl, QueryImpl.flattenStateT, RegistrationNativeBeaconFrontend.effect, StateT.run_lift,
        StateT.run_map, bind_pure_comp, Functor.map_map, TrustedHash, Hash]) (owners, environment)
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  exact bounded

private theorem bundle_bind_hash {Y : Type}
    (work : RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) X)
    (next : X → RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) Y) (firstCap secondCap : Nat)
    (first : ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (BundleHash (E := E) (KemSK := KemSK)) firstCap)
    (second : ∀ value owners environment, (((next value).run owners).run environment).IsQueryBoundP (BundleHash (E := E) (KemSK := KemSK)) secondCap)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((work >>= next).run owners).run environment).IsQueryBoundP (BundleHash (E := E) (KemSK := KemSK)) (firstCap + secondCap) := by
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (first owners environment)
  rintro result _
  exact second result.1.1 result.1.2 result.2

private noncomputable def bundle_result (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8)) →
      RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State
        (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) (RustM (Option (alloc.vec.Vec U8)))
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
      RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
      let _ ← RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
      pure (.ok (some finished.encoded))

private theorem bundle_result_hash (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (published : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8)))
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((bundle_result (E := E) (n := n) (KemSK := KemSK) index owner oneTime published).run owners).run environment).IsQueryBoundP
      (BundleHash (E := E) (KemSK := KemSK)) 0 := by
  cases published with
  | fail error | div => trivial
  | ok result => cases result with
    | Err error => trivial
    | Ok finished =>
      unfold bundle_result
      refine bundle_bind_hash _ _ 0 0 ?_ ?_ owners environment
      · intro owners environment
        refine bundle_lift_hash _ 0 owners environment ?_
        simp [RegistrationNativeBeaconFrontend.updatePhase]
      · intro _ owners environment
        simp only [bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff]
        refine bundle_lift_hash _ 0 owners environment ?_
        simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp,
          StateT.run_map, Functor.map_map, TrustedHash, Hash]

attribute [local irreducible] RegistrationNativePlatformBeaconPublication.begin RegistrationNativeBeaconFrontend.outgoing

/-- The complete actual generic source Init bundle has at most one shared hash, including missing owners, reused phases, optional one-time coins and every attached-signature/writer failure. -/
theorem bundle_source_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformGenericBundle.program (n := n) E setup source index).run owners).run environment).IsQueryBoundP
      (BundleHash (E := E) (n := n) (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => trivial
  | some owner =>
    simp only
    cases phase : owner.phase with
    | fresh =>
      simp only
      refine bundle_bind_hash (E := E) (n := n) (KemSK := KemSK) _ _ 0 1 ?_ ?_ owners environment
      · intro owners environment
        exact bundle_lift_hash _ 0 owners environment (sample_frontend_hash _ owners environment)
      · intro oneTime owners environment
        refine bundle_bind_hash _ _ 1 0 ?_ ?_ owners environment
        · exact bundle_publication_hash setup index owner _ _ _ _
        · intro published owners environment
          cases published with
          | fail error | div => trivial
          | ok result => cases result with
            | Err error => trivial
            | Ok finished =>
              exact bundle_result_hash (E := E) (n := n) (KemSK := KemSK)
                index owner oneTime (.ok (.Ok finished)) owners environment
    | freshWithCoins oneTime =>
      simp only
      refine bundle_bind_hash (E := E) (n := n) (KemSK := KemSK) _ _ 1 0 ?_ ?_ owners environment
      · exact bundle_publication_hash setup index owner _ _ _ _
      · intro published owners environment
        cases published with
        | fail error | div => trivial
        | ok result => cases result with
          | Err error => trivial
          | Ok finished =>
            exact bundle_result_hash (E := E) (n := n) (KemSK := KemSK)
              index owner oneTime (.ok (.Ok finished)) owners environment
    | initSent pending oneTime | established completed | aborted aborted => trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.BundleHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.BundleHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundleHashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundleHashDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_publication_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_publication_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_source_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bundle_source_hash
