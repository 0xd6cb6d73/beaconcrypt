-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsCreation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBundleFrame

/-! Bundle keeps the original trusted callbacks, stateful writer, owner signing history and literal public hash. Only its World hash requests consume a CTX class. Writer and coin computations retain their original effects and complete states while adding no CTX resource. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E A : Type} {base : OracleSpec I}

/-- The original Bundle language adds writer queries to the same literal trusted-hash category. -/
def bundleHash : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain → Prop
  | .inl query => creationHash (n := n) (KemSK := KemSK) query
  | .inr _ => False

instance bundleHashDecidable : DecidablePred (bundleHash (E := E) (n := n) (KemSK := KemSK)) := fun query => by
  cases query <;> dsimp only [bundleHash] <;> infer_instance

section Configured
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every actual Bundle callback supplies its complete-state cost, including the stateful writer on its actual reached platform. -/
theorem bundle_query_class (kind : QueryClass)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) (before : State n source P KemSK) :
    ((Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before).IsQueryBoundP
      (servicePredicate kind) (if bundleHash (E := E) (n := n) (KemSK := KemSK) query then (match kind with | .hash => 1 | _ => 0) else 0) := by
  cases query with
  | inl query => exact constructor_query_class setup checks representation created selected pairs publicKey challenge kind query before
  | inr query => simpa only [Component.BeaconBundle.handler, bundleHash, ite_false] using
      platform_class_bound kind (writer query) before

/-- Arbitrary adaptive Bundle work composes its original hash syntax cap with internally closed callback facts. -/
theorem bundle_adaptive_class (kind : QueryClass)
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A) (count : Nat)
    (bounded : work.IsQueryBoundP (bundleHash (E := E) (n := n) (KemSK := KemSK)) count) (before : State n source P KemSK) :
    ((simulateQ (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer) work).run before).IsQueryBoundP
      (servicePredicate kind) (count * (match kind with | .hash => 1 | _ => 0)) :=
  state_class_bound (bundleHash (E := E) (n := n) (KemSK := KemSK)) (servicePredicate kind)
    (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer) work count _ bounded
    (bundle_query_class setup checks representation created selected pairs publicKey challenge writer kind) before
end Configured

/-- Every source writer program retains all original outcomes and adds no trusted hash request. -/
theorem bundle_writer_source_class {X : Type}
    (work : OracleComp (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) X) :
    (simulateQ (RegistrationNativePlatformGenericBundle.writerLift (n := n) (KemSK := KemSK)) work).IsQueryBoundP
      (bundleHash (E := E) (n := n) (KemSK := KemSK)) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) (bundleHash (E := E) (n := n) (KemSK := KemSK)) work 0
    (isQueryBoundP_false work 0)
  intro query
  simp [RegistrationNativePlatformGenericBundle.writerLift, isQueryBoundP_query_iff, bundleHash]

/-- Original Bundle coin draws keep their exact source query tree without a trusted hash request. -/
theorem bundle_coins_source_class {X : Type} (work : ProbComp X) :
    OracleComp.IsQueryBoundP (spec := RegistrationNativePlatformGenericBundle.Spec E n KemSK)
      (simulateQ (fun query => ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inl (.inl (.inl query))) :
        OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) _)) work)
      (bundleHash (E := E) (n := n) (KemSK := KemSK)) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) (bundleHash (E := E) (n := n) (KemSK := KemSK)) work 0
    (isQueryBoundP_false work 0)
  intro query
  simp [isQueryBoundP_query_iff, bundleHash, creationHash, worldHash]

/-- Actual outgoing hashes are literal source hash requests; pure signing and chronological owner-history updates add none. -/
theorem bundle_outgoing_source_class (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    ((Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner query).run owners).IsQueryBoundP
      (bundleHash (E := E) (n := n) (KemSK := KemSK))
      (match query with | .inl (.hash _) => 1 | _ => 0) := by
  rcases query with (query | query) | request
  · simp only [Component.BeaconBundle.outgoing, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_query_iff]
    intro _counted
    exact Nat.zero_lt_succ 0
  · simp only [Component.BeaconBundle.outgoing, StateT.run_pure]
    exact isQueryBoundP_pure _ _ _
  · classical
    by_cases same : request.public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys owner.identitySeed).ed25519
    · simp only [Component.BeaconBundle.outgoing, same, ite_true, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact isQueryBoundP_pure _ _ _
    · simp only [Component.BeaconBundle.outgoing, same, ite_false, StateT.run_pure]
      exact isQueryBoundP_pure _ _ _

/-- The original encoded Init writer has no trusted hash request, retaining every writer/Rust result and owner state. -/
theorem bundle_encoder_source_class (view : registration.InitView)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    ((Component.BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK) view).run owners).IsQueryBoundP
      (bundleHash (E := E) (n := n) (KemSK := KemSK)) 0 := by
  simpa only [Component.BeaconBundle.encoder, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff] using
    bundle_writer_source_class (n := n) (KemSK := KemSK)
      (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestExtraction.encodeInit
        (E := E) (m := BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Program E)
        (RegistrationNativePlatformWriter.initPacket view)).run

section Publication
variable {κ Store Encoded : Type} {spec : OracleSpec κ}

private theorem publication_continue_class (predicate : spec.Domain → Prop) [DecidablePred predicate]
    {Input : Type} (action : RustM Input)
    (next : Input → StateT Store (OracleComp spec) (RustM (RegistrationBeaconInitExecutor.Result Encoded))) (count : Nat)
    (bounded : ∀ value before, ((next value).run before).IsQueryBoundP predicate count) (before : Store) :
    ((RegistrationNativePlatformBeaconPublication.continueWith action next).run before).IsQueryBoundP predicate count := by
  cases action with
  | ok value => exact bounded value before
  | fail error => exact isQueryBoundP_pure predicate _ _
  | div => exact isQueryBoundP_pure predicate _ _

private theorem publication_ready_class (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (encode : registration.InitView → StateT Store (OracleComp spec) (RustM (core.option.Option Encoded)))
    (encoderBound : ∀ view before, ((encode view).run before).IsQueryBoundP predicate 0)
    (pending : registration.BeaconInitReady) (before : Store) :
    ((RegistrationNativePlatformBeaconPublication.ready encode pending).run before).IsQueryBoundP predicate 0 := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply publication_continue_class predicate
  intro view state
  simp only [StateT.run_bind]
  exact isQueryBoundP_bind (encoderBound view state) (fun _ _ => isQueryBoundP_pure predicate _ 0)

private theorem publication_hash_class (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (impl : QueryImpl RegistrationBeaconInitExecutor.Spec (StateT Store (OracleComp spec)))
    (encode : registration.InitView → StateT Store (OracleComp spec) (RustM (core.option.Option Encoded)))
    (hashBound : ∀ request before, ((impl (.inl (.hash request))).run before).IsQueryBoundP predicate 1)
    (encoderBound : ∀ view before, ((encode view).run before).IsQueryBoundP predicate 0)
    (pending : registration.BeaconInitHash) (before : Store) :
    ((RegistrationNativePlatformBeaconPublication.fromHash impl encode pending).run before).IsQueryBoundP predicate 1 := by
  unfold RegistrationNativePlatformBeaconPublication.fromHash
  apply publication_continue_class predicate
  intro request state
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 1) (m := 0) (hashBound request state) ?_
  intro reached _supported
  apply publication_continue_class predicate
  intro effect current
  cases effect <;> first
    | exact isQueryBoundP_pure predicate _ _
    | exact publication_ready_class predicate encode encoderBound _ _

private theorem publication_ed_class (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (impl : QueryImpl RegistrationBeaconInitExecutor.Spec (StateT Store (OracleComp spec)))
    (encode : registration.InitView → StateT Store (OracleComp spec) (RustM (core.option.Option Encoded)))
    (hashBound : ∀ request before, ((impl (.inl (.hash request))).run before).IsQueryBoundP predicate 1)
    (edBound : ∀ request before, ((impl (.inr request)).run before).IsQueryBoundP predicate 0)
    (encoderBound : ∀ view before, ((encode view).run before).IsQueryBoundP predicate 0)
    (pending : registration.BeaconEd25519Signing) (before : Store) :
    ((RegistrationNativePlatformBeaconPublication.fromEd impl encode pending).run before).IsQueryBoundP predicate 1 := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd]
  apply publication_continue_class predicate
  intro request state
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 0) (m := 1) (edBound request state) ?_
  intro reached _supported
  cases resumed : pending.resume reached.1 with
  | fail error => exact isQueryBoundP_pure predicate _ _
  | div => exact isQueryBoundP_pure predicate _ _
  | ok effect =>
    cases effect <;> first
      | exact isQueryBoundP_pure predicate _ _
      | exact publication_hash_class predicate impl encode hashBound encoderBound _ _
      | exact publication_ed_class predicate impl encode hashBound edBound encoderBound _ _
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank _ _ _ (by assumption)

/-- The original publication controller enters at most one hash. Its finite signing progress, encoding and every Rust/Result refusal are internal; callback bounds are local composition inputs. -/
theorem beacon_publication_class {κ Store Encoded : Type} {spec : OracleSpec κ}
    (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (impl : QueryImpl RegistrationBeaconInitExecutor.Spec (StateT Store (OracleComp spec)))
    (encode : registration.InitView → StateT Store (OracleComp spec) (RustM (core.option.Option Encoded)))
    (hashBound : ∀ request before, ((impl (.inl (.hash request))).run before).IsQueryBoundP predicate 1)
    (edBound : ∀ request before, ((impl (.inr request)).run before).IsQueryBoundP predicate 0)
    (encoderBound : ∀ view before, ((encode view).run before).IsQueryBoundP predicate 0)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) (before : Store) :
    ((RegistrationNativePlatformBeaconPublication.begin impl encode control inputs coins pin).run before).IsQueryBoundP predicate 1 := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply publication_continue_class predicate
  intro effect current
  cases effect <;> first
    | exact isQueryBoundP_pure predicate _ _
    | exact publication_ed_class predicate impl encode hashBound edBound encoderBound _ _
end Publication

/-- Actual Bundle publication supplies all hash/sign/writer bounds internally and retains the complete owner state on every result. -/
theorem bundle_publication_source_class (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (control : pqxdh.BeaconFresh)
    (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    ((RegistrationNativePlatformBeaconPublication.begin
      (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
      (Component.BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK))
      control inputs coins pin).run owners).IsQueryBoundP (bundleHash (E := E) (n := n) (KemSK := KemSK)) 1 := by
  apply beacon_publication_class
  · intro request before
    exact bundle_outgoing_source_class setup index owner (.inl (.hash request)) before
  · intro request before
    exact bundle_outgoing_source_class setup index owner (.inr request) before
  · exact bundle_encoder_source_class

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundleHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundleHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundleHashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundleHashDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_query_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_query_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_adaptive_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_adaptive_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_writer_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_writer_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_coins_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_coins_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_outgoing_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_outgoing_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_encoder_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_encoder_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_publication_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_publication_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_publication_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_publication_source_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_query_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.constructor_query_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_publication_class includes [
  BeaconcryptCore.Computational.RegistrationBeaconInitExecutor.ed_rank]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_publication_source_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_outgoing_source_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_encoder_source_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.beacon_publication_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_encoder_source_class includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_writer_source_class]
