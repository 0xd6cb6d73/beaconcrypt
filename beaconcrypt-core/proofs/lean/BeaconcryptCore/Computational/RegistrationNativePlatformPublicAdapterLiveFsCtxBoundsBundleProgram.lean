-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBundle

/-! The actual Bundle controller preserves every owner lookup, original scalar draw, publication result and successful phase advance. The final owner commit uses the complete freshly reached Word. Its one hash allowance and absence of sealing are derived internally. -/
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

/-- Original scalar sampling retains the complete owner state and adds no source hash request. -/
theorem bundle_sample_source_class (work : ProbComp A) (owners : RegistrationNativeBeaconFrontend.State source) :
    OracleComp.IsQueryBoundP (spec := RegistrationNativePlatformGenericBundle.Spec E n KemSK)
      ((simulateQ (fun query => StateT.lift (((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
      (.inl (.inl (.inl query)))) : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) _)) work).run owners)
      (bundleHash (E := E) (n := n) (KemSK := KemSK)) 0 := by
  apply state_class_bound (fun _ => False) (bundleHash (E := E) (n := n) (KemSK := KemSK)) _ work 0 0
    (isQueryBoundP_false work 0)
  intro query current
  simp only [StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff,
    bundleHash, creationHash, worldHash, ite_false]
  intro impossible
  cases impossible

/-- The literal owner-only Bundle program enters at most one hash on every lifecycle, sample and Rust result. -/
theorem bundle_program_source_class (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    ((Component.BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners).IsQueryBoundP
      (bundleHash (E := E) (n := n) (KemSK := KemSK)) 1 := by
  unfold Component.BeaconBundle.program
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => exact isQueryBoundP_pure _ _ _
  | some owner =>
    dsimp only
    have publishedBound (oneTime : PqxdhJointGapDh.ScalarBytes) (current : RegistrationNativeBeaconFrontend.State source) :
        ((do
          let published ← RegistrationNativePlatformBeaconPublication.begin
            (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
            (Component.BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK))
            ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
            ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
          match published with
          | .fail error => pure (.fail error)
          | .div => pure .div
          | .ok (.Err _) => pure (.ok none)
          | .ok (.Ok finished) => do
            modify fun current => match current[index]? with
              | none => current
              | some present => current.set index {present with phase := .initSent finished.pending oneTime}
            let _ ← StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
              (.inl (.inl (.inr (.advanceOwner owner.worldOwner .initSent)))))
            pure (.ok (some finished.encoded)) :
          StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
            (RustM (Option (alloc.vec.Vec U8)))).run current).IsQueryBoundP
          (bundleHash (E := E) (n := n) (KemSK := KemSK)) 1 := by
      simp only [StateT.run_bind]
      refine isQueryBoundP_bind (n := 1) (m := 0)
        (bundle_publication_source_class setup index owner _ _ _ _ current) ?_
      intro published _supported
      cases published.1 with
      | fail error => exact isQueryBoundP_pure _ _ _
      | div => exact isQueryBoundP_pure _ _ _
      | ok outcome =>
        cases outcome with
        | Err error => exact isQueryBoundP_pure _ _ _
        | Ok finished =>
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, bind_pure_comp, StateT.run_map,
            StateT.run_lift, isQueryBoundP_map_iff, isQueryBoundP_query_iff, bundleHash, creationHash, worldHash]
          intro impossible
          cases impossible
    cases lifecycle : owner.phase with
    | fresh =>
      dsimp only
      simp only [StateT.run_bind]
      refine isQueryBoundP_bind (n := 0) (m := 1) ?_ ?_
      · convert bundle_sample_source_class (n := n) (E := E) (KemSK := KemSK) PqxdhJointGapDh.sampleScalar owners using 1
        rfl
      · intro sampled _supported
        convert publishedBound sampled.1 sampled.2 using 1
        rfl
    | freshWithCoins scalar =>
      convert publishedBound scalar owners using 1
      rfl
    | initSent pending scalar => exact isQueryBoundP_pure _ _ _
    | established completed => exact isQueryBoundP_pure _ _ _
    | aborted control => exact isQueryBoundP_pure _ _ _

section Configured
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual callbacks internally transport the literal complete Bundle program to its all-state CTX class bound. -/
theorem bundle_program_class (kind : QueryClass) (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) :
    ((simulateQ (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
      ((Component.BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners)).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  convert bundle_adaptive_class setup checks representation created selected pairs publicKey challenge writer kind _ 1
      (bundle_program_source_class setup index owners) before using 1
  cases kind <;> rfl

/-- Actual public Bundle commits owners only over the freshly reached complete Word; Get/Put masks add no query. -/
theorem bundle_class (kind : QueryClass) (index : Nat) (before : State n source P KemSK) :
    ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  unfold Component.BeaconBundle.bundle
  simp only [StateT.run_bind, get_native_run, pure_bind]
  refine isQueryBoundP_bind (n := (match kind with | .hash => 1 | _ => 0)) (m := 0)
    (bundle_program_class setup checks representation created selected pairs publicKey challenge writer kind index _ _) ?_
  intro actual _supported
  simp only [pure_bind, put_native_run, StateT.run_pure]
  exact isQueryBoundP_pure _ _ _

/-- Public Bundle enters no selected encryption plaintext, for any maximum. -/
theorem bundle_fits (maximum : Nat) (index : Nat) (before : State n source P KemSK) :
    ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) :=
  no_seals_plaintext_fits _ maximum
    (bundle_class setup checks representation created selected pairs publicKey challenge writer .seal index before)
end Configured
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_sample_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_sample_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_program_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_program_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_program_source_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_sample_source_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_publication_source_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_program_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits]
