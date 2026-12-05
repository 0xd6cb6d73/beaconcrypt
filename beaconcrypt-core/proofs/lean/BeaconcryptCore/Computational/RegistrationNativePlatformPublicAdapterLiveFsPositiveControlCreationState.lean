-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRawCalls
/-! Actual constructor work retains the parsed-Accept counter and the private getter marker. Create may grow the real key pool; no pool, transcript, native effect or reached state is reset by these component frames. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual attempt ordinal and getter marker are separate from the ownership image and generated-key pool. -/
def creationView (state : StateH n source P KemSK) : Nat × Option PqxdhKemIndCca.MlKem768Ciphertext :=
  (state.1.1.parsedAccepts, state.1.2.1.2)

/-- The actual cold embedding copies its original attempt ordinal and starts with no getter marker. -/
theorem cold_creation_view (before : RegistrationNativeKemServerState.State n source × P) :
    creationView (cold (KemSK := KemSK) before) = (before.1.parsedAccepts, none) := rfl

private theorem provider_creation_view {A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (frame : ∀ state result, result ∈ support (work.run state) → result.2.2 = state.2)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    creationView result.2 = creationView before := by
  simp only [providerWorkH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  have phase := frame before.1.2.1 actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset coins _ member)
  exact Prod.ext rfl phase

private theorem pool_creation_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (query : PqxdhLiveKemBirth.Query) (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge false (.inr (.inl query))).run before)) :
    creationView result.2 = creationView before := by
  exact provider_creation_view _
    (RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl query)) (by intro impossible; exact impossible)) before result supported

private theorem mapped_creation_view {A B : Type} {work : OracleComp CellSpec A}
    {finish : A → B × StateH n source P KemSK}
    (before : StateH n source P KemSK) (result : B × StateH n source P KemSK)
    (supported : result ∈ support (finish <$> work))
    (preserves : ∀ actual, creationView (finish actual).2 = creationView before) :
    creationView result.2 = creationView before := by
  obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel finish work supported
  exact (congrArg (fun point => creationView point.2) same).trans (preserves actual)

/-- Ordinary native backend effects preserve the actual attempt ordinal and private getter marker. -/
theorem primitive_creation_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    creationView result.2 = creationView before := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

private theorem world_creation_view {A : Type}
    (work : StateT (WorldH n) (OracleComp CellSpec) A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((worldWorkH work).run before)) :
    creationView result.2 = creationView before :=
  mapped_creation_view before result
    (by simpa only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported) (fun _ => rfl)

private theorem platform_creation_view {A : Type} (work : StateT P ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) :
    creationView result.2 = creationView before :=
  mapped_creation_view before result
    (by simpa only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported) (fun _ => rfl)

private theorem finish_creation_view {A : Type} (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), creationView actual.2 = creationView before)
    (supported : result ∈ support ((finishNativeH work).run before)) :
    creationView result.2 = creationView before := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact frame actual member

private theorem simulate_creation_view {J A : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query state actual, actual ∈ support ((impl query).run state) → creationView actual.2 = creationView state)
    (work : OracleComp spec A) (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    creationView result.2 = creationView before :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl (fun state => creationView state = creationView before)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

variable {E I : Type} {base : OracleSpec I}
variable [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Every actual trusted constructor query preserves the attempt ordinal and getter marker, allowing its real provider-pool effects. -/
theorem trusted_creation_view (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge query).run before)) :
    creationView result.2 = creationView before := by
  rcases query with request | request | request | request
  · exact finish_creation_view _ before result (fun actual member => world_creation_view _ before actual member) supported
  · exact primitive_creation_view cfg.setup cfg.checks cfg.representation cfg.created.seed request before result supported
  · cases request with
    | create => exact pool_creation_view cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge .create before result supported
    | reveal handle => exact pool_creation_view cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge (.reveal handle) before result supported
    | decapsulate handle ciphertext =>
      exact congrArg (fun point => creationView point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  · exact congrArg (fun point => creationView point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The complete actual Create run preserves its incoming parsed-attempt ordinal and private getter marker. -/
theorem create_creation_view (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge edPin mlPin keyId).run before)) :
    creationView result.2 = creationView before := by
  simp only [createH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run] at supported
  simp only [RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact simulate_creation_view _ (trusted_creation_view cfg) _ ((maskNativeH before.1.1, before.1.2), before.2) actual member

private theorem bundle_handler_creation_view
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer query).run before)) :
    creationView result.2 = creationView before := by
  cases query with
  | inl request => exact trusted_creation_view cfg request before result supported
  | inr request => exact platform_creation_view (cfg.writer request) before result supported

/-- The complete actual Bundle run preserves the counter and getter marker at its actual fresh reached-state rejoin. -/
theorem bundle_creation_view (owner : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run before)) :
    creationView result.2 = creationView before := by
  simp only [bundleH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run] at supported
  simp only [RegistrationNativePlatformGenericBundle.evaluate, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact simulate_creation_view _ (bundle_handler_creation_view cfg) _
    ((maskNativeH before.1.1, before.1.2), before.2) actual member

/-- Interpreting any fixed cell World retains the same actual Create counter and getter marker. -/
theorem create_creation_view_simulated (impl : QueryImpl CellSpec ProbComp)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ impl ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge edPin mlPin keyId).run before))) :
    creationView result.2 = creationView before :=
  create_creation_view cfg edPin mlPin keyId before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported)

/-- Interpreting any fixed cell World retains the same actual Bundle counter and getter marker. -/
theorem bundle_creation_view_simulated (impl : QueryImpl CellSpec ProbComp)
    (owner : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ impl ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run before))) :
    creationView result.2 = creationView before :=
  bundle_creation_view cfg owner before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.creationView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.creationView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_creation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_creation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_creation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_creation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_creation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_creation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_creation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_creation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_creation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_creation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_creation_view_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_creation_view_simulated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_creation_view_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_creation_view_simulated
