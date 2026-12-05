-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBundlePhase
/-! Actual Server-side leaves retain the entire Beacon owner list, independently of their mutable provider, World, cache and platform effects. This operational projection includes phase and signing history; it is separate from the Server frontend image. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
def beaconsH (before : StateH n source P KemSK) :
    RegistrationNativeBeaconFrontend.State source := before.1.1.beacons

/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
theorem beacons_mask (before : StateH n source P KemSK) :
    beaconsH ((maskNativeH before.1.1, before.1.2), before.2) = beaconsH before := rfl

private theorem mapped_beacons {A Value : Type}
    {work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) A}
    {finish : A → Value × StateH n source P KemSK}
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support (finish <$> work))
    (preserves : ∀ actual, beaconsH (finish actual).2 = beaconsH before) :
    beaconsH result.2 = beaconsH before := by
  obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel finish work supported
  exact (congrArg (fun point => beaconsH point.2) same).trans (preserves actual)

/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
theorem primitive_beacons {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    beaconsH result.2 = beaconsH before := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨reached, _reachedSupport, rfl⟩ := supported
  rfl


/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
theorem world_beacons {Value : Type}
    (work : StateT (WorldH n) (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec)) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((worldWorkH work).run before)) :
    beaconsH result.2 = beaconsH before :=
  mapped_beacons before result
    (by simpa only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported)
    (fun _ => rfl)


/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
theorem provider_beacons {Value : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    beaconsH result.2 = beaconsH before :=
  mapped_beacons before result (by simpa only [providerWorkH, StateT.run] using supported) (fun _ => rfl)


/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
theorem platform_beacons {Value : Type} (work : StateT P ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) :
    beaconsH result.2 = beaconsH before :=
  mapped_beacons before result
    (by simpa only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported)
    (fun _ => rfl)


/-- The actual operation preserves the complete Beacon owner list while retaining every other reached state and outcome. -/
theorem finish_native_beacons {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), beaconsH actual.2 = beaconsH before)
    (supported : result ∈ support ((finishNativeH work).run before)) :
    beaconsH result.2 = beaconsH before := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact (beacons_mask actual.2).trans (frame actual member)

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Complete actual callback outcomes preserve the whole Beacon roster; local adaptive-program frames retain all other reached effects. -/
theorem kem_beacons (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge exposed query).run before)) :
    beaconsH result.2 = beaconsH before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_beacons _ before result supported
  · exact provider_beacons _ before result supported

/-- Complete actual callback outcomes preserve the whole Beacon roster; local adaptive-program frames retain all other reached effects. -/
theorem trusted_create_beacons (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((trustedCreateH setup checks representation created selected pairs publicKey challenge query).run before)) :
    beaconsH result.2 = beaconsH before := by
  rcases query with request | request | request | request
  · exact finish_native_beacons _ before result (fun actual member => world_beacons _ before actual member) supported
  · exact primitive_beacons setup checks representation created.seed request before result supported
  · cases request with
    | create => exact kem_beacons setup selected pairs publicKey challenge false (.inr (.inl .create)) before result supported
    | reveal handle => exact kem_beacons setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) before result supported
    | decapsulate key ciphertext =>
      exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  · exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- Complete actual callback outcomes preserve the whole Beacon roster; local adaptive-program frames retain all other reached effects. -/
theorem bundle_handler_beacons
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((bundleHandlerH setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    beaconsH result.2 = beaconsH before := by
  cases query with
  | inl request => exact trusted_create_beacons setup checks representation created selected pairs publicKey challenge request before result supported
  | inr request => exact platform_beacons (writer request) before result supported

/-- Complete actual callback outcomes preserve the whole Beacon roster; local adaptive-program frames retain all other reached effects. -/
theorem simulate_beacons {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      beaconsH actual.2 = beaconsH before)
    (work : OracleComp spec Value) (before : StateH n source P KemSK)
    (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    beaconsH result.2 = beaconsH before :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => beaconsH state = beaconsH before)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
/-- The original Server journal and callback effects retain the complete Beacon owner list on every supported result. -/
theorem server_request_beacons (request : RegistrationAgreementExecutor.Request)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((serverRequestH request).run before)) :
    beaconsH result.2 = beaconsH before := by
  rw [server_journal_run] at supported
  have same := OracleComp.eq_of_mem_support_pure _ supported
  exact (congrArg (fun point => beaconsH point.2) same).trans rfl

variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

/-- The original Server journal and callback effects retain the complete Beacon owner list on every supported result. -/
theorem server_kernel_beacons (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    beaconsH result.2 = beaconsH before := by
  cases query with
  | inl request =>
    cases request with
    | inl primitive => exact primitive_beacons cfg.setup cfg.checks cfg.representation cfg.created.seed primitive before result supported
    | inr kem => exact kem_beacons cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed (.inr kem) before result supported
  | inr request => exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The original Server journal and callback effects retain the complete Beacon owner list on every supported result. -/
theorem server_old_beacons (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    beaconsH result.2 = beaconsH before := by
  simp only [serverOldH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, member, finished⟩ := supported
  have priorImage := server_request_beacons query.1 before actual member
  have suffix := simulate_beacons
    (serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
    (fun request state after supported => server_kernel_beacons cfg exposed request state after supported)
    _ actual.2 result finished
  exact suffix.trans priorImage

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacons_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacons_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_beacons
