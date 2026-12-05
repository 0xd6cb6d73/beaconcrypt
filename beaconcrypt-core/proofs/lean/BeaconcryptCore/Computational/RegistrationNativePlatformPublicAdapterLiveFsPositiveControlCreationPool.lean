-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCreationState
/-! Actual constructor KEM birth returns its original next private handle and appends the exact reserved pair once. Actual Bundle preserves that complete provider by its internal World/writer certificate. Native effects, the provider transcript and marker, historical receipts and root cache remain in their actual complete state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
/-- The complete actual private KEM state includes both its real pool/transcript and getter marker. -/
def providerView (state : StateH n source P KemSK) : RegistrationNativeSecretWordKemProvider.State KemSK := state.1.2.1

/-- Fresh owner/environment rejoin copies the provider from the actual reached Word state. -/
theorem provider_rejoin_view (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (reached : StateH n source P KemSK) :
    providerView (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH owners env reached) =
      providerView reached := rfl

private theorem world_provider_view {A : Type}
    (work : StateT (WorldH n) (OracleComp CellSpec) A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((worldWorkH work).run before)) :
    providerView result.2 = providerView before := by
  simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

private theorem platform_provider_view {A : Type} (work : StateT P ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) :
    providerView result.2 = providerView before := by
  simp only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

private theorem finish_provider_view {A : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), providerView actual.2 = providerView before)
    (supported : result ∈ support ((finishNativeH work).run before)) :
    providerView result.2 = providerView before := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact frame actual member

private theorem restricted_provider_view {J A : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (allowed : J → Prop)
    (frame : ∀ query, allowed query → ∀ state actual, actual ∈ support ((impl query).run state) →
      providerView actual.2 = providerView state)
    (work : OracleComp spec A) (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (safe : work.AllQueriesSatisfy allowed)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    providerView result.2 = providerView before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, first, later⟩ := supported
    exact (ih actual.1 actual.2 (safe.2 actual.1) later).trans (frame query safe.1 before actual first)

variable [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Reserved actual KEM creation keeps the complete reached Native state and appends its own pair and typed receipt once. -/
theorem trusted_reserved_birth_run (before : StateH n source P KemSK)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (available : cfg.pairs[before.1.2.1.1.keys.length]? = some pair) :
    (trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      (.inr (.inr (.inl .create)))).run before =
      pure ((before.1.2.1.1.keys.length, pair.1),
        ((before.1.1, (((RegistrationNativeSecretWordKemPool.created before.1.2.1.1 pair).2,
          before.1.2.1.2), before.1.2.2)), before.2)) := by
  change (fun result => (result.1, ((before.1.1, (result.2, before.1.2.2)), before.2))) <$>
    simulateQ coins ((RegistrationNativeSecretWordKemEarly.early cfg.setup.baseImpl cfg.setup.kem cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge (.inr (.inl .create))).run before.1.2.1) = _
  rw [RegistrationNativeSecretWordKemEarlyKeys.create_reserved cfg.setup.baseImpl cfg.setup.kem cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge before.1.2.1 pair available, simulateQ_pure, map_pure]
  rfl

/-- Actual trusted World callbacks retain the complete provider while keeping all genuine native and World effects. -/
theorem trusted_world_provider_view (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge (.inl query)).run before)) :
    providerView result.2 = providerView before :=
  finish_provider_view _ before result (fun actual member => world_provider_view _ before actual member) supported

/-- Both original identity/scalar sampler programs preserve the complete provider through their actual stateful coin callbacks. -/
theorem trusted_sample_provider_view {A : Type} (work : ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ (fun coin => trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge (.inl (.inl coin))) work).run before)) :
    providerView result.2 = providerView before :=
  OracleComp.simulateQ_run_preserves_inv_of_query _ (fun state => providerView state = providerView before)
    (fun coin state prior actual member => (trusted_world_provider_view cfg (.inl coin) state actual member).trans prior)
    work before rfl result supported

/-- Actual control Create returns the original reserved handle/key and commits its exact owner and private-pool append. -/
theorem create_reserved_fields
    (cfg : Runtime n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit E base)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (available : cfg.pairs[before.1.2.1.1.keys.length]? = some pair)
    (result : RustM (Option Nat) × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (supported : result ∈ support ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge edPin mlPin keyId).run before)) :
    result.1 = .ok (some before.1.1.beacons.length) ∧
      (∃ identity scalar worldOwner, result.2.1.1.beacons = before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner
        cfg.setup RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source ⟨⟨edPin, keyId⟩, mlPin⟩
        identity scalar (before.1.2.1.1.keys.length, pair.1) worldOwner]) ∧
      providerView result.2 = ((RegistrationNativeSecretWordKemPool.created before.1.2.1.1 pair).2, before.1.2.1.2) := by
  rw [control_create_run cfg] at supported
  simp only [StateT.run_bind, support_map, Set.mem_image, mem_support_bind_iff] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  obtain ⟨⟨identity, seedAfter⟩, seeded, ⟨scalar, scalarAfter⟩, sampled, ⟨born, bornAfter⟩, generated,
    ⟨worldOwner, reached⟩, allocated, returned⟩ := member
  have seedFrame := trusted_sample_provider_view cfg PqxdhJointIdentity.sampleSeed
    ((maskNativeH before.1.1, before.1.2), before.2) (identity, seedAfter) seeded
  have scalarFrame := trusted_sample_provider_view cfg PqxdhJointGapDh.sampleScalar seedAfter (scalar, scalarAfter) sampled
  have providerBefore : providerView scalarAfter = providerView before := scalarFrame.trans seedFrame
  have availableNow : cfg.pairs[scalarAfter.1.2.1.1.keys.length]? = some pair := by
    change cfg.pairs[(providerView scalarAfter).1.keys.length]? = some pair
    rw [providerBefore]
    exact available
  change (born, bornAfter) ∈ support ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge (.inr (.inr (.inl .create)))).run scalarAfter) at generated
  rw [trusted_reserved_birth_run cfg scalarAfter pair availableNow] at generated
  have generatedEq := OracleComp.eq_of_mem_support_pure _ generated
  simp only [StateT.run_pure, mem_support_pure_iff] at returned
  subst actual
  have keyLength := congrArg (fun provider : RegistrationNativeSecretWordKemProvider.State Unit => provider.1.keys.length) providerBefore
  have bornReply : born = (before.1.2.1.1.keys.length, pair.1) :=
    (congrArg Prod.fst generatedEq).trans (Prod.ext keyLength rfl)
  have bornProvider : providerView bornAfter =
      ((RegistrationNativeSecretWordKemPool.created before.1.2.1.1 pair).2, before.1.2.1.2) := by
    have intermediate := congrArg (fun result => providerView result.2) generatedEq
    change providerView bornAfter =
      ((RegistrationNativeSecretWordKemPool.created (providerView scalarAfter).1 pair).2, (providerView scalarAfter).2) at intermediate
    rw [providerBefore] at intermediate
    exact intermediate
  change (worldOwner, reached) ∈ support ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge (.inl (.inr (.appendOwner keyId edPin .fresh)))).run bornAfter) at allocated
  have ownerFrame := trusted_world_provider_view cfg (.inr (.appendOwner keyId edPin .fresh))
    bornAfter (worldOwner, reached) allocated
  refine ⟨rfl, ⟨identity, scalar, worldOwner, ?_⟩, ownerFrame.trans bornProvider⟩
  exact congrArg (fun born => before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner cfg.setup
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source ⟨⟨edPin, keyId⟩, mlPin⟩ identity scalar born worldOwner]) bornReply

private theorem bundle_allowed_provider_view (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed query)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer query).run before)) :
    providerView result.2 = providerView before := by
  rcases query with (world | other) | writer
  · exact trusted_world_provider_view cfg world before result supported
  · exact allowed.elim
  · exact platform_provider_view (cfg.writer writer) before result supported

/-- Every actual dynamic Bundle branch preserves the complete provider by its own internal World/writer certificate. -/
theorem bundle_provider_view (owner : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run before)) :
    providerView result.2 = providerView before := by
  simp only [bundleH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run] at supported
  simp only [RegistrationNativePlatformGenericBundle.evaluate, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact restricted_provider_view _ _ (bundle_allowed_provider_view cfg) _
    ((maskNativeH before.1.1, before.1.2), before.2) actual
    (bundleScopeH (E := E) cfg.setup owner (maskNativeH before.1.1).beacons
      (envPartH (maskNativeH before.1.1).server.world)) member

/-- Any fixed cell interpretation retains the actual reserved Create owner and complete private-pool fields. -/
theorem create_reserved_fields_simulated
    (cfg : Runtime n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit E base)
    (impl : QueryImpl CellSpec ProbComp)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (available : cfg.pairs[before.1.2.1.1.keys.length]? = some pair)
    (result : RustM (Option Nat) × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P Unit)
    (supported : result ∈ support (simulateQ impl ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge edPin mlPin keyId).run before))) :
    result.1 = .ok (some before.1.1.beacons.length) ∧
      (∃ identity scalar worldOwner, result.2.1.1.beacons = before.1.1.beacons ++ [RegistrationNativeBeaconBirth.owner
        cfg.setup RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source ⟨⟨edPin, keyId⟩, mlPin⟩
        identity scalar (before.1.2.1.1.keys.length, pair.1) worldOwner]) ∧
      providerView result.2 = ((RegistrationNativeSecretWordKemPool.created before.1.2.1.1 pair).2, before.1.2.1.2) :=
  create_reserved_fields cfg edPin mlPin keyId before pair available result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported)

/-- Any fixed cell interpretation keeps the actual Bundle provider while retaining all other reached effects. -/
theorem bundle_provider_view_simulated (impl : QueryImpl CellSpec ProbComp)
    (owner : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ impl ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run before))) :
    providerView result.2 = providerView before :=
  bundle_provider_view cfg owner before result (PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.providerView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.providerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_rejoin_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_rejoin_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_reserved_birth_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_reserved_birth_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_world_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_world_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_sample_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_sample_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_reserved_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_reserved_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_reserved_fields_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_reserved_fields_simulated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_provider_view_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_provider_view_simulated
