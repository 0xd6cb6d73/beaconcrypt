-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
import BeaconcryptCore.Refinement.AdapterServerConstructorReady
/-! Every actual supported caller-RNG constructor packet retains a supported complete native startup outcome. This is derived from the literal source sampler marginal, preserving failures and without a caller initialization equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
variable {n : Nat} {I KemSK R Error P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [PublicWrapperPlatform.Allocator]
variable [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract generator view setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))
variable (edGetter : ∀ key, originalCrypto.edPublicBytes key = pure (view.edPublic key))
variable (mlGetter : ∀ identity, (originalLocal.auth_MldsaIdentity_public_key identity).run = pure (.ok (view.mldsa identity).publicKey))
local notation "WorldM" => StateT (PqxdhRecordLiftWorld.State n) ProbComp
noncomputable local instance generators : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
  RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
noncomputable local instance cryptography : CryptoOperations (RustT WorldM) :=
  RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
noncomputable local instance children : ChildOperations (RustT WorldM) :=
  RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
include objects serverEd ml edGetter mlGetter

omit [PublicWrapperPlatform.Allocator] in
/-- The same actual source packet carries a supported original native startup outcome, including its absent branch. -/
theorem supported (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)}) :
    AdapterServerConstructorRunner.nativeView packet.val.1 ∈ support
      (RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier) := by
  have marginal : (fun entry => AdapterServerConstructorRunner.nativeView entry.1) <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n) setup generator view previous identityIndex identifier rng =
      RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier := by
    rw [← RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure setup generator view previous identityIndex identifier rng,
      Functor.map_map]
    exact RegistrationNativePlatformPublicAdapterInitializationPhysical.native setup generator view views objects ensureInit serverEd ml edGetter mlGetter
      previous identityIndex identifier rng
  rw [← marginal, support_map]
  exact ⟨packet.val, packet.property, rfl⟩

omit [PublicWrapperPlatform.Allocator] in
/-- A successful Ready receipt's native state is supported by the very original startup sampler, without a supplied starting state equation. -/
theorem ready (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready) :
    some ready.initial ∈ support (RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier) := by
  have actual := supported setup generator view views objects ensureInit serverEd ml edGetter mlGetter previous identityIndex identifier rng packet
  simpa only [AdapterServerConstructorRunner.nativeView, returned, Option.map_some] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.ready
