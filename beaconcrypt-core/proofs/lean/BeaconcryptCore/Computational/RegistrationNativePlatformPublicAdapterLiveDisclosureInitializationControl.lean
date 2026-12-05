-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
import BeaconcryptCore.Refinement.AdapterServerConstructorReady
/-! The actual caller-RNG constructor installs a genuine native Server with an empty peer store, together with the exact empty source map. Neither a supplied empty-World condition nor an invented initialized state is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationControl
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
/-- The actual source constructor's retained control is the requested identifier, including the native counter; no initial-control premise is supplied. -/
theorem initialized (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    ready.initial.state.server.control = ⟨identifier⟩ := by
  let : LocalOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  have supported := (RegistrationNativePlatformPublicAdapterInitializationPhysical.receipt
    setup generator view previous identityIndex identifier rng packet).property
  let signing := RegistrationNativePlatformPublicAdapterInitialization.signing (n := n) setup generator view ensureInit serverEd
  let mldsa := RegistrationNativePlatformPublicAdapterInitialization.mldsa (n := n) generator view ml
  have fields := AdapterServerConstructorReady.material setup generator view views objects ensureInit signing mldsa
    (RegistrationNativePlatformPublicAdapterInitialization.ed_public (n := n) view edGetter)
    (RegistrationNativePlatformPublicAdapterInitialization.ml_public (n := n) view mlGetter previous)
    identityIndex identifier rng packet.val.1 ready supported returned
  obtain ⟨prepared, nextRng, before, after, _keys, finished⟩ :=
    AdapterServerConstructorRunnerSource.selected setup generator view views objects ensureInit signing mldsa
      identityIndex identifier rng packet.val.1 ready supported returned
  have kept := AdapterServerConstructorRetained.returned setup view identityIndex identifier _ nextRng before after ready finished
  exact fields.1.control.symm.trans (congrArg (fun value => value.control) kept.1)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationControl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationControl.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationControl.initialized
