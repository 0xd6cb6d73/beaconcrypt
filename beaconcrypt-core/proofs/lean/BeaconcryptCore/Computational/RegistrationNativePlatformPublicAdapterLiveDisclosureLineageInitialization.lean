-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
import BeaconcryptCore.Refinement.AdapterServerConstructorReady
/-! Cold lineage coverage is derived from the actual caller-RNG constructor. The source Server's empty peer store and empty owner list make both origin coverage and root-relative positions vacuous before the first callback; no empty-World premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization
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
/-- Successful literal startup contains no established source stream, so the actual empty private root table covers every retained source key. -/
theorem world (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedWorld setup
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty ready.initial.state.server.world.world.1 := by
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
  have emptyPeers := (AdapterServerConstructorObjects.empty views objects identifier
    (signing.realize prepared.seed) (mldsa.realize prepared.credential)).2
  obtain ⟨records, reached, _sender, _identity, peers⟩ := fields.1.peers
  have noPeer : ∀ server, ready.initial.state.server.world.world.1.server = some server →
      ∀ identifier, server.records.server.peers identifier = none := by
    intro server present key
    have same : server = records := Option.some.inj (present.symm.trans reached)
    subst server
    have selected := (peers key).1
    rw [kept.1] at selected
    exact selected.symm.trans (emptyPeers key).1
  constructor
  · constructor
    · intro server present key peer selected
      rw [noPeer server present key] at selected
      cases selected
    · intro owner shell kernel selected
      rw [fields.2.2.2] at selected
      cases selected
  · constructor
    · intro server present key peer selected
      rw [noPeer server present key] at selected
      cases selected
    · intro owner shell kernel selected
      rw [fields.2.2.2] at selected
      cases selected

omit [PublicWrapperPlatform.Allocator] in
/-- The same actual initialized Carrier transports cold coverage to the literal source object store. -/
theorem source_objects (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint ready.initial.created ready.initial.credential
        (ready.initial.state, previous)
        (RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup generator view views objects ensureInit serverEd ml edGetter mlGetter
          previous identityIndex identifier rng packet ready returned).base) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded setup view views ready.initial.created ready.initial.credential
    (ready.initial.state, previous)
    (RegistrationNativePlatformPublicAdapterInitializationPhysical.carrier setup generator view views objects ensureInit serverEd ml edGetter mlGetter
      previous identityIndex identifier rng packet ready returned).base _
    (world setup generator view views objects ensureInit serverEd ml edGetter mlGetter previous identityIndex identifier rng packet ready returned)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.source_objects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.source_objects
