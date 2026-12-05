-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
import BeaconcryptCore.Computational.RegistrationNativeIdentityStartupJournal

/-! The same actual supported caller-RNG constructor supplies the original empty CTX cache and the exact Slot cold projection. Both facts are derived under the original constructor object, generation and getter contracts, with arbitrary previous platform state and the actual returned Ready. No initial-cache or whole-source premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open CtxRomAuth
section Initialized
variable {n : Nat} {I KemSK R Error P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [AdapterServerConstructorPrimitive.Standard]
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

include objects ensureInit serverEd ml edGetter mlGetter in
/-- Actual constructor support derives the entire empty CTX cache from its exact native empty provenance journal. -/
theorem initialized_cache_empty (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativeWorldCache.cache ready.initial.state = ∅ := by
  have erased : packet.val ∈ support (Subtype.val <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup generator view
        previous identityIndex identifier rng) := by
    rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure]
    exact packet.property
  rw [support_map] at erased
  obtain ⟨attached, sampled, same⟩ := erased
  have identical : attached = packet := Subtype.ext same
  rw [identical] at sampled
  have native : some ready.initial ∈ support ((fun packet => AdapterServerConstructorRunner.nativeView packet.val.1) <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup generator view
        previous identityIndex identifier rng) := by
    rw [support_map]
    refine ⟨packet, sampled, ?_⟩
    simp only [AdapterServerConstructorRunner.nativeView, returned, Option.map_some]
  rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.native setup generator view views objects ensureInit
    serverEd ml edGetter mlGetter previous identityIndex identifier rng] at native
  have provenance := RegistrationNativeIdentityStartupJournal.start setup ensureInit identityIndex identifier ready.initial native
  apply QueryCache.ext
  rintro ⟨tag, bytes⟩
  cases tag
  change RegistrationNativeWorldCache.cache ready.initial.state ((), bytes) = none
  by_contra nonempty
  have impossible := provenance bytes nonempty
  cases impossible

include objects ensureInit serverEd ml edGetter mlGetter in
/-- Original projection and cold copying retain the actual constructor cache without any cache reset. -/
theorem initialized_cold_cache_empty (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH
      (RegistrationNativeKemServerState.project ready.initial.state, previous)).server.world.world.primitive.2 = ∅ := by
  change RegistrationNativeWorldCache.cache ready.initial.state = ∅
  exact initialized_cache_empty setup generator view views objects ensureInit serverEd ml edGetter mlGetter
    previous identityIndex identifier rng packet ready returned

include objects ensureInit serverEd ml edGetter mlGetter in
/-- The same successful physical source packet supplies the exact complete original handle-client cold state internally. -/
theorem initialized_cold_source (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (key : CtxKey) (cache : CtxRO.QueryCache) :
    projectState key cache (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
        (RegistrationNativeKemServerState.project ready.initial.state, previous) :=
  cold_source key cache _ (initialized_cold_cache_empty setup generator view views objects ensureInit serverEd ml edGetter mlGetter
    previous identityIndex identifier rng packet ready returned)

end Initialized
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cache_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cache_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_cache_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_cache_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cache_empty includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.native,
  BeaconcryptCore.Computational.RegistrationNativeIdentityStartupJournal.start]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_cache_empty includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cache_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initialized_cold_cache_empty,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_source]
