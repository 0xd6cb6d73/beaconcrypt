-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsGeneration

/-! Literal physical startup retains the actual constructor and pin, including all failed outcomes. Its observed uniform dictionary counts the same draws, and the original configuration getter equations make the pin pure. No caller startup contract or optional Ed failure inhabitant is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterUniformObserver (observe)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type} {base : OracleSpec I}
local notation "WorldM" => StateT (PqxdhRecordLiftWorld.State n) ProbComp
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)

variable [AdapterServerConstructorPrimitive.Standard]

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto
  [AdapterServerConstructorPrimitive.Standard] in
private theorem uniform_budget {A : Type} (work : ProbComp A) (q : Nat) (bounded : work.IsTotalQueryBound q)
    (before : PqxdhRecordLiftWorld.State n) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n)) work).run before).IsTotalQueryBound q := by
  rw [RegistrationNativePlatformPublicAdapterStartupGeneration.sampled]
  change ((simulateQ PqxdhRecordLiftWorld.countCoin work).run before.primitive.1.uniform >>= fun result =>
    pure (result.1, { before with primitive :=
      ({ before.primitive.1 with uniform := result.2 }, before.primitive.2) })).IsTotalQueryBound q
  rw [bind_pure_comp]
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  apply bounded.simulateQ_run_of_step
  intro query count
  change IsTotalQueryBound (((fun reply => (reply, count + 1)) <$> (unifSpec.query query : ProbComp _)) : ProbComp _) 1
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  exact ⟨by change 0 < 1; decide, fun _ => by trivial⟩

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
private theorem assemble_observe (identifier : U64) (signing : beaconcrypt_crypto.crypto_sign.KeyPair)
    (identity : beaconcrypt_public_wrapper.auth.MldsaIdentity) :
    AdapterServerConstructorBody.assemble (m := WorldM) identifier signing identity =
      observe (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n))
        (AdapterServerConstructorBody.assemble (m := ProbComp) identifier signing identity) := by
  symm
  simp only [AdapterServerConstructorBody.assemble,
    RegistrationNativePlatformPublicAdapterUniformObserver.bind_observe,
    RegistrationNativePlatformPublicAdapterUniformObserver.rust_observe,
    RegistrationNativePlatformPublicAdapterUniformObserver.pure_observe]

private theorem constructor_observe (identifier : U64) (rng : R) :
    let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
    (beaconcrypt_server_constructor_request.server.Server.try_new_with_rng (m := RustT WorldM)
      configuration.generator identifier .None .None rng) =
    observe (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n))
      (beaconcrypt_server_constructor_request.server.Server.try_new_with_rng (m := RustT ProbComp)
        configuration.generator identifier .None .None rng) := by
  let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  simp only [AdapterServerConstructorBody.honest, AdapterServerConstructorBody.source,
    RegistrationNativePlatformPublicAdapterUniformObserver.bind_observe]
  congr 1
  funext reply
  rcases reply with ⟨signing, nextRng⟩
  cases signing with
  | Err error => exact (RegistrationNativePlatformPublicAdapterUniformObserver.pure_observe _ _).symm
  | Ok signing =>
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterUniformObserver.bind_observe]
    congr 1
    funext reply
    rcases reply with ⟨identity, finalRng⟩
    cases identity with
    | Err error => exact (RegistrationNativePlatformPublicAdapterUniformObserver.pure_observe _ _).symm
    | Ok identity =>
      dsimp only
      rw [RegistrationNativePlatformPublicAdapterUniformObserver.bind_observe, ← assemble_observe]
      simp only [RegistrationNativePlatformPublicAdapterUniformObserver.pure_observe]

omit [AdapterServerConstructorPrimitive.Standard] in
include configuration in
private theorem pin_pure (previous : P) (self : beaconcrypt_public_wrapper.server.Server) :
    let _ : LocalOperations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
    let _ : CryptoOperations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
    ∃ pin, (beaconcrypt_public_request.server.Server.authentication_pin (m := RustT WorldM) self).run =
      pure (.ok (.Some pin)) := by
  let _ : LocalOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  let _ : CryptoOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  refine ⟨_, AdapterPublicWrapperPin.server_program self
    (configuration.view.edPublic (platform.arcView self.identity).identity_key.public_key)
    (configuration.view.mldsa (platform.arcView self.identity).mldsa_identity).publicKey ?_ ?_⟩
  · change simulateQ (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n))
      (originalCrypto.edPublicBytes (platform.arcView self.identity).identity_key.public_key).run = _
    simp only [configuration.edGetter, RustT.run_pure, simulateQ_pure]
  · change simulateQ (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n))
      (Prod.fst <$> ((originalLocal.auth_MldsaIdentity_public_key
        (platform.arcView self.identity).mldsa_identity).run.run previous)) = _
    simp only [configuration.mlGetter, StateT.run_pure, map_pure, simulateQ_pure]

omit [AdapterServerConstructorPrimitive.Standard] in
private theorem finish_budget (previous : P) (identityIndex : Nat) (identifier : U64)
    (self : beaconcrypt_public_wrapper.server.Server) (rng : R) (before : PqxdhRecordLiftWorld.State n) :
    let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
    let _ : LocalOperations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
    let _ : CryptoOperations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
    let _ : ChildOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
    ((AdapterServerConstructorInitialized.finish setup configuration.view identityIndex identifier self rng).run before).IsTotalQueryBound 0 := by
  let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let _ : LocalOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  let _ : CryptoOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let _ : ChildOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  dsimp only
  obtain ⟨pin, pinned⟩ := pin_pure configuration previous self
  unfold AdapterServerConstructorInitialized.finish
  rw [pinned]
  simp only [StateT.run_pure]
  dsimp only [StateT.run]
  cases found : before.server <;> simp only [PqxdhRecordLiftWorld.initializeServer, found, pure_bind] <;> trivial

/-- The actual raw physical startup bills generation separately and retains every constructor/pin outcome. -/
theorem raw_startup_queries (qGenerate : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R) :
    (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n) setup configuration.generator
      configuration.view previous identityIndex identifier rng).IsTotalQueryBound (32 + qGenerate) := by
  let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let _ : LocalOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  let _ : CryptoOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let _ : ChildOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  simp only [RegistrationNativePlatformPublicAdapterInitializationPhysical.raw, AdapterServerConstructorRunner.run,
    StateT.run_bind]
  apply isTotalQueryBound_bind (n₁ := 32 + qGenerate) (n₂ := 0)
  · rw [constructor_observe configuration identifier rng]
    exact uniform_budget _ _ (constructor_queries configuration qGenerate generation identifier rng) _
  · rintro ⟨called, before⟩
    cases called with
    | fail error => trivial
    | div => trivial
    | ok returned =>
      rcases returned with ⟨outcome, nextRng⟩
      cases outcome with
      | Err error => trivial
      | Ok self =>
        simp only [bind_pure_comp, StateT.run_map]
        exact (isQueryBound_map_iff _ _ _ _ _).mpr
          (finish_budget configuration previous identityIndex identifier self nextRng before)

/-- The original attached-support startup sample has exactly the same total coin cap. -/
theorem startup_queries (qGenerate : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R) :
    IsTotalQueryBound (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup configuration.generator
      configuration.view previous identityIndex identifier rng : ProbComp _) (32 + qGenerate) := by
  have bounded := raw_startup_queries (n := n) configuration qGenerate generation previous identityIndex identifier rng
  rw [← RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure] at bounded
  exact (isQueryBound_map_iff _ _ _ _ _).mp bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.raw_startup_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.raw_startup_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.raw_startup_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.constructor_queries,
  BeaconcryptCore.Refinement.AdapterPublicWrapperPin.server_program]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.raw_startup_queries]
