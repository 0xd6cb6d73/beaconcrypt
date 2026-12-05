-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAcceptAgreementObserver
/-! Archival capture observes the very scalar produced by the existing configured source-generation contract, with its actual opaque pair and caller RNG retained. No historical key pool or independent resampling supplies the archived value. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalGeneration
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal disclose)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [PublicWrapperPlatform.Allocator]
variable [original : CryptoOperations (RustT ProbComp)]
variable {n : Nat} {I KemSK P R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "PhysicalM" => StateT (Backend n KemSK) (StateT P ProbComp)

omit platform [PublicWrapperPlatform.Allocator] original in
/-- The normalized post disclosure contains the actual generator pair's private scalar. -/
theorem pair_reveal (view : AdapterPublicWrapperState.MaterialView source KemSK) (before : Backend n KemSK)
    (pair : beaconcrypt_crypto.crypto_kx.KeyPair) (rng : R) :
    disclose (RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral
      (RegistrationNativePlatformPublicAdapterAcceptObserver.generated view before (.ok (.Ok pair, rng)))) =
      {(.serverEphemeral, .dh (view.kxSecret pair.secret_key))} := by
  rw [RegistrationNativePlatformPublicAdapterArchivalCapture.generated_scalar]
  rfl

omit platform [PublicWrapperPlatform.Allocator] in
/-- Under the existing individual generation contract, the post reveal observes that same sampled scalar; RNG and primitive effects remain in the source computation. -/
theorem generation_reveal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (generator : rand_core.TryCryptoRng R Error)
    (model : AdapterPublicAgreementPrimitiveModel.Model (m := ProbComp) generator setup checks view)
    (coins : QueryImpl unifSpec (StateT P ProbComp)) (rng : R) (before : Backend n KemSK) (previous : P) :
    (let : CryptoOperations (RustT PhysicalM) := RegistrationNativePlatformPublicAdapterAcceptObserver.cryptography coins view
     (fun result => disclose (RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral result.1.2)) <$>
       (((AdapterPublicAgreementFields.generate (m := PhysicalM) generator rng).run.run before).run previous)) =
    (fun result => ({(.serverEphemeral, .dh result.1.1)} : Reveal)) <$>
      ((RegistrationNativePlatformPublicAdapterAcceptAgreementObserver.sample coins model.sample).run before).run previous := by
  let : CryptoOperations (RustT PhysicalM) := RegistrationNativePlatformPublicAdapterAcceptObserver.cryptography coins view
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterAcceptAgreementObserver.generation setup checks view generator model coins rng]
  simp only [RustT.run_lift, StateT.run_bind, StateT.run_modify, StateT.run_pure,
    StateT.run_map, bind_pure_comp, map_bind, Functor.map_map]
  simp only [map_pure, bind_pure_comp]
  rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalGeneration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalGeneration.pair_reveal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalGeneration.pair_reveal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalGeneration.generation_reveal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalGeneration.generation_reveal
