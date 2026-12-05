-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
/-! Original startup primitive coin bounds follow from exact free-program marginal contracts. Equality of mapped oracle trees retains every original query even when the caller RNG result is projected away; this proof does not infer costs from distribution equality or final effect counters. Complete constructor and later transcript-hash bills are separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
variable {R Error KemSK : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [ed : AdapterInitEdPrimitive.Operations]
variable [original : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]

omit material ed original in
/-- Initialization refusal retains its own original requests and the literal optional32-byte identity sampler. -/
theorem ed_core (ensureInit : StateT Unit ProbComp Bool) (qInit : Nat)
    (bounded : (ensureInit.run ()).IsTotalQueryBound qInit) :
    (AdapterServerConstructorStartup.edCore ensureInit).IsTotalQueryBound (qInit + 32) := by
  unfold AdapterServerConstructorStartup.edCore
  apply isTotalQueryBound_bind bounded
  intro result
  cases ready : result.1 with
  | false => simp only [Bool.false_eq_true, ite_false]; trivial
  | true =>
    simp only [ite_true]
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using PqxdhJointIdentity.sampleSeed_uniform_bound

/-- The actual original joint identity sampler has the same query tree as its exact native marginal, including its returned caller RNG. -/
theorem identity_joint (generator : rand_core.TryCryptoRng R Error)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (joint : PqxdhJointIdentity.Primitives)
    (ensureInit : StateT Unit ProbComp Bool)
    (contract : AdapterServerConstructorJoint.EdContract generator view joint (AdapterServerConstructorStartup.edCore ensureInit))
    (qInit : Nat) (bounded : (ensureInit.run ()).IsTotalQueryBound qInit) (rng : R) :
    (contract.joint rng).IsTotalQueryBound (qInit + 32) := by
  have counted := ed_core ensureInit qInit bounded
  rw [← contract.nativeMarginal rng] at counted
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using counted

/-- The actual original Ed generation operation, including every Rust outcome and returned RNG, has the derived source coin allowance. -/
theorem identity_operation (generator : rand_core.TryCryptoRng R Error)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (joint : PqxdhJointIdentity.Primitives)
    (ensureInit : StateT Unit ProbComp Bool)
    (contract : AdapterServerConstructorJoint.EdContract generator view joint (AdapterServerConstructorStartup.edCore ensureInit))
    (qInit : Nat) (bounded : (ensureInit.run ()).IsTotalQueryBound qInit) (rng : R) :
    (original.edGenerate generator rng).run.IsTotalQueryBound (qInit + 32) := by
  rw [contract.operation, RustT.run_lift]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
    identity_joint generator view joint ensureInit contract qInit bounded rng

/-- The original joint Server ML credential sampler retains every source coin from its exact native marginal. -/
theorem mldsa_joint (generator : rand_core.TryCryptoRng R Error)
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (contract : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))
    (qGenerate : Nat) (bounded : source.generate.IsTotalQueryBound qGenerate) (rng : R) :
    (contract.joint rng).IsTotalQueryBound qGenerate := by
  have counted : (RegistrationNativeMldsa.generate source).IsTotalQueryBound qGenerate := by
    simpa only [RegistrationNativeMldsa.generate, IsTotalQueryBound, isQueryBound_map_iff] using bounded
  rw [← contract.nativeMarginal rng] at counted
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using counted

/-- The original Server ML operation's complete Rust/RNG tree has that same literal primitive source allowance. -/
theorem mldsa_operation (generator : rand_core.TryCryptoRng R Error)
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (contract : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))
    (qGenerate : Nat) (bounded : source.generate.IsTotalQueryBound qGenerate) (rng : R) :
    (original.mldsaGenerate generator rng).run.IsTotalQueryBound qGenerate := by
  rw [contract.operation, RustT.run_lift]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
    mldsa_joint generator view contract qGenerate bounded rng

omit material ed original in
/-- Rust stopping replies preserve their reached source-prefix coin bill. -/
theorem rust_bind {A B : Type} (work : RustT ProbComp A) (next : A → RustT ProbComp B) (first later : Nat)
    (beforeBound : work.run.IsTotalQueryBound first) (continuation : ∀ value, (next value).run.IsTotalQueryBound later) :
    (work >>= next).run.IsTotalQueryBound (first + later) := by
  rw [RustT.run_bind]
  apply isTotalQueryBound_bind beforeBound
  intro result
  cases result with
  | ok value => exact continuation value
  | fail error | div => trivial

omit material ed original in
private theorem zero_bind {A B : Type} (work : RustT ProbComp A) (next : A → RustT ProbComp B)
    (beforeBound : work.run.IsTotalQueryBound 0) (continuation : ∀ value, (next value).run.IsTotalQueryBound 0) :
    (work >>= next).run.IsTotalQueryBound 0 := rust_bind work next 0 0 beforeBound continuation

section Constructor
variable [platform : PublicWrapperPlatform.Platform] [AdapterServerConstructorPrimitive.Standard]

omit original in
/-- Every standard source constructor operation remains a literal Rust computation with no source uniform request, including all failure/divergence paths. -/
theorem assemble (identifier : U64) (signing : beaconcrypt_crypto.crypto_sign.KeyPair)
    (identity : beaconcrypt_public_wrapper.auth.MldsaIdentity) :
    (AdapterServerConstructorBody.assemble (m := ProbComp) identifier signing identity).run.IsTotalQueryBound 0 := by
  unfold AdapterServerConstructorBody.assemble
  repeat' (refine zero_bind _ _ (by trivial) ?_; intro)
  trivial

/-- The whole original constructor derives its allowance from only its two primitive generation samplers; standard construction adds no coin. -/
theorem constructor (generator : rand_core.TryCryptoRng R Error)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (joint : PqxdhJointIdentity.Primitives)
    (ensureInit : StateT Unit ProbComp Bool)
    (identity : AdapterServerConstructorJoint.EdContract generator view joint (AdapterServerConstructorStartup.edCore ensureInit))
    (ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))
    (qInit qGenerate : Nat) (initialized : (ensureInit.run ()).IsTotalQueryBound qInit)
    (generation : source.generate.IsTotalQueryBound qGenerate) (identifier : U64) (rng : R) :
    (AdapterServerConstructorBody.source (m := ProbComp) generator identifier rng).run.IsTotalQueryBound (qInit + 32 + qGenerate) := by
  unfold AdapterServerConstructorBody.source
  apply rust_bind _ _ _ _ (identity_operation generator view joint ensureInit identity qInit initialized rng)
  rintro ⟨result, afterIdentity⟩
  cases result with
  | Err error => trivial
  | Ok signing =>
    apply (rust_bind _ _ _ 0 (mldsa_operation generator view ml qGenerate generation afterIdentity) ?_)
    rintro ⟨result, afterMl⟩
    cases result with
    | Err error => trivial
    | Ok credential =>
      apply zero_bind _ _ (assemble identifier signing credential)
      intro self
      trivial

/-- The literal original public Server constructor has the same derived two-sampler allowance, with original Rust refusals and caller RNG preserved. -/
theorem public_constructor (generator : rand_core.TryCryptoRng R Error)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (joint : PqxdhJointIdentity.Primitives)
    (ensureInit : StateT Unit ProbComp Bool)
    (identity : AdapterServerConstructorJoint.EdContract generator view joint (AdapterServerConstructorStartup.edCore ensureInit))
    (ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))
    (qInit qGenerate : Nat) (initialized : (ensureInit.run ()).IsTotalQueryBound qInit)
    (generation : source.generate.IsTotalQueryBound qGenerate) (identifier : U64) (rng : R) :
    (beaconcrypt_server_constructor_request.server.Server.try_new_with_rng
      (m := RustT ProbComp) generator identifier .None .None rng).run.IsTotalQueryBound (qInit + 32 + qGenerate) := by
  rw [AdapterServerConstructorBody.honest]
  exact constructor generator view joint ensureInit identity ml qInit qGenerate initialized generation identifier rng

end Constructor

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.ed_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.ed_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.identity_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.identity_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.identity_operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.identity_operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.mldsa_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.mldsa_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.mldsa_operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.mldsa_operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.rust_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.rust_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.assemble' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.assemble

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.constructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.constructor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.public_constructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.public_constructor
