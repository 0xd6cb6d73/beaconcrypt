-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguredEffects
/-! The archival post-run interface repeats exactly the current source coin, public HMAC and shared BLAKE2b services. It starts from the actual terminal backend and persistent platform, with no fresh cache or protocol callback. This operational module makes no later-disclosure secrecy claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost
open BeaconcryptCore.Refinement
open RegistrationNativePlatformSdkReification (Backend)
open RegistrationNativePlatformPublicAdapterStore (Store)
variable {n : Nat} {I KemSK P R : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (coins : QueryImpl unifSpec (StateT P ProbComp))

inductive Query where
  | hmac (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
  | hash (bytes : Pqxdh.Bytes)

abbrev QuerySpec : OracleSpec Query
  | .hmac _ _ => PqxdhSecretInputKdf.HmacBlock
  | .hash _ => CtxRomAuth.CtxDigest

abbrev Spec := unifSpec + QuerySpec

noncomputable def effects (query : RegistrationNativePlatformPublicAdapterEffects.Spec.Domain) :
    StateT (Backend n KemSK × P) ProbComp (RegistrationNativePlatformPublicAdapterEffects.Spec.Range query) :=
  fun before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ coins
      ((RegistrationNativePlatformPublicAdapterEffectPhysical.leaf setup checks representation created query).run before.1)).run before.2

noncomputable def interpreter : QueryImpl Spec (StateT (Backend n KemSK × P) ProbComp)
  | .inl coin => effects setup checks representation created coins (.inl coin)
  | .inr (.hmac key message) => fun before => pure (setup.hmac.eval key message, before)
  | .inr (.hash bytes) => effects setup checks representation created coins (.inr bytes)

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

def project {A : Type} (result : RustM (A × Store n KemSK R P) × (Backend n KemSK × P)) :
    RustM A × (Backend n KemSK × P) := (Prod.fst <$> result.1, result.2)

/-- The backend-only post service is the exact backend marginal of the existing actual source service, at any terminal cache and platform state. -/
theorem effects_source (query : RegistrationNativePlatformPublicAdapterEffects.Spec.Domain)
    (before : Store n KemSK R P) :
    project <$> RegistrationNativePlatformPublicAdapterEffectPhysical.run setup checks representation created coins query before =
      (fun result => (.ok result.1, result.2)) <$>
        (effects setup checks representation created coins query).run before.backend := by
  simp only [RegistrationNativePlatformPublicAdapterEffectPhysical.run, effects, StateT.run, Functor.map_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost.effects_source
