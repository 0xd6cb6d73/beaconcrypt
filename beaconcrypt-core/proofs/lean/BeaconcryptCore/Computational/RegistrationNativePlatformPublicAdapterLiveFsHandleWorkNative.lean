-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource

/-! Actual native callbacks retain complete reached state and every source failure. Their primitive, World and configured reservation costs use only the original resource forms; no whole-method bound is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Actual classical Server operations retain the one32-byte ephemeral draw and all pure branches. -/
theorem primitive_other_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : StateH n source P KemSK) :
    ((primitiveOtherH setup checks representation seed query).run before).IsTotalQueryBound 32 := by
  unfold primitiveOtherH
  apply finish_native_cost _ 32 _ before
  intro state
  have bounded := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws
    setup checks representation seed query state.1.1.server.world.auxiliary
  have fee : RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost query ≤ 32 := by
    cases query <;> simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost]
  simpa only [nativeWorkH, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
    coins_cost _ 32 (bounded.mono fee)

/-- Every actual authentication callback retains its shared hash and verification operands. -/
theorem authentication_callback_cost (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : StateH n source P KemSK) :
    ((authenticationCallbacksH crypto verify query).run before).IsTotalQueryBound 64 := by
  cases query with
  | hash request =>
    simpa only [authenticationCallbacksH, StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
      IsTotalQueryBound, isQueryBound_map_iff] using
      world_work_cost (effectsH (.inr (.hash (RegistrationInputs.hashBytes request)))) 64
        (fun state => effects_cost _ state) before
  | mldsa request => trivial
  | ed25519 request => trivial

private theorem authentication_step_queries (state : registration.InitAuthentication) :
    (RegistrationAuthenticationExecutor.step state).IsTotalQueryBound 1 := by
  cases state with
  | HashRequested before =>
    cases found : before.request <;>
      simp only [RegistrationAuthenticationExecutor.step, RegistrationAuthenticationExecutor.continueWith, found]
    all_goals try trivial
    apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
    · simp [IsTotalQueryBound, isQueryBound_query_iff]
    · intro reply
      trivial
  | Ed25519VerificationRequested before =>
    cases found : before.request <;>
      simp only [RegistrationAuthenticationExecutor.step, RegistrationAuthenticationExecutor.continueWith, found]
    all_goals try trivial
    apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
    · simp [IsTotalQueryBound, isQueryBound_query_iff]
    · intro reply
      trivial
  | Accepted accepted => trivial
  | Rejected => trivial

private theorem authentication_execute_queries (fuel : Nat) (state : registration.InitAuthentication) :
    (RegistrationAuthenticationExecutor.execute fuel state).IsTotalQueryBound fuel := by
  induction fuel generalizing state with
  | zero => trivial
  | succ fuel ih =>
    simp only [RegistrationAuthenticationExecutor.execute]
    rw [Nat.add_comm fuel 1]
    apply isTotalQueryBound_bind (n₁ := 1) (n₂ := fuel) (authentication_step_queries state)
    intro result
    cases result with
    | fail error => trivial
    | div => trivial
    | ok next =>
      cases next with
      | none => trivial
      | some edge =>
        simp only [RegistrationAuthenticationExecutor.continueWith]
        apply isTotalQueryBound_bind (n₁ := fuel) (n₂ := 0) (ih edge.2)
        intro rest
        cases rest <;> trivial

private theorem authentication_begin_queries (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) :
    (RegistrationAuthenticationExecutor.begin pin packet).IsTotalQueryBound 5 := by
  cases initial : registration.begin_init_authentication pin packet with
  | fail error => simp only [RegistrationAuthenticationExecutor.begin, RegistrationAuthenticationExecutor.continueWith, initial]; trivial
  | div => simp only [RegistrationAuthenticationExecutor.begin, RegistrationAuthenticationExecutor.continueWith, initial]; trivial
  | ok state =>
    simpa only [RegistrationAuthenticationExecutor.begin, RegistrationAuthenticationExecutor.continueWith, initial] using
      authentication_execute_queries 5 state

section AuthenticationCost
attribute [local irreducible] authenticationCallbacksH RegistrationAuthenticationExecutor.begin

/-- The complete literal authentication controller retains all Rust outcomes and the one final native mask. -/
theorem authentication_cost (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK) :
    ((authenticateH crypto verify pin packet).run before).IsTotalQueryBound 320 := by
  unfold authenticateH
  apply finish_native_cost _ 320 _ before
  intro state
  exact state_program_cost (authenticationCallbacksH crypto verify)
    (RegistrationAuthenticationExecutor.begin pin packet) 5 64
    (authentication_begin_queries pin packet) (fun query current => authentication_callback_cost crypto verify query current) state

end AuthenticationCost

/-- Actual one-use reference retention preserves its reached native state without random or cell queries. -/
theorem retention_cost (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    ((retainReferenceH ready).run before).IsTotalQueryBound 0 := by
  have bounded (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run front).IsTotalQueryBound 0 := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run]
    split <;> trivial
  unfold retainReferenceH frontendWorkH
  apply hm_bind_cost _ _ 0 0 (fun state => by trivial) _ before
  intro initial reached
  apply hm_bind_cost _ _ 0 0 _ (fun result current => by trivial) reached
  intro state
  simpa only [StateT.lift, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    coins_cost _ 0 (bounded (frontendPartH initial.server))

/-- Original owned signing keeps the actual shared hash, source signer and chronological receipt. -/
theorem signing_query_cost (credential : RegistrationNativeMldsa.Credential source) (qSign : Nat)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (query : RegistrationSigningShared.Spec.Domain) (before : StateH n source P KemSK) :
    ((signingH credential query).run before).IsTotalQueryBound (64 + qSign) := by
  cases query with
  | hash request =>
    exact (world_work_cost (effectsH (.inr (.hash (RegistrationInputs.hashBytes request)))) 64
      (fun state => effects_cost _ state) before).mono (by omega)
  | sign request payload digest =>
    have bounded : ((signingH credential (.sign request payload digest)).run before).IsTotalQueryBound qSign := by
      unfold signingH
      apply hm_bind_cost _ _ qSign 0 _ (fun reply state => by trivial) before
      intro state
      exact world_work_cost (sampledH (RegistrationNativeMldsa.owned source credential request)) qSign
        (fun current => sampled_cost _ qSign (RegistrationNativePrimitiveCosts.signing_bound source qSign signing credential request) current) state
    exact bounded.mono (by omega)

section SourceAllocation
variable {E R Error : Type} {budget : PqxdhDeploymentInterface.Budget}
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

/-- The SAME source-runtime allocation uses the original allocation equation and every-state byte-reservation cap. -/
theorem source_allocation_cost
    (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
    (buffer : alloc.vec.Vec U8) (capacity : Usize) (before : StateH n source P KemSK) :
    ((platformWorkH ((cfgAt configuration target ready prepared).allocation buffer capacity)).run before).IsTotalQueryBound caps.bytes := by
  change ((platformWorkH ((RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin) buffer capacity)).run before).IsTotalQueryBound caps.bytes
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.allocation_source configuration allocation]
  apply platform_work_cost _ caps.bytes _ before
  intro state
  simpa only [RegistrationNativePlatformConcreteSource.rawAllocation, StateT.run_map,
    IsTotalQueryBound, isQueryBound_map_iff] using bytesBound capacity.val state
end SourceAllocation

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_other_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_other_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.authentication_callback_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.authentication_callback_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.authentication_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.authentication_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.retention_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.retention_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.signing_query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.signing_query_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.source_allocation_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.source_allocation_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_other_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.authentication_cost includes [
  BeaconcryptCore.Computational.RegistrationAuthenticationExecutor.begin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.retention_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.signing_query_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePrimitiveCosts.signing_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.source_allocation_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.allocation_source]
