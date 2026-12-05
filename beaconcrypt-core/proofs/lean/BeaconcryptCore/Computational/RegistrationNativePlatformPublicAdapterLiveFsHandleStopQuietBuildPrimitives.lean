-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBirth
/-! The actual first-record primitive, hash and sealing callbacks retain source accounting and every reached platform state. All their underlying operations are shared World effects or original ProbComp/native source programs, never cell disclosures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
attribute [local irreducible] AdapterSealNative.execute

/-- Every actual native primitive executes through its original counted ProbComp backend. -/
theorem primitive_quiet (query : RawCtxMixedOwner.NativeSpec.Domain) (state : StateH n source P KemSK) :
    ((primitiveH setup codec query).run state).AllQueriesSatisfy NonReveal := by
  apply world_quiet
  intro before
  exact quiet_map _ _ (coins_quiet _)

/-- Shared record hashing and native operations use the same original World state. -/
theorem shared_quiet (query : MldsaSharedNative.Spec.Domain) (state : StateH n source P KemSK) :
    ((sharedH setup codec query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl request => exact world_quiet _ (effects_quiet (.inr (.hash request.2))) state
  | inr request => exact primitive_quiet setup codec request state

/-- The literal record callback AST and its original marker are both quiet. -/
theorem record_callbacks_quiet (query : RegistrationRecordPrimitives.Spec.Domain) (state : StateH n source P KemSK) :
    ((recordCallbacksH setup codec query).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · intro before
    exact quiet_simulate_run _ (fun _ => True) (fun request _ => shared_quiet setup codec request)
      _ (all_queries _) before
  · intro reply
    apply state_bind_quiet
    · exact record_kind_quiet _ _
    · intro _ _
      exact allQueriesSatisfy_pure _ _

/-- The CTX hash callback keeps its exact reply and erased transcript without adding cell effects. -/
theorem record_hash_quiet (erased transcript : commitment.CommitmentTranscript) (state : StateH n source P KemSK) :
    ((recordHashH setup codec erased transcript).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact record_callbacks_quiet setup codec _
  · intro _ _
    exact allQueriesSatisfy_pure _ _

variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))

/-- The actual seal handler includes every allocation failure and native detached-AEAD response. -/
theorem seal_handler_quiet (query : (AdapterSealNative.Spec E).Domain) (state : StateH n source P KemSK) :
    ((sealHandlerH setup codec view failure allocation query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | reserve before capacity => exact platform_quiet _ state
  | aead plaintext associated nonce key =>
    apply state_bind_quiet
    · exact primitive_quiet setup codec _
    · intro _ _
      exact allQueriesSatisfy_pure _ _

/-- Every extracted sealing program is interpreted through the actual certified leaves, then marked. -/
theorem sealing_quiet (request : record_effects.AeadSealRequest) (state : StateH n source P KemSK) :
    ((sealingH setup codec view failure allocation request).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · intro before
    exact quiet_simulate_run _ (fun _ => True)
      (fun query _ => seal_handler_quiet setup codec view failure allocation query) _ (all_queries _) before
  · intro reply
    apply state_bind_quiet
    · exact record_kind_quiet _ _
    · intro _ _
      exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.primitive_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.primitive_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.shared_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.shared_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_callbacks_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_callbacks_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_hash_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_hash_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.seal_handler_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.seal_handler_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.sealing_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.sealing_quiet
