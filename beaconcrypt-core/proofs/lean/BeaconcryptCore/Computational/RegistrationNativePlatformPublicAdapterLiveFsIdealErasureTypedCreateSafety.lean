-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedPrimitive
/-! Concrete Create leaf and whole-program query safety follows the exact original adapters and allowed-program evaluator. Provider computation, native masks and state updates remain unchanged and opaque. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

theorem typed_cell_queries_retained {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec) A) :
    (simulateQ cellQueries work).AllQueriesSatisfy RetainedServiceQuery := by
  apply finish_queries_simulate RetainedServiceQuery cellQueries
  intro query
  rcases query with input | coin
  · exact (allQueriesSatisfy_query_iff (spec := ServiceSpec) (.inl input) RetainedServiceQuery).2 True.intro
  · apply typed_ctx_queries_retained
    exact (allQueriesSatisfy_query_iff (spec := Known.Spec) (.inl (.inl (.inl coin))) RetainedKnownQuery).2 True.intro

/-- The actual provider wrapper emits only the retained adapter calls, for its supplied opaque provider computation. -/
theorem typed_provider_queries {A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : SlotViewType n source P KemSK) :
    ((erasedProviderWork work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedProviderWork, StateT.run]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).2
  exact typed_cell_queries_retained _

theorem typed_erased_kem_create_queries
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (before : SlotViewType n source P KemSK) :
    ((erasedKemCreate (source := source) setup selected pairs publicKey challenge).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  exact typed_provider_queries _ before

theorem typed_get_native_queries (before : SlotViewType n source P KemSK) :
    ((erasedGetNative (source := source)).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedGetNative, StateT.run]
  exact allQueriesSatisfy_pure _ _

theorem typed_put_native_queries (after : NativeViewType n source P) (before : SlotViewType n source P KemSK) :
    ((erasedPutNative after).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedPutNative, StateT.run]
  exact allQueriesSatisfy_pure _ _

/-- The ORIGINAL Create allowed predicate supplies its three actual command forms internally. -/
theorem typed_create_allowed_queries
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (good : BeaconCreate.QueryAllowed edPin keyId query) (before : SlotViewType n source P KemSK) :
    ((erasedCreateAllowed (source := source) setup selected pairs publicKey challenge edPin keyId query good).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  have facts : (∃ coin, query = .inl (.inl coin)) ∨ query = .inr (.inr (.inl .create)) ∨
      query = .inl (.inr (.appendOwner keyId edPin .fresh)) := good
  rcases facts with ⟨coin, rfl⟩ | rfl | rfl
  · exact typed_erased_coins_queries coin before
  · exact typed_erased_kem_create_queries setup selected pairs publicKey challenge before
  · exact typed_erased_append_queries before

theorem typed_create_generation_queries
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : SlotViewType n source P KemSK) :
    ((erasedCreateGeneration (source := source) setup selected pairs publicKey challenge edPin mlPin keyId).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  exact typed_eval_allowed_queries
    (BeaconCreate.QueryAllowed (n := n) (KemSK := KemSK) edPin keyId) RetainedServiceQuery
    (erasedCreateAllowed (source := source) setup selected pairs publicKey challenge edPin keyId)
    (fun query good state => typed_create_allowed_queries setup selected pairs publicKey challenge edPin keyId query good state)
    (BeaconCreate.program (n := n) (source := source) setup edPin mlPin keyId [])
    (BeaconCreate.program_queries setup edPin mlPin keyId []) before

theorem typed_erased_create_queries
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (direction : Direction) (position : Nat) (before : SlotViewType n source P KemSK) :
    ((erasedCreate (source := source) setup selected pairs publicKey challenge edPin mlPin keyId direction position).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  simp only [erasedCreate, StateT.run_bind, StateT.run_pure]
  refine allQueriesSatisfy_bind (typed_get_native_queries before) ?_
  rintro ⟨entering, firstState⟩
  refine allQueriesSatisfy_bind
    (typed_create_generation_queries setup selected pairs publicKey challenge edPin mlPin keyId firstState) ?_
  rintro ⟨generated, generatedState⟩
  refine allQueriesSatisfy_bind (typed_get_native_queries generatedState) ?_
  rintro ⟨current, currentState⟩
  refine allQueriesSatisfy_bind (typed_put_native_queries _ currentState) ?_
  rintro ⟨_, finalState⟩
  exact allQueriesSatisfy_pure _ _

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_cell_queries_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_cell_queries_retained
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_provider_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_provider_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_kem_create_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_kem_create_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_get_native_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_get_native_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_put_native_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_put_native_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_allowed_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_allowed_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_generation_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_generation_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_create_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_create_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_cell_queries_retained includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_queries_simulate,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_ctx_queries_retained]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_provider_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_cell_queries_retained]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_kem_create_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_provider_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_get_native_queries includes [
  OracleComp.allQueriesSatisfy_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_put_native_queries includes [
  OracleComp.allQueriesSatisfy_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_allowed_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_coins_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_kem_create_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_append_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_generation_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_eval_allowed_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_allowed_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_create_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_get_native_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_generation_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_put_native_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
