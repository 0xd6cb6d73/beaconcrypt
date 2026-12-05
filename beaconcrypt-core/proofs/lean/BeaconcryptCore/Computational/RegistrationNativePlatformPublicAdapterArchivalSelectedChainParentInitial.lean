-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard
import BeaconcryptCore.Computational.RawCtxSelectedInitialConstructor
/-! Initial64 projections of a marked predecessor use the SAME full76 row. Its unavailable second32 becomes the opposite oriented opaque chain; retained first32 and nonce are not resampled. This closes the initializer replay path without exposing the parent or assuming a separate initial table. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial
open RawCtxSelectedParentEntry (Entry realize)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhFullSecretInputKdf (initialPrefix)

theorem initial_prefix (entry : Entry) (target : RootOutput) :
    initialPrefix (realize entry target) = entry.material.1 ++ target := by
  apply List.Vector.toList_injective
  change (entry.material.1.toList ++ target.toList ++ entry.material.2.toList).take 64 =
    entry.material.1.toList ++ target.toList
  simp [List.take_append]

theorem second_initial (request : RawCtxInitializedKdfFamily.InitialRequest) (first target : RootOutput) :
    RawCtxSelectedInitialConstructor.from64 request (first ++ target) =
      RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target) <$>
        RawCtxSelectedInitialConstructor.initial (!request.1) first := by
  have split := RawCtxSelectedInitialConstructor.split64 request first target
  rcases request with ⟨role, root⟩
  cases role <;> simp only [RawCtxSelectedInitialConstructor.from64,
    Bool.false_eq_true, ite_false, ite_true,
    pqxdh.concrete.resume_initial_ratchet_kdf_is_core_partition] at split ⊢
  all_goals rw [split, bind_tc_ok]
  all_goals unfold RawCtxSelectedInitialConstructor.initial
  all_goals rw [← RawCtxSelectedInitialConstructor.new_map]
  all_goals rfl

theorem initial_reply (request : RawCtxInitializedKdfFamily.InitialRequest) (entry : Entry) (target : RootOutput) :
    RawCtxInitializedKdfFamily.initialProject request (realize entry target) =
      RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target) <$>
        RawCtxSelectedInitialConstructor.initial (!request.1) entry.material.1 := by
  rw [← RawCtxSelectedInitialConstructor.full_prefix, initial_prefix, second_initial]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial.initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial.initial_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial.second_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial.second_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial.initial_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentInitial.initial_reply
