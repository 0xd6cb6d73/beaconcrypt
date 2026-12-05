-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkBuildLeaves

/-! Entered first-record sealing preserves actual checked-size refusal, allocation effects and native AEAD result. Its fixed source syntax is counted internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
private theorem mapped_state_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable [primitives : AdapterSealPrimitive.Operations]

private theorem seal_join_queries (E : Type) (prefixBytes : Std.Array U8 8#usize) (application : Slice U8) :
    (AdapterSealNative.joined E prefixBytes application).IsTotalQueryBound 1 := by
  unfold AdapterSealNative.joined AdapterSealRequestMonad.Lifted.join AdapterSealJoinRequestExtraction.join
  simp only [AdapterSealJoinRequestMonad.Lifted.index, AdapterSealJoinRequestMonad.Lifted.len,
    AdapterSealJoinRequestMonad.Lifted.checkedAdd, AdapterSealJoinRequestMonad.Lifted.branch,
    AdapterSealJoinRequestMonad.Lifted.new, AdapterSealJoinRequestMonad.Lifted.resultOk,
    AdapterSealJoinRequestMonad.Lifted.fromResidual, AdapterSealJoinRequestMonad.Lifted.extend,
    AdapterSealRequestMonad.Program.run_bind, AdapterSealRequestMonad.Program.run_lift, pure_bind]
  repeat' (
    try simp only [AdapterSealRequestMonad.Program.run_bind, AdapterSealRequestMonad.Program.run_lift,
      simulateQ_bind, simulateQ_pure, pure_bind]
    first
      | trivial
      | split
      | (apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
         · simp only [AdapterSealRequestMonad.Operations.reserve,
             AdapterSealRequestMonad.Program.query, simulateQ_spec_query, AdapterSealNative.native]
           exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
         · intro reply
           repeat' (
             try simp only [AdapterSealRequestMonad.Program.run_bind, AdapterSealRequestMonad.Program.run_lift,
               AdapterSealRequestMonad.Program.run_pure, simulateQ_pure, pure_bind]
             first | trivial | split)))

private theorem seal_execute_queries (E : Type) (request : record_effects.AeadSealRequest) :
    (AdapterSealNative.execute E request).IsTotalQueryBound 2 := by
  unfold AdapterSealNative.execute AdapterSealNative.continueWith
  split
  · split
    · cases plaintext : request.plaintext with
      | Single bytes =>
        simp only [AdapterSealNative.aead, IsTotalQueryBound, isQueryBound_map_iff]
        exact (isQueryBound_query_iff _ 2 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
      | Prefixed prefixBytes application =>
        apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 1) (seal_join_queries E prefixBytes application)
        intro result
        cases result with
        | fail error => trivial
        | div => trivial
        | ok optional =>
          cases optional with
          | none => trivial
          | some bytes =>
            simp only [AdapterSealNative.aead, IsTotalQueryBound, isQueryBound_map_iff]
            exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
    · trivial
    · trivial
  · trivial
  · trivial

/-- Both actual source leaves are bounded uniformly by the original allocation and native allowances. -/
def sealingCost (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat := 2 * (caps.bytes + 64)

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Reader Response : Type}
variable {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (allocation : ∀ buffer capacity,
  configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (bytesBound : ∀ amount previous,
  ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
include allocation bytesBound

/-- Actual allocator and AEAD requests preserve every result and reached platform/Word state. -/
theorem seal_handler_cost (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (query : (AdapterSealNative.Spec E).Domain) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((sealHandlerH cfg.setup codec cfg.view cfg.failure cfg.allocation query).run before).IsTotalQueryBound
      (caps.bytes + 64) := by
  let cfg := cfgAt configuration target ready prepared
  cases query with
  | reserve buffer capacity =>
    have bounded : ((sealHandlerH cfg.setup codec cfg.view cfg.failure cfg.allocation
        (.reserve buffer capacity)).run before).IsTotalQueryBound caps.bytes := by
      simpa only [sealHandlerH, RegistrationNativePlatformSourceSeal.reserve, platformWorkH, nativeWorkH,
        StateT.run_map, StateT.run, mapped_state_apply, simulateQ_map, Functor.map_map, IsTotalQueryBound, isQueryBound_map_iff] using
        source_allocation_cost configuration allocation target ready prepared caps bytesBound buffer capacity before
    exact bounded.mono (by omega)
  | aead plaintext associated nonce key =>
    have bounded : ((sealHandlerH cfg.setup codec cfg.view cfg.failure cfg.allocation
        (.aead plaintext associated nonce key)).run before).IsTotalQueryBound 64 := by
      simpa only [sealHandlerH, StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
        IsTotalQueryBound, isQueryBound_map_iff] using
        primitive_cost cfg.setup codec (.inr (.inl
          (RegistrationNativePlatformSourceSeal.input cfg.view plaintext associated nonce key))) before
    exact bounded.mono (by omega)

/-- Complete entered sealing has no caller size, success or whole-executor budget premise. -/
theorem sealing_cost (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (request : record_effects.AeadSealRequest) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation request).run before).IsTotalQueryBound
      (sealingCost caps) := by
  let cfg := cfgAt configuration target ready prepared
  unfold sealingH
  apply (hm_bind_cost _ _ (2 * (caps.bytes + 64)) 0
    (fun state => state_program_cost (sealHandlerH cfg.setup codec cfg.view cfg.failure cfg.allocation)
      (AdapterSealNative.execute E request) 2 (caps.bytes + 64) (seal_execute_queries E request)
      (fun query current => seal_handler_cost configuration allocation target ready prepared caps bytesBound codec query current) state)
    (fun reply state => by
      simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
        IsTotalQueryBound, isQueryBound_map_iff] using record_kind_cost .seal false state) before).mono (by unfold sealingCost; omega)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealingCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealingCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.seal_handler_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.seal_handler_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealing_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealing_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.seal_handler_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.source_allocation_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealing_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.seal_handler_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealing_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
