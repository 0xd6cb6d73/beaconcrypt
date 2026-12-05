-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkBuildService

/-! The actual Build frontend retains moved handles, admission/refusal and source reservation order. Fresh frontend publication keeps the complete Word state reached by its callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK S A B : Type}

/-- A changing local StateT layer retains the actual full reply, local state and reached Word through bind. -/
theorem state_layer_bind_cost
    (work : StateT S (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A)
    (next : A → StateT S (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) B)
    (first second : Nat)
    (bounded : ∀ localState before, ((work.run localState).run before).IsTotalQueryBound first)
    (nextBound : ∀ value localState before, (((next value).run localState).run before).IsTotalQueryBound second)
    (localState : S) (before : StateH n source P KemSK) :
    (((work >>= next).run localState).run before).IsTotalQueryBound (first + second) := by
  simpa only [StateT.run_bind] using
    hm_bind_cost (work.run localState) (fun result => (next result.1).run result.2) first second
      (bounded localState) (fun result current => nextBound result.1 result.2 current) before

/-- Lifting actual work into a changing local layer retains its full state and query allowance. -/
theorem state_layer_lift_cost
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (cap : Nat) (bounded : ∀ before, (work.run before).IsTotalQueryBound cap)
    (localState : S) (before : StateH n source P KemSK) :
    (((StateT.lift work : StateT S (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A).run localState).run before).IsTotalQueryBound cap := by
  simpa only [StateT.run_lift, StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
    IsTotalQueryBound, isQueryBound_map_iff] using bounded before

/-- Fresh frontend commit retains the complete changing Word reached by the actual body. -/
theorem frontend_work_cost
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A)
    (cap : Nat) (bounded : ∀ localState before, ((work.run localState).run before).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) : ((frontendWorkH work).run before).IsTotalQueryBound cap := by
  unfold frontendWorkH
  apply (hm_bind_cost _ _ 0 cap (fun state => by trivial) _ before).mono (by omega)
  intro initial reached
  apply (hm_bind_cost _ _ cap 0 (bounded (frontendPartH initial.server))
    (fun result current => by trivial) reached).mono (by omega)

private theorem initial_derive_budget
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK))))
    (cap : Nat) (bounded : ∀ query localState before, (((hash query).run localState).run before).IsTotalQueryBound cap)
    (pending : RegistrationBoundKeySchedule.PublicAd)
    (localState : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending).run localState).run before).IsTotalQueryBound cap := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  split
  · trivial
  · trivial
  · simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
      IsTotalQueryBound, isQueryBound_map_iff] using bounded _ localState before

private theorem after_occupancy_budget {Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK))))
    (reserve : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Encoded)
    (hashCap reserveCap finishCap : Nat)
    (hashBound : ∀ query localState before, (((hash query).run localState).run before).IsTotalQueryBound hashCap)
    (reserveBound : ∀ localState before, ((reserve.run localState).run before).IsTotalQueryBound reserveCap)
    (finishBound : ∀ control reference initial localState before,
      (((finish control reference initial).run localState).run before).IsTotalQueryBound finishCap)
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool)
    (localState : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied).run localState).run before).IsTotalQueryBound
      (hashCap + (reserveCap + finishCap)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · trivial
  · trivial
  · trivial
  · apply state_layer_bind_cost _ _ hashCap (reserveCap + finishCap)
      (fun current state => initial_derive_budget hash hashCap hashBound _ current state) _ localState before
    intro result current reached
    split
    · trivial
    · trivial
    · trivial
    · apply state_layer_bind_cost _ _ reserveCap finishCap reserveBound _ current reached
      intro admitted afterReserve finalWord
      split
      · exact finishBound _ _ _ afterReserve finalWord
      · trivial

private theorem after_pin_budget {Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK))))
    (reserve : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Bool)
    (present : U64 → StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Encoded)
    (hashCap reserveCap finishCap : Nat)
    (hashBound : ∀ query localState before, (((hash query).run localState).run before).IsTotalQueryBound hashCap)
    (reserveBound : ∀ localState before, ((reserve.run localState).run before).IsTotalQueryBound reserveCap)
    (presentBound : ∀ keyId localState before, (((present keyId).run localState).run before).IsTotalQueryBound 0)
    (finishBound : ∀ control reference initial localState before,
      (((finish control reference initial).run localState).run before).IsTotalQueryBound finishCap)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin))
    (localState : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      hash reserve present finish control ready application result).run localState).run before).IsTotalQueryBound
      (hashCap + (reserveCap + finishCap)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  repeat' split
  all_goals first
    | trivial
    | (apply (state_layer_bind_cost _ _ 0 (hashCap + (reserveCap + finishCap))
        (presentBound _) _ localState before).mono (by omega)
       intro occupied current reached
       exact after_occupancy_budget hash reserve finish hashCap reserveCap finishCap
         hashBound reserveBound finishBound _ _ occupied current reached)

private theorem finished_budget {Encoded : Type}
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Encoded)
    (cap : Nat)
    (bounded : ∀ control reference initial before,
      ((service control reference initial).run before).IsTotalQueryBound cap)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (localState : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service
      control reference initial).run localState).run before).IsTotalQueryBound cap := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished,
    StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
  change ((service control reference initial).run before >>= fun result =>
    pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result.1 localState, result.2)).IsTotalQueryBound cap
  simpa only [bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using bounded control reference initial before

private theorem frontend_program_budget {Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (pin : session.ServerAuthenticationPin → HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Bool)
    (present : U64 → HM (n := n) (source := source) (P := P) (KemSK := KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Encoded)
    (hashCap reserveCap serviceCap : Nat)
    (hashBound : ∀ request before, ((hash request).run before).IsTotalQueryBound hashCap)
    (pinBound : ∀ selected before, ((pin selected).run before).IsTotalQueryBound 0)
    (reserveBound : ∀ before, (reserve.run before).IsTotalQueryBound reserveCap)
    (presentBound : ∀ keyId before, ((present keyId).run before).IsTotalQueryBound 0)
    (serviceBound : ∀ control reference initial before,
      ((service control reference initial).run before).IsTotalQueryBound serviceCap)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (localState : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      hash pin reserve present service selected application).run localState).run before).IsTotalQueryBound
      (hashCap + (reserveCap + serviceCap)) := by
  change (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
    (fun request => StateT.lift (hash request)) (StateT.lift (pin localState.pin))
    (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    localState.control selected application).run localState).run before).IsTotalQueryBound _
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
  apply (state_layer_bind_cost _ _ 0 (hashCap + (reserveCap + serviceCap))
    (fun current state => state_layer_lift_cost _ 0 (pinBound _) current state) _ localState before).mono (by omega)
  intro result current reached
  exact after_pin_budget _ _ _ _ hashCap reserveCap serviceCap
    (fun request current state => state_layer_lift_cost _ hashCap (hashBound request) current state)
    (fun current state => state_layer_lift_cost _ reserveCap reserveBound current state)
    (fun keyId current state => state_layer_lift_cost _ 0 (presentBound keyId) current state)
    (fun control reference initial current state => finished_budget service serviceCap serviceBound
      control reference initial current state)
    localState.control selected application result current reached

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {E I R Error Reader Response : Type}
variable {base : OracleSpec I}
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
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)

variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
/-- Public Build work retains the original AD hash and peer reservation before its complete service. -/
def buildCost (qSign : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  64 + (caps.peer + buildServiceCost qSign caps)

variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qSign : Nat) (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation signing peerBound bytesBound packetsBound

private theorem frontend_complete_cost
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (localState : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      adHashH pinSelectionH (platformWorkH cfg.reservePeer)
      (fun keyId => worldWorkH (effectsH (.inr (.peerPresent keyId))))
      (buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer)
      selected application).run localState).run before).IsTotalQueryBound (buildCost qSign caps) := by
  dsimp only
  exact frontend_program_budget _ _ _ _ _ 64 caps.peer (buildServiceCost qSign caps)
    (fun request state => ad_hash_cost request state)
    (fun selected state => by trivial)
    (fun state => platform_work_cost configuration.reservePeer caps.peer peerBound state)
    (fun keyId state => world_work_cost _ 0 (fun current => by trivial) state)
    (fun control reference initial state => build_service_cost configuration target ready prepared caps codec
      allocation bytesBound qSign signing packetsBound control reference initial state)
    selected application localState before

/-- The literal full Build is bounded at every source-runtime state, including moved handles and all failure paths. -/
theorem build_cost (handle : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((buildH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer
      cfg.helper cfg.writer handle application).run before).IsTotalQueryBound (buildCost qSign caps) := by
  dsimp only
  unfold buildH
  apply frontend_work_cost _ (buildCost qSign caps) _ before
  intro localState reached
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle localState with
  | mk selected current =>
    cases selected with
    | none => trivial
    | some selected =>
      cases application with
      | none => trivial
      | some application =>
        exact frontend_complete_cost configuration target ready prepared caps codec allocation qSign signing
          peerBound bytesBound packetsBound selected application current reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_layer_bind_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_layer_bind_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_layer_lift_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_layer_lift_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_work_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_layer_bind_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hm_bind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_work_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hm_bind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildServiceCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_work_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_service_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ad_hash_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_work_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
