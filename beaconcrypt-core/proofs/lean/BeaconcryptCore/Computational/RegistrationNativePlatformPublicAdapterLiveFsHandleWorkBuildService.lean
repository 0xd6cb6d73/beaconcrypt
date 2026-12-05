-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkWriters

/-! Actual opaque-kernel Build suffix budgets retain every source gate and the same reached complete Word state. All callback allowances are discharged from the original resource forms. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem record_continue_budget {A : Type}
    (action : RustM (core.result.Result A pqxdh.ServerState))
    (next : A → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM RegistrationServerRecordExecutor.Result))
    (cap : Nat) (bounded : ∀ value before, ((next value).run before).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformServerRecord.continueResult action next).run before).IsTotalQueryBound cap := by
  cases action with
  | fail error => trivial
  | div => trivial
  | ok value => cases value with
    | Err previous => trivial
    | Ok value => exact bounded value before

private theorem record_write_budget
    (writer : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (Slice U8))))
    (cap : Nat) (bounded : ∀ request before, ((writer request).run before).IsTotalQueryBound cap)
    (pending : registration.ServerRecordWrite) (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformServerRecord.fromWrite writer pending).run before).IsTotalQueryBound cap := by
  unfold RegistrationNativePlatformServerRecord.fromWrite RegistrationNativePlatformServerRecord.continueWith
  split
  · simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
      IsTotalQueryBound, isQueryBound_map_iff] using bounded _ before
  · trivial
  · trivial

private theorem commitment_budget
    (hash : commitment.CommitmentTranscript → HM (n := n) (source := source) (P := P) (KemSK := KemSK) RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (Slice U8))))
    (hashCap writeCap : Nat)
    (hashBound : ∀ request before, ((hash request).run before).IsTotalQueryBound hashCap)
    (writeBound : ∀ request before, ((writer request).run before).IsTotalQueryBound writeCap)
    (pending : registration.ServerRecordCommitment) (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformCommitment.fromCommitment hash writer pending).run before).IsTotalQueryBound (hashCap + writeCap) := by
  rw [RegistrationNativePlatformCommitment.normalize]
  apply hm_bind_cost _ _ hashCap writeCap (hashBound _) _ before
  intro reply reached
  apply record_continue_budget _ _ writeCap _ reached
  intro value current
  exact record_write_budget writer writeCap writeBound value current

private theorem sealing_budget
    (sealing : record_effects.AeadSealRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → HM (n := n) (source := source) (P := P) (KemSK := KemSK) RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option (Slice U8))))
    (sealCap hashCap writeCap : Nat)
    (sealBound : ∀ request before, ((sealing request).run before).IsTotalQueryBound sealCap)
    (hashBound : ∀ request before, ((hash request).run before).IsTotalQueryBound hashCap)
    (writeBound : ∀ request before, ((writer request).run before).IsTotalQueryBound writeCap)
    (pending : registration.ServerRecordAead) (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer pending).run before).IsTotalQueryBound (sealCap + (hashCap + writeCap)) := by
  unfold RegistrationNativePlatformSourceRecord.fromAeadWithHash RegistrationNativePlatformServerRecord.continueWith
  split
  · apply hm_bind_cost _ _ sealCap (hashCap + writeCap) (sealBound _) _ before
    intro reply reached
    apply record_continue_budget _ _ (hashCap + writeCap) _ reached
    intro value current
    exact commitment_budget hash writer hashCap writeCap hashBound writeBound value current
  · trivial
  · trivial

section PublicationBudget
attribute [local irreducible] registration.ServerResponseHash.resume registration.ServerResponseSigning.resume

private theorem publication_continue_budget {A Encoded : Type}
    (action : RustM (core.result.Result A pqxdh.ServerState))
    (next : A → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (RegistrationWorldServerPublication.Result Encoded)))
    (cap : Nat) (bounded : ∀ value before, ((next value).run before).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.continueResult action next).run before).IsTotalQueryBound cap := by
  cases action with
  | fail error => trivial
  | div => trivial
  | ok value => cases value with
    | Err previous => trivial
    | Ok value => exact bounded value before

private theorem publication_ready_budget {Encoded : Type}
    (encode : registration.SignedResponseView → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option Encoded)))
    (cap : Nat) (bounded : ∀ view before, ((encode view).run before).IsTotalQueryBound cap)
    (pending : registration.ServerResponseReady) (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.ready encode pending).run before).IsTotalQueryBound cap := by
  unfold RegistrationNativePlatformServerPublication.ready RegistrationNativePlatformServerPublication.continueWith
  split
  · simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
      IsTotalQueryBound, isQueryBound_map_iff] using bounded _ before
  · trivial
  · trivial

private theorem publication_sign_budget {Encoded : Type}
    (sign : QueryImpl RegistrationSigningShared.Spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (encode : registration.SignedResponseView → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option Encoded)))
    (signCap encodeCap : Nat)
    (signBound : ∀ query before, ((sign query).run before).IsTotalQueryBound signCap)
    (encodeBound : ∀ view before, ((encode view).run before).IsTotalQueryBound encodeCap)
    (payload : MldsaTranscriptAuth.Payload) (digest : CtxRomAuth.CtxDigest)
    (pending : registration.ServerResponseSigning) (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.signing sign encode payload digest pending).run before).IsTotalQueryBound (signCap + encodeCap) := by
  unfold RegistrationNativePlatformServerPublication.signing RegistrationNativePlatformServerPublication.continueWith
  split
  · apply hm_bind_cost _ _ signCap encodeCap (signBound _) _ before
    intro reply reached
    apply publication_continue_budget _ _ encodeCap _ reached
    intro value current
    exact publication_ready_budget encode encodeCap encodeBound value current
  · trivial
  · trivial

private theorem publication_program_budget {Encoded : Type}
    (sign : QueryImpl RegistrationSigningShared.Spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (encode : registration.SignedResponseView → HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (core.option.Option Encoded)))
    (signCap encodeCap : Nat)
    (signBound : ∀ query before, ((sign query).run before).IsTotalQueryBound signCap)
    (encodeBound : ∀ view before, ((encode view).run before).IsTotalQueryBound encodeCap)
    (pending : registration.ServerResponseHash) (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformServerPublication.program sign encode pending).run before).IsTotalQueryBound (signCap + (signCap + encodeCap)) := by
  unfold RegistrationNativePlatformServerPublication.program RegistrationNativePlatformServerPublication.continueWith
  split
  · apply hm_bind_cost _ _ signCap (signCap + encodeCap) (signBound _) _ before
    intro reply reached
    apply publication_continue_budget _ _ (signCap + encodeCap) _ reached
    intro value current
    exact publication_sign_budget sign encode signCap encodeCap signBound encodeBound _ _ value current
  · trivial
  · trivial

end PublicationBudget

/-- The real peer-insertion gate retains every refusal and its original zero-query installation. -/
theorem initial_install_cost {Encoded : Type} (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published KernelH Encoded) pqxdh.ServerState))
    (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after installKernelH control outcome).run before).IsTotalQueryBound 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  repeat' split
  all_goals trivial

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
section Record
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
include allocation bytesBound

/-- Actual entered sealing, commitment hash and record writer keep every source outcome and reached state. -/
theorem initial_record_cost
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
      (sealingH (cfgAt configuration target ready prepared).setup codec
        (cfgAt configuration target ready prepared).view (cfgAt configuration target ready prepared).failure
        (cfgAt configuration target ready prepared).allocation)
      (recordHashH (cfgAt configuration target ready prepared).setup codec (cfgAt configuration target ready prepared).erased)
      (writeRecordH (cfgAt configuration target ready prepared).helper) pending).run before).IsTotalQueryBound
      (sealingCost caps + (64 + recordWriteCost caps)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program,
    StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff]
  exact sealing_budget _ _ _ (sealingCost caps) 64 (recordWriteCost caps)
    (fun request current => sealing_cost configuration allocation target ready prepared caps bytesBound codec request current)
    (fun request current => record_hash_cost (cfgAt configuration target ready prepared).setup codec
      (cfgAt configuration target ready prepared).erased request current)
    (fun request current => record_write_cost configuration target ready prepared caps bytesBound request current) _ before

end Record

/-- Public response hashing, signing and actual encoding keep the opaque kernel and all reached state. -/
theorem initial_publication_cost (qSign : Nat)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response KernelH)
    (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
      (signingH (cfgAt configuration target ready prepared).credential)
      (encodeResponseH (cfgAt configuration target ready prepared).writer) pending).run before).IsTotalQueryBound
      ((64 + qSign) + ((64 + qSign) + responseWriteCost caps)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program,
    StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff]
  exact publication_program_budget _ _ (64 + qSign) (responseWriteCost caps)
    (fun query current => signing_query_cost _ qSign signing query current)
    (fun view current => encode_response_cost configuration target ready prepared caps packetsBound view current) _ before

/-- The public source-runtime service allowance includes schedule, seal, both hashes, signing and both writers. -/
def buildServiceCost (qSign : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  1 + ((sealingCost caps + (64 + recordWriteCost caps)) +
    ((64 + qSign) + ((64 + qSign) + responseWriteCost caps)))

section Service
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (qSign : Nat) (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation bytesBound signing packetsBound

omit allocation bytesBound in
private theorem initial_after_record_cost
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response KernelH) pqxdh.ServerState))
    (before : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult outcome
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
        (signingH (cfgAt configuration target ready prepared).credential)
        (encodeResponseH (cfgAt configuration target ready prepared).writer))).run before).IsTotalQueryBound
      ((64 + qSign) + ((64 + qSign) + responseWriteCost caps)) := by
  cases outcome with
  | fail error => trivial
  | div => trivial
  | ok value => cases value with
    | Err previous => trivial
    | Ok value => exact initial_publication_cost configuration target ready prepared caps qSign signing packetsBound value before

private theorem initial_suffix_cost (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
      (sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation)
      (recordHashH cfg.setup codec cfg.erased) (writeRecordH cfg.helper)
      (signingH cfg.credential) (encodeResponseH cfg.writer) installKernelH control pending).run before).IsTotalQueryBound
      ((sealingCost caps + (64 + recordWriteCost caps)) +
        ((64 + qSign) + ((64 + qSign) + responseWriteCost caps))) := by
  dsimp only
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
  apply (hm_bind_cost _ _ ((sealingCost caps + (64 + recordWriteCost caps)) +
    ((64 + qSign) + ((64 + qSign) + responseWriteCost caps))) 0 _
    (fun outcome state => initial_install_cost control outcome state) before).mono (by omega)
  intro state
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead
  exact hm_bind_cost _ _ _ _
    (fun current => initial_record_cost configuration target ready prepared caps codec allocation bytesBound pending current)
    (fun outcome current => initial_after_record_cost configuration target ready prepared caps qSign signing packetsBound outcome current) state

/-- The literal opaque-kernel Build service is bounded at every complete state without a source or freshness promise. -/
theorem build_service_cost (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
      control reference initial).run before).IsTotalQueryBound (buildServiceCost qSign caps) := by
  dsimp only
  unfold buildServiceH RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program
  apply hm_bind_cost _ _ 1 _
    (fun state => server_schedule_cost _ _ state) _ before
  intro outcome reached
  cases outcome with
  | fail error => trivial
  | div => trivial
  | ok value => cases value with
    | Err previous => trivial
    | Ok value => exact initial_suffix_cost configuration target ready prepared caps codec allocation bytesBound qSign signing packetsBound control value reached
end Service

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_record_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_record_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_publication_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_publication_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_install_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_install_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildServiceCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildServiceCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_service_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_service_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildServiceCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealingCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordWriteCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.responseWriteCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_record_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sealing_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_hash_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_write_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_publication_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.signing_query_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.encode_response_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_service_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_schedule_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_record_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_publication_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_install_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_service_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.initial_record_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
