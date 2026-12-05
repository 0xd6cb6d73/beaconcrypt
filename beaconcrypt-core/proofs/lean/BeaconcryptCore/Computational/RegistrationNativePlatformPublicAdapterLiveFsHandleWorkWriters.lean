-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkBuildSeal

/-! Actual record and response writers retain checked-size refusal, stateful reservation, serialization and all Rust outcomes. Exact extracted syntax supplies its finite leaf allowance internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

private theorem raw_writer_queries (E : Type) (parts : Std.Array (Slice U8) 3#usize) :
    (AdapterRecordHelperRequestExtraction.raw (E := E) (m := AdapterRecordHelperRequestMonad.Program E) parts).run.IsTotalQueryBound 1 := by
  unfold AdapterRecordHelperRequestExtraction.raw
  simp only [AdapterRecordHelperRequestMonad.Lifted.index, AdapterRecordHelperRequestMonad.Lifted.len,
    AdapterRecordHelperRequestMonad.Lifted.checkedAdd, AdapterRecordHelperRequestMonad.Lifted.branch,
    AdapterRecordHelperRequestMonad.Lifted.new, AdapterRecordHelperRequestMonad.Lifted.resultOk,
    AdapterRecordHelperRequestMonad.Lifted.fromResidual, AdapterRecordHelperRequestMonad.Lifted.extend,
    AdapterRecordHelperRequestMonad.Program.run_bind, AdapterRecordHelperRequestMonad.Program.run_lift, pure_bind]
  repeat' (
    try simp only [AdapterRecordHelperRequestMonad.Program.run_bind, AdapterRecordHelperRequestMonad.Program.run_lift,
      AdapterRecordHelperRequestMonad.Program.run_pure, AdapterRecordHelperRequestMonad.Operations.reserve,
      AdapterRecordHelperRequestMonad.Program.query, pure_bind]
    first
      | trivial
      | split
      | (rw [isTotalQueryBound_query_bind_iff]
         refine ⟨by decide, ?_⟩
         intro reply))

private theorem frame_writer_queries (E : Type) (sequence sender : U64) (parts : Std.Array (Slice U8) 3#usize) :
    (AdapterRecordHelperRequestExtraction.frame (E := E) (m := AdapterRecordHelperRequestMonad.Program E)
      sequence sender parts).run.IsTotalQueryBound 2 := by
  unfold AdapterRecordHelperRequestExtraction.frame
  simp only [AdapterRecordHelperRequestMonad.Lifted.index, AdapterRecordHelperRequestMonad.Lifted.len,
    AdapterRecordHelperRequestMonad.Lifted.checkedAdd, AdapterRecordHelperRequestMonad.Lifted.branch,
    AdapterRecordHelperRequestMonad.Lifted.fromResidual, AdapterRecordHelperRequestMonad.Lifted.frameCapacity,
    AdapterRecordHelperRequestMonad.Lifted.writeFrame, AdapterWireRequestExtraction.encodeRecord,
    AdapterWireRequestMonad.Lifted.new, AdapterWireRequestMonad.Lifted.resultOk,
    AdapterWireRequestMonad.Lifted.branch, AdapterWireRequestMonad.Lifted.resize,
    AdapterWireRequestMonad.Lifted.derefMut, AdapterWireRequestMonad.Lifted.truncate,
    AdapterWireRequestMonad.Lifted.fromResidual,
    AdapterRecordHelperRequestMonad.Program.run_bind, AdapterRecordHelperRequestMonad.Program.run_lift, pure_bind]
  repeat' (
    try simp only [AdapterRecordHelperRequestMonad.Program.run_bind, AdapterRecordHelperRequestMonad.Program.run_lift,
      AdapterRecordHelperRequestMonad.Program.run_pure, AdapterRecordHelperRequestMonad.Operations.reserve,
      AdapterRecordHelperRequestMonad.Operations.encodeFrame, AdapterRecordHelperRequestMonad.Program.query, pure_bind]
    first
      | trivial
      | split
      | (rw [isTotalQueryBound_query_bind_iff]
         refine ⟨by decide, ?_⟩
         intro reply))

private theorem response_writer_queries (E : Type) (packet : beaconcrypt_parse.transport.kexresponse) :
    (AdapterRegistrationWriterRequestExtraction.encodeResponse (E := E)
      (m := AdapterRegistrationWriterRequestMonad.Program E) packet).run.IsTotalQueryBound 2 := by
  unfold AdapterRegistrationWriterRequestExtraction.encodeResponse
  simp only [AdapterRegistrationWriterRequestMonad.Lifted.len,
    AdapterRegistrationWriterRequestMonad.Lifted.responseCapacity, AdapterRegistrationWriterRequestMonad.Lifted.branch,
    AdapterRegistrationWriterRequestMonad.Lifted.fromResidual, AdapterRegistrationWriterRequestMonad.Lifted.writeResponse,
    AdapterWireRequestExtraction.encodeRecord, AdapterWireRequestMonad.Lifted.new,
    AdapterWireRequestMonad.Lifted.resultOk, AdapterWireRequestMonad.Lifted.branch,
    AdapterWireRequestMonad.Lifted.resize, AdapterWireRequestMonad.Lifted.derefMut,
    AdapterWireRequestMonad.Lifted.truncate, AdapterWireRequestMonad.Lifted.fromResidual,
    AdapterRegistrationWriterRequestMonad.Program.run_bind, AdapterRegistrationWriterRequestMonad.Program.run_lift, pure_bind]
  repeat' (
    try simp only [AdapterRegistrationWriterRequestMonad.Program.run_bind, AdapterRegistrationWriterRequestMonad.Program.run_lift,
      AdapterRegistrationWriterRequestMonad.Program.run_pure, AdapterRegistrationWriterRequestMonad.Operations.reserve,
      AdapterRegistrationWriterRequestMonad.Operations.encodeResponse, AdapterRegistrationWriterRequestMonad.Program.query, pure_bind]
    first
      | trivial
      | split
      | (rw [isTotalQueryBound_query_bind_iff]
         refine ⟨by decide, ?_⟩
         intro reply))

private theorem record_writer_queries (E : Type) (request : record_effects.RecordWriteRequest) :
    (AdapterRecordHelperRouting.route (E := E) (m := AdapterRecordHelperRequestMonad.Program E) request).run.IsTotalQueryBound 2 := by
  cases request with
  | Raw parts => exact (raw_writer_queries E parts).mono (by decide)
  | Frame parts sequence sender => exact frame_writer_queries E sequence sender parts

/-- The exact fixed-three raw/frame dispatcher uses at most two actual helper requests. -/
def recordWriteCost (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat := 2 * caps.bytes

/-- The extracted response encoder retains its reservation and serializer requests. -/
def responseWriteCost (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat := 2 * caps.packet

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error : Type}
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

section RecordWriter
variable (bytesBound : ∀ amount previous,
  ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
include bytesBound

/-- Every configured record-helper query is bounded at every complete Word state. -/
theorem record_helper_cost (query : (AdapterRecordHelperRequestMonad.Spec E).Domain)
    (before : StateH n source P KemSK) :
    ((platformWorkH ((cfgAt configuration target ready prepared).helper query)).run before).IsTotalQueryBound caps.bytes := by
  exact platform_work_cost _ caps.bytes
    (fun state => RegistrationNativePlatformPublicExternalWriters.helper_bound
      configuration.reserveFrame caps.bytes bytesBound query state) before

/-- The actual record writer preserves all errors, reached platform state and its post-call marker. -/
theorem record_write_cost (request : record_effects.RecordWriteRequest) (before : StateH n source P KemSK) :
    ((writeRecordH (cfgAt configuration target ready prepared).helper request).run before).IsTotalQueryBound
      (recordWriteCost caps) := by
  let cfg := cfgAt configuration target ready prepared
  unfold writeRecordH
  apply (hm_bind_cost _ _ (2 * caps.bytes) 0
    (fun state => by
      simpa only [RegistrationNativePlatformSourceCompletion.writeWith, StateT.run_map,
        IsTotalQueryBound, isQueryBound_map_iff] using
        state_program_cost (fun query => platformWorkH (cfg.helper query)) _ 2 caps.bytes
          (record_writer_queries E request)
          (fun query current => record_helper_cost configuration target ready prepared caps bytesBound query current) state)
    (fun reply state => by
      simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
        IsTotalQueryBound, isQueryBound_map_iff] using record_kind_cost .write false state) before).mono
          (by unfold recordWriteCost; omega)
end RecordWriter

section ResponseWriter
variable (packetsBound : ∀ amount previous,
  ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include packetsBound

/-- Every configured registration-writer query has the original all-capacity packet allowance. -/
theorem response_writer_cost (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain)
    (before : StateH n source P KemSK) :
    ((platformWorkH ((cfgAt configuration target ready prepared).writer query)).run before).IsTotalQueryBound caps.packet :=
  packet_writer_cost configuration.reservePackets caps.packet packetsBound query before

/-- The complete actual response encoder retains every size/refusal/Rust branch and reached state. -/
theorem encode_response_cost (view : registration.SignedResponseView) (before : StateH n source P KemSK) :
    ((encodeResponseH (cfgAt configuration target ready prepared).writer view).run before).IsTotalQueryBound
      (responseWriteCost caps) := by
  let cfg := cfgAt configuration target ready prepared
  exact state_program_cost (fun query => platformWorkH (cfg.writer query)) _ 2 caps.packet
    (response_writer_queries E (RegistrationNativePlatformWriter.responsePacket view))
    (fun query current => response_writer_cost configuration target ready prepared caps packetsBound query current) before
end ResponseWriter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordWriteCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordWriteCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.responseWriteCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.responseWriteCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_helper_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_helper_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_write_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_write_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.response_writer_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.response_writer_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.encode_response_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.encode_response_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_helper_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_write_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_helper_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.response_writer_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.packet_writer_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.encode_response_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.response_writer_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_write_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.encode_response_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
