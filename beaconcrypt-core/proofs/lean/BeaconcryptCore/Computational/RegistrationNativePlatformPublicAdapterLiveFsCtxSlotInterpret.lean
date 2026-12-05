-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSigning
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPlatformWriters
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-! Exact source interpretation reassociates the complete reached Word and all CTX state into one product for existing invariant-gated projection APIs. This operational transport adds no query, sampler, mask or caller source/body assumption and retains the full returned state. Concrete publication handlers supply their own query equations and preserved invariant internally. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK J : Type} {spec : OracleSpec J}

/-- Source-only interpretation retains the full Word, known index, selected/ordinary histories and authoritative cache. -/
noncomputable def interpret
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) :
    QueryImpl spec (StateT (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  ((Known.source real decode ctxCrypto key).mapStateTBase
    ((evaluateCells crypto world stop direction ordinal).mapStateTBase implementation)).flattenStateT

/-- A single source-interpreted query differs only by the exact full-state tuple reassociation. -/
theorem interpret_query_run
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (query : spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (interpret real decode ctxCrypto key crypto world stop direction ordinal implementation query).run (before, ctx) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal) ((implementation query).run before))).run ctx := rfl

/-- Full adaptive interpretation retains the exact nested result and both complete states under inverse reassociation. -/
theorem interpret_program_run {A : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (work : OracleComp spec A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((simulateQ implementation work).run before))).run ctx =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (interpret real decode ctxCrypto key crypto world stop direction ordinal implementation) work).run
          (before, ctx) := by
  simpa only [interpret, QueryImpl.simulateQ_mapStateTBase_run] using
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (Known.source real decode ctxCrypto key)
      ((evaluateCells crypto world stop direction ordinal).mapStateTBase implementation) work before ctx)

/-- Interpret the same actual native handler in the supplied World without drawing another root. -/
noncomputable def nativeInterpret
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (implementation : QueryImpl spec (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    QueryImpl spec (StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ProbComp) :=
  (CellService.impl crypto world stop + CellService.coins).mapStateTBase implementation

/-- One original native query retains its full returned Word under the same actual cell/coin interpretation. -/
theorem native_interpret_query_run
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (implementation : QueryImpl spec (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))) (query : spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeInterpret crypto world stop implementation query).run before =
      simulateQ (CellService.impl crypto world stop + CellService.coins) ((implementation query).run before) := rfl

/-- Full original adaptive native work retains its reply and complete reached Word under the same supplied World. -/
theorem native_interpret_program_run {A : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (implementation : QueryImpl spec (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))) (work : OracleComp spec A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (simulateQ (nativeInterpret crypto world stop implementation) work).run before =
      simulateQ (CellService.impl crypto world stop + CellService.coins) ((simulateQ implementation work).run before) :=
  (QueryImpl.simulateQ_mapStateTBase_run
    (CellService.impl crypto world stop + CellService.coins) implementation work before).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret_query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeInterpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeInterpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_interpret_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_interpret_query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_interpret_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_interpret_program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret_query_run includes [
  QueryImpl.flattenStateT,
  QueryImpl.mapStateTBase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.interpret_program_run includes [
  QueryImpl.simulateQ_mapStateTBase_run,
  OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_interpret_program_run includes [
  QueryImpl.simulateQ_mapStateTBase_run]
