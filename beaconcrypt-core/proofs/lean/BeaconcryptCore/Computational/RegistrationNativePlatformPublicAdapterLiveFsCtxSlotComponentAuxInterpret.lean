-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentSigning
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotAuxInterpret

/-! The component interpreter retains every changing auxiliary coordinate, complete Word and complete CTX state through exact existing full-run transports. The native and literal-lift transports are reused unchanged; concrete source laws and supported-prefix facts remain internal to the actual callbacks. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable {ι : Type} {spec : OracleSpec ι} {S A : Type}

/-- Interpret actual cell/CTX work with the full extra-state/Word/CTX association retained. -/
noncomputable def interpret (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT S (ServiceM n source P KemSK))) :
    QueryImpl spec (StateT ((S × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  ((Component.source decode ctxCrypto key).mapStateTBase
    ((evaluateCells crypto world stop direction ordinal).mapStateTBase impl.flattenStateT)).flattenStateT

/-- One interpreted query keeps its actual local state, complete Word and complete CTX poststate. -/
theorem query_run (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT S (ServiceM n source P KemSK)))
    (query : spec.Domain) (localState : S) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (interpret decode ctxCrypto key crypto world stop direction ordinal impl query).run ((localState, before), ctx) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            (((impl query).run localState).run before))).run ctx := by
  simp only [interpret, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_mk,
    simulateQ_map, StateT.run_map, Functor.map_map]

/-- Every adaptive interpreted program retains the full changing local, Word and CTX state. -/
theorem program_run (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT S (ServiceM n source P KemSK))) (work : OracleComp spec A)
    (localState : S) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (interpret decode ctxCrypto key crypto world stop direction ordinal impl) work).run ((localState, before), ctx) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            (((simulateQ impl work).run localState).run before))).run ctx := by
  unfold interpret
  rw [OracleComp.simulateQ_flattenStateT_run]
  rw [← QueryImpl.simulateQ_mapStateTBase_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  rw [OracleComp.simulateQ_flattenStateT_run]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.interpret includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  QueryImpl.mapStateTBase,
  QueryImpl.flattenStateT]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run includes [
  OracleComp.simulateQ_flattenStateT_run,
  QueryImpl.simulateQ_mapStateTBase_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.interpret excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]
