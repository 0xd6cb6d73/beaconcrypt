-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInterpret

/-! Extra local state, the complete Word and the entire CTX source state retain their actual reached values under the existing VCVio full-run transports. These equations only reassociate actual computations. Concrete query source laws and initialized invariants remain internally supplied by their callers. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable {ι : Type} {spec : OracleSpec ι} {S A : Type}

/-- Lifting into one extra local state retains both actual reached states and the complete reply. -/
theorem nested_lift_run {BaseState Local Value : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : StateT BaseState m Value) (localState : Local) (before : BaseState) :
    ((StateT.lift work : StateT Local (StateT BaseState m) Value).run localState).run before =
      (fun result => ((result.1, localState), result.2)) <$> work.run before := by
  rw [StateT.run_lift, StateT.run_bind]
  simp only [StateT.run_pure, bind_pure_comp]

/-- Interpret actual cell/CTX work with the full extra-state/Word/CTX association retained. -/
noncomputable def interpret (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT S (ServiceM n source P KemSK))) :
    QueryImpl spec (StateT ((S × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  ((Known.source real decode ctxCrypto key).mapStateTBase
    ((evaluateCells crypto world stop direction ordinal).mapStateTBase impl.flattenStateT)).flattenStateT

/-- One interpreted query keeps its actual local state, complete Word and complete CTX poststate. -/
theorem query_run (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT S (ServiceM n source P KemSK)))
    (query : spec.Domain) (localState : S) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (interpret real decode ctxCrypto key crypto world stop direction ordinal impl query).run ((localState, before), ctx) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            (((impl query).run localState).run before))).run ctx := by
  simp only [interpret, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_mk,
    simulateQ_map, StateT.run_map, Functor.map_map]

/-- Every adaptive interpreted program retains the full changing local, Word and CTX state. -/
theorem program_run (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT S (ServiceM n source P KemSK))) (work : OracleComp spec A)
    (localState : S) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (interpret real decode ctxCrypto key crypto world stop direction ordinal impl) work).run ((localState, before), ctx) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            (((simulateQ impl work).run localState).run before))).run ctx := by
  unfold interpret
  rw [OracleComp.simulateQ_flattenStateT_run]
  rw [← QueryImpl.simulateQ_mapStateTBase_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  rw [OracleComp.simulateQ_flattenStateT_run]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]

/-- Interpret the actual native callbacks while retaining their full extra-state/Word association. -/
noncomputable def nativeInterpret (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat)
    (impl : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)))) :
    QueryImpl spec (StateT (S × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ProbComp) :=
  (CellService.impl crypto world stop + CellService.coins).mapStateTBase impl.flattenStateT

/-- One native interpreted query retains the actual extra state and complete reached Word. -/
theorem native_query_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat)
    (impl : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))))
    (query : spec.Domain) (localState : S)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeInterpret crypto world stop impl query).run (localState, before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins) (((impl query).run localState).run before) := by
  simp only [nativeInterpret, QueryImpl.mapStateTBase, QueryImpl.flattenStateT, StateT.run_mk, simulateQ_map]

/-- Every native adaptive program retains its complete changing lower Word and actual local state. -/
theorem native_program_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat)
    (impl : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)))) (work : OracleComp spec A) (localState : S)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (simulateQ (nativeInterpret crypto world stop impl) work).run (localState, before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins) (((simulateQ impl work).run localState).run before) := by
  unfold nativeInterpret
  rw [← QueryImpl.simulateQ_mapStateTBase_run, OracleComp.simulateQ_flattenStateT_run]
  simp only [bind_pure_comp, simulateQ_map]

/-- Literal lifting leaves only the added local coordinate untouched; all effects in the arbitrary base monad remain actual. -/
theorem lift_program_run {ι' : Type} {spec' : OracleSpec ι'} {Local Value : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec' m) (work : OracleComp spec' Value) (localState : Local) :
    (simulateQ (fun query => (StateT.lift (impl query) : StateT Local m _)) work).run localState =
      (fun value => (value, localState)) <$> simulateQ impl work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query work ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, map_bind]
      apply bind_congr
      intro reply
      exact ih reply

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nativeInterpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nativeInterpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.lift_program_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.lift_program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.interpret includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells,
  QueryImpl.mapStateTBase,
  QueryImpl.flattenStateT]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.program_run includes [
  OracleComp.simulateQ_flattenStateT_run,
  QueryImpl.simulateQ_mapStateTBase_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run includes [
  OracleComp.simulateQ_flattenStateT_run,
  QueryImpl.simulateQ_mapStateTBase_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.lift_program_run includes [
  simulateQ_spec_query]
