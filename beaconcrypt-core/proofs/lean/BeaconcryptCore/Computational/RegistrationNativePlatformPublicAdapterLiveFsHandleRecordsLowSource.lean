-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsWordDispatch
/-! All four public record commands and both oversized-send forms reach the same original ambient record and complete private state. Exact raw conversion and empty per-call observations are kept through the unchanged indexed byte compiler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

private theorem typed_server_send_ast (key : U64) (plaintext : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inr (.serverSend key plaintext)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inl (.inr (.record (.inl (.inl (plaintext, key)))))) := rfl

private theorem typed_server_raw_ast (raw : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inr (.serverRaw raw)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inl (.inr (.record (.inl (.inr raw))))) := rfl

private theorem typed_beacon_send_ast (owner : Nat) (plaintext : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inr (.beaconSend owner plaintext)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inl (.inr (.record (.inr (owner, .inl plaintext))))) := rfl

private theorem typed_beacon_raw_ast (owner : Nat) (raw : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inr (.beaconRaw owner raw)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        (.inl (.inr (.record (.inr (owner, .inr raw))))) := rfl

omit primitives in
private theorem observe_ambient_run
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient
      (n := n) (source := source) (E := E)).Domain)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
      (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl query)).run past =
      (fun reply => (reply, past)) <$>
        ((RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
          (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query) :
          OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
            (n := n) (source := source) (E := E) (KemSK := KemSK)) _) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run, bind_pure_comp]

theorem low_ordinary_source (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .ordinary) (before : StateH n source P KemSK) :
    Prod.map (fun reply => (reply.1, toObs (interp cfg root) reply.2))
      (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((lowH cfg index parsed query).run before) =
      (byteExpand cfg index root (.inl (.inl (parsed, query)))).run (projW cfg.setup.source root before) := by
  rcases query with ((coin | command) | refused)
  · cases belongs
  · cases command <;> try cases belongs
    all_goals
      rw [byte_expand_low_run]
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
        RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, typedH, runObservedH_lift,
        typed_server_send_ast, typed_server_raw_ast, typed_beacon_send_ast, typed_beacon_raw_ast,
        simulateQ_map]
      rw [observe_ambient_run]
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
      erw [source_word_ambient]
      simp only [byteAmbient, StateT.run]
      conv_rhs => erw [← record_ambient_source cfg root _ before]
      simp only [Functor.map_map, Prod.map_def, id_eq, toObs, List.map_nil]
      rfl
  · cases refused
    all_goals
      rw [byte_expand_low_run]
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
        RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, typedH, runObservedH_lift,
        typed_server_send_ast, typed_beacon_send_ast,
        simulateQ_map]
      rw [observe_ambient_run]
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
      erw [source_word_ambient]
      simp only [byteAmbient, StateT.run]
      conv_rhs => erw [← record_ambient_source cfg root _ before]
      simp only [Functor.map_map, Prod.map_def, id_eq, toObs, List.map_nil]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_source
