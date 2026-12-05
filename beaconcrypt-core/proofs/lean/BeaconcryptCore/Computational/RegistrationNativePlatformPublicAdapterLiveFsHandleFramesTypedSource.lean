-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTypedCore
/-! All five actual typed frame callbacks project their complete source execution and retain the existing per-call observation list. Original literal callbacks generate no new root observation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots (projectObserved lift_observed_run)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

private theorem typed_coin_ast (coin : unifSpec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inl coin) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.world (.inl coin)))) := rfl

private theorem typed_hash_ast (bytes : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inr (.hash bytes)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.world (.inr (.hash bytes))))) := rfl

private theorem typed_hmac_ast (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire (.inr (.hmac key message)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.WordSpec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr (key, message))) := rfl

theorem typed_frame_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (frame : TypedFrame query)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((typedH cfg index exposed query).run before) =
      (fun actual => (actual.1, ((projectObserved cfg.setup.source root before).1, actual.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed)
          (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
            RegistrationNativeConcreteCodec.wire query)).run (projW cfg.setup.source root before.2) := by
  cases query with
  | inl coin =>
      have compared := congrArg (fun run => (fun actual =>
        (actual.1, ((projectObserved cfg.setup.source root before).1, actual.2))) <$> run)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.coin_leaf_source cfg index root exposed coin before.2)
      simp only [typedH, beaconCoinsH, lift_observed_run, simulateQ_map, Functor.map_map,
        projectObserved, Prod.map_def, id_eq, typed_coin_ast, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord] at compared ⊢
      convert compared using 1
      all_goals rfl
  | inr command =>
      cases command with
      | create edPin mlPin keyId =>
          have compared := congrArg (fun run => (fun actual =>
            (actual.1, ((projectObserved cfg.setup.source root before).1, actual.2))) <$> run)
            (create_source cfg index root exposed RegistrationNativeConcreteCodec.wire edPin mlPin keyId before.2)
          simp only [typedH, lift_observed_run, simulateQ_map, Functor.map_map,
            projectObserved, Prod.map_def, id_eq] at compared ⊢
          convert compared using 1
          all_goals rfl
      | bundle owner =>
          have compared := congrArg (fun run => (fun actual =>
            (actual.1, ((projectObserved cfg.setup.source root before).1, actual.2))) <$> run)
            (bundle_source cfg index root exposed RegistrationNativeConcreteCodec.wire owner before.2)
          simp only [typedH, lift_observed_run, simulateQ_map, Functor.map_map,
            projectObserved, Prod.map_def, id_eq] at compared ⊢
          convert compared using 1
          all_goals rfl
      | hmac key message =>
          simp only [typedH, StateT.run_pure, simulateQ_pure, map_pure, typed_hmac_ast, simulateQ_spec_query,
            projectObserved, Prod.map_def, id_eq]
          simp only [hmac_source cfg index root exposed key message, map_pure]
      | hash bytes =>
          have compared := congrArg (fun run => (fun actual =>
            (actual.1, ((projectObserved cfg.setup.source root before).1, actual.2))) <$> run)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.hash_leaf_source cfg index root exposed bytes before.2)
          simp only [typedH, lift_observed_run, simulateQ_map, Functor.map_map,
            projectObserved, Prod.map_def, id_eq, typed_hash_ast, simulateQ_spec_query,
            RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord] at compared ⊢
          convert compared using 1
          all_goals rfl
      | _ => cases frame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_frame_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_frame_source
