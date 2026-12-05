-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBeaconSource
/-! The actual Create controller has the exact original typed source program and complete reached state. Its own source-derived literal certificate discharges every permitted callback restriction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

theorem create_source (wire : RegistrationNativeWire.Wire)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge edPin mlPin keyId).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks wire
          (.inr (.create edPin mlPin keyId)))).run (projW cfg.setup.source root before) := by
  exact beacon_literal_source cfg index root exposed
    (RegistrationNativeBeaconFrontend.create cfg.setup source edPin mlPin keyId)
    (createScopeH cfg.setup edPin mlPin keyId) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.create_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.create_source
