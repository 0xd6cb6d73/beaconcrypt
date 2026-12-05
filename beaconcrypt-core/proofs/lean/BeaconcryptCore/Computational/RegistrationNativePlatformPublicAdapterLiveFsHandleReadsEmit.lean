-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-! The root-capable directional read emitter returns the exact production chain at stop zero. The proof leaves the executable emitter and all source routing unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem emit_zero (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (handle : Handle) :
    simulateQ (CellService.worldZero crypto root) (emitHandleH (source := source) (KemSK := KemSK) handle) =
      pure (.value (some (.chain (CellService.realize crypto (CellService.ofRoot crypto root) handle)))) := by
  cases handle <;> simp [emitHandleH, CellService.worldZero, CellService.impl, CellService.realize,
    CellService.ofRoot, simulateQ_bind]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.emit_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads.emit_zero
