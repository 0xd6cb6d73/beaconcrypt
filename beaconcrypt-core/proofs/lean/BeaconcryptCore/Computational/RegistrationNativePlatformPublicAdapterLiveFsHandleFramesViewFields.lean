-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesLowInvariant
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReadsKernel
/-! The public view preserves original parsed count, physical-owner depth, roster and exact retained-token roots. Token restoration uses source reference occurrences and keeps absent or consumed tokens absent. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

theorem view_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : NativeH n source P) :
    mapView (CellService.realize crypto (CellService.ofRoot crypto root)) (viewH before) =
      sourceView (renderNative crypto root before).1 := by
  unfold mapView viewH sourceView
  congr 1
  · funext scope
    simp only [RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientKernel,
      RegistrationNativePlatformPublicAdapterLiveFsHandleReads.kernel_source (KemSK := Unit) crypto root before,
      Option.map_map, Function.comp_def]
    rfl
  · funext handle
    cases found : before.server.sessions[handle]? with
    | none =>
        simp [RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot, renderNative,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, found]
    | some entry =>
        cases entry <;>
          simp [RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot, renderNative,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native, found]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.view_source
