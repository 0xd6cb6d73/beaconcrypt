-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWorldBeacon
/-! Server legacy installation retains the actual initialized Server, vacant assigned peer and unused role checks before resolving the original hidden slot. Its reached seeds, counters, metadata and one-use marker agree exactly. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (nativeServer)
variable {n : Nat}

theorem server_install_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (keyId : U64) (binding : PeerBinding) (ref : KernelRef n) (before : WorldH n) :
    Prod.map id (nativeWorld crypto root) <$>
      simulateQ (CellService.worldZero crypto root) ((installServerRefH keyId binding ref).run before) =
      (PqxdhRecordLiftWorld.installServer keyId binding ref).run (nativeWorld crypto root before) := by
  cases found : before.server with
  | none =>
      have missing : (nativeWorld crypto root before).server = none := by
        simp only [nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
          found, Option.map_none]
      simp only [installServerRefH, PqxdhRecordLiftWorld.installServer, StateT.run, found, missing,
        simulateQ_pure, map_pure]
      rfl
  | some saved =>
      let original := nativeServer (renderKernel crypto root) saved
      have located : (nativeWorld crypto root before).server = some original := by
        simp only [nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
          found, Option.map_some, original]
      have vacancy : original.records.server.peers keyId = none ↔ saved.records.server.peers keyId = none := by
        simp only [original, nativeServer, RawCtxGenericRoleStorage.nativeServer, Option.map_eq_none_iff]
      by_cases admitted : original.records.server.peers keyId = none ∧
          PqxdhRecordLiftWorld.Unused (nativeWorld crypto root before) .server ref
      · have allowed : ((saved.records.server.peers keyId).isNone && unusedH before .server ref) = true := by
          simpa only [unused_source crypto root before .server ref, Bool.and_eq_true,
            Option.isNone_iff_eq_none, decide_eq_true_eq, vacancy] using admitted
        simp only [installServerRefH, PqxdhRecordLiftWorld.installServer, StateT.run, found, located,
          ite_eq_left allowed, ite_eq_left admitted, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
        have resolved := resolve_source crypto root .server ref before
        dsimp only [StateT.run] at resolved
        conv_rhs => erw [← resolved]
        rw [bind_map_left]
        apply bind_congr
        intro result
        change pure (true, nativeWorld crypto root { markUsedH result.2 .server ref with
            server := some { saved with records := { saved.records with server := { saved.records.server with
              peers := Function.update saved.records.server.peers keyId
                (some ⟨binding.identity, result.1, binding.associatedArray saved.records.server.identity⟩) } } } }) =
          pure (true, { PqxdhRecordLiftWorld.markUsed (nativeWorld crypto root result.2) .server ref with
            server := some { original with records := { original.records with server := { original.records.server with
              peers := Function.update original.records.server.peers keyId
                (some ⟨binding.identity, renderKernel crypto root result.1,
                  binding.associatedArray original.records.server.identity⟩) } } } })
        rw [← mark_source crypto root result.2 .server ref]
        simp only [nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
          Option.map_some, server_update_source, original]
      · have denied : ¬ ((saved.records.server.peers keyId).isNone && unusedH before .server ref) = true := by
          simpa only [unused_source crypto root before .server ref, Bool.and_eq_true,
            Option.isNone_iff_eq_none, decide_eq_true_eq, vacancy] using admitted
        simp only [installServerRefH, PqxdhRecordLiftWorld.installServer, StateT.run, found, located,
          ite_eq_right denied, ite_eq_right admitted, simulateQ_pure, map_pure]
        rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.server_install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.server_install_source
