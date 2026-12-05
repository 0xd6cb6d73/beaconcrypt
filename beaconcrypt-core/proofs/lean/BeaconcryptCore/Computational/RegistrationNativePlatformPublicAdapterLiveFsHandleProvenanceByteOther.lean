-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceByteLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-! The observer view, disclosure and private KEM branches project to the complete original tagged byte Word/pin carrier. Their token tags are retained by the literal source syntax, with every original reply and poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem viewO_lift (root : RootOutput) (before : WordStateO n source P KemSK)
    (prior : InvW cfg.setup.hmac before.1) :
    Prod.map id (projectWordO cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordO cfg index target)
        (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) .view)).run before) =
      (taggedWordB cfg index target root .view).run (projectWordO cfg.setup.source root before) := by
  let decorate := fun result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View ratchet.RatchetChain × StateB n source P KemSK =>
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView before.2 result.1,
      ((result.2.1, before.2), result.2.2))
  calc
    _ = decorate <$> (Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((simulateQ (wordH cfg index target)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau (interp cfg root) .view)).run before.1)) := by
      simp only [tauG, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau,
        simulateQ_map, simulateQ_spec_query, StateT.run_map]
      simp only [wordO, StateT.run, simulateQ_map, Functor.map_map]
      congr 1
      funext result
      simp only [decorate, Prod.map_apply, id_eq, tagViewH_render, projectWordO]
      rfl
    _ = decorate <$> (wordB cfg index target root .view).run (projW cfg.setup.source root before.1) :=
      congrArg (fun work => decorate <$> work) (actual_word_lift cfg index target root .view before.1 prior)
    _ = _ := by
      convert (tagged_view_run cfg index target root (projW cfg.setup.source root before.1) before.2).symm using 1 <;> rfl

theorem readO_lift (root : RootOutput) (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : WordStateO n source P KemSK) (prior : InvW cfg.setup.hmac before.1) :
    Prod.map id (projectWordO cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordO cfg index target)
        (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) (.read transcript request))).run before) =
      (taggedWordB cfg index target root (.read transcript request)).run (projectWordO cfg.setup.source root before) := by
  let decorate := fun result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × StateB n source P KemSK =>
    (result.1, ((result.2.1, before.2), result.2.2))
  calc
    _ = decorate <$> (Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((simulateQ (wordH cfg index target)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau (interp cfg root) (.read transcript request))).run before.1)) := by
      simp only [tauG, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau, simulateQ_spec_query]
      simp only [wordO, StateT.run, simulateQ_map, Functor.map_map]
      rfl
    _ = decorate <$> (wordB cfg index target root (.read transcript request)).run (projW cfg.setup.source root before.1) :=
      congrArg (fun work => decorate <$> work) (actual_word_lift cfg index target root (.read transcript request) before.1 prior)
    _ = _ := by
      convert (tagged_read_run cfg index target root transcript request (projW cfg.setup.source root before.1) before.2).symm using 1 <;> rfl

theorem kemO_lift (root : RootOutput) (handle : Nat)
    (before : WordStateO n source P KemSK) (prior : InvW cfg.setup.hmac before.1) :
    Prod.map id (projectWordO cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordO cfg index target)
        (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) (.kem handle))).run before) =
      (taggedWordB cfg index target root (.kem handle)).run (projectWordO cfg.setup.source root before) := by
  let decorate := fun result : Option KemSK × StateB n source P KemSK =>
    (result.1, ((result.2.1, before.2), result.2.2))
  calc
    _ = decorate <$> (Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((simulateQ (wordH cfg index target)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau (interp cfg root) (.kem handle))).run before.1)) := by
      simp only [tauG, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau, simulateQ_spec_query]
      simp only [wordO, StateT.run, simulateQ_map, Functor.map_map]
      rfl
    _ = decorate <$> (wordB cfg index target root (.kem handle)).run (projW cfg.setup.source root before.1) :=
      congrArg (fun work => decorate <$> work) (actual_word_lift cfg index target root (.kem handle) before.1 prior)
    _ = _ := by
      convert (tagged_kem_run cfg index target root handle (projW cfg.setup.source root before.1) before.2).symm using 1 <;> rfl

theorem wordO_lift (root : RootOutput)
    (query : (VSpec RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.RootT
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ObsT source KemSK).Domain)
    (before : WordStateO n source P KemSK) (prior : InvW cfg.setup.hmac before.1) :
    Prod.map id (projectWordO cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordO cfg index target)
        (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) query)).run before) =
      (taggedWordB cfg index target root query).run (projectWordO cfg.setup.source root before) := by
  cases query with
  | view => exact viewO_lift cfg index target root before prior
  | low parsed query => exact lowO_lift cfg index target root parsed query before prior
  | read transcript request => exact readO_lift cfg index target root transcript request before prior
  | kem handle => exact kemO_lift cfg index target root handle before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.viewO_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.viewO_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.readO_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.readO_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.kemO_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.kemO_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_lift
