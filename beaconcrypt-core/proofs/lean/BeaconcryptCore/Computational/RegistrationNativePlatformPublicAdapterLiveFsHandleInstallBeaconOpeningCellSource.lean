-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFirstCommitment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningCellRun
/-! The contextual cell derivation preserves the original old receive chain while replacing only the next chain and material. Its complete commitment continuation therefore equals the actual production response continuation at world zero. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)

noncomputable def renderChain (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (chain : ChainH) : ratchet.RatchetChain :=
  CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle chain)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

theorem first_cell_source
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (agreement : agreement.BeaconAgreement) (dummySend dummyReceive dummyNext : ratchet.RatchetChain)
    (dummyMaterial : ratchet.RatchetMaterial) (context : record.OpenFrameContext)
    (dummyTranscript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) (first second : ChainH)
    (found : initialChainsH cfg.setup.source (before.2.1.1.roots ready.reference) = some (first, second)) :
    Prod.map (renderOpenLocal cfg.setup.source root) (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((openingCellH cfg.setup wire ready
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
          (PqxdhServerAuthBeaconFirstOpening.opening dummySend dummyReceive dummyNext dummyMaterial context) dummyTranscript)).run
            owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((simulateQ (sourceBeaconRecords cfg wire)
          (firstCommitmentProgram (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready)
            (renderChain cfg.setup.source root second) (renderChain cfg.setup.source root first)
            (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response cfg.setup.source.crypto
              (RawCtxChainSend.nativeRequest (renderChain cfg.setup.source root first)))).1
            (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response cfg.setup.source.crypto
              (RawCtxChainSend.nativeRequest (renderChain cfg.setup.source root first)))).2 context)).run
                owners).run environment)).run (projectObserved cfg.setup.source root before) := by
  let continuation := fun derived : ratchet.RatchetChain × ratchet.RatchetMaterial =>
    (simulateQ (observedWord cfg index root exposed)
      (((simulateQ (sourceBeaconRecords cfg wire)
        (firstCommitmentProgram (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready)
          (renderChain cfg.setup.source root second) (renderChain cfg.setup.source root first)
          derived.1 derived.2 context)).run owners).run environment)).run
            (projectObserved cfg.setup.source root before)
  have step := congrArg (fun work => work >>= continuation) (chain_step_source cfg.setup.source root first)
  simp only [bind_map_left, pure_bind] at step
  change (simulateQ (cells cfg root) (chainStep first) >>= fun derived =>
      continuation (renderChain cfg.setup.source root derived.1, derived.2)) =
    continuation (RawCtxInterpretedReceive.decodeResponse
      (RawCtxSourceHkdf.response cfg.setup.source.crypto
        (RawCtxChainSend.nativeRequest (renderChain cfg.setup.source root first)))) at step
  rw [opening_cell_run, found]
  simp only [simulateQ_bind, map_bind]
  change _ = continuation (RawCtxInterpretedReceive.decodeResponse
    (RawCtxSourceHkdf.response cfg.setup.source.crypto
      (RawCtxChainSend.nativeRequest (renderChain cfg.setup.source root first))))
  rw [← step]
  apply bind_congr
  intro derived
  have compared := first_commitment_suffix_source cfg index root exposed wire roots ready
    second first derived.1 derived.2 context owners environment before
  change _ = continuation (renderChain cfg.setup.source root derived.1, derived.2) at compared
  cases built : openingTranscriptH
      (PqxdhServerAuthBeaconFirstOpening.opening second first derived.1 derived.2 context) derived.2 with
  | ok transcript =>
    simp only [built, continueOpenH] at compared
    exact compared
  | fail error =>
    simp only [built, continueOpenH, StateT.run_pure, simulateQ_pure, map_pure] at compared
    exact compared
  | div =>
    simp only [built, continueOpenH, StateT.run_pure, simulateQ_pure, map_pure] at compared
    exact compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.renderChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.renderChain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_cell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_cell_source
