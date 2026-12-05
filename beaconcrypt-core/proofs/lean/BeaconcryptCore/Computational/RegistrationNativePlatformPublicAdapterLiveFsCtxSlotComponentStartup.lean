-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentSampling
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessGames

/-! Literal startup samples one physical packet and uses only its OWN returned Ready. Successful startup samples ONE original Prepared before the same client; absence is explicit. CTX startup uses existing ambient coins and preserves the complete source state. No caller Ready/source/body/coherence certificate or extra selected-key draw is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open CtxRomAuth
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A J U : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (rootIndex : Nat) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The original actual physical sampler already attaches support to the SAME raw packet; every field and None outcome remains. -/
noncomputable def packet :=
  RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng

/-- Erasing ONLY the attached support proof returns the SAME complete original physical draw, without conditioning or resampling. -/
theorem packet_erasure :
    Subtype.val <$> packet (n := n) configuration identityIndex identifier rng previous =
      RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
        setup configuration.generator configuration.view previous identityIndex identifier rng :=
  RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure
    setup configuration.generator configuration.view previous identityIndex identifier rng

/-- Native reference: ONE original startup, OWN Ready, ONE Prepared and SAME runtime/client. Public metadata is retained alongside the complete upper result/state; the native Word is erased only by this explicit final map. -/
noncomputable def native : ProbComp (Option (RegistrationNativeExperiment.Public × (A × U))) := do
  let actual ← packet configuration identityIndex identifier rng previous
  match actual.val.1.ready with
  | none => pure none
  | some ready => do
    let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
    let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared
    let result ← (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
        ((simulateQ (upper ready.initial.public) (work ready.initial.public)).run (upperBefore ready.initial.public))).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
          (RegistrationNativeKemServerState.project ready.initial.state, previous))))
    pure (some (ready.initial.public, result.1))

/-- CTX syntax performs the SAME actual startup/preparation with ambient coins before the literal component client; there is no selected key, interpreter or nonce admission argument. -/
noncomputable def ctx : OracleComp AdaptiveCtxDynamicKnownKeys.Spec
    (Option (RegistrationNativeExperiment.Public × (A × U))) := do
  let actual ← Sampling.sample (packet configuration identityIndex identifier rng previous)
  match actual.val.1.ready with
  | none => pure none
  | some ready => do
    let prepared ← Sampling.sample
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
    let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared
    let result ← ClientRun.ctxRun cfg rootIndex target world stop direction ordinal
      (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public) previous ready
    pure (some (ready.initial.public, result))

/-- The complete unfiltered CTX source run retains the SAME original startup/Prepared and entire reached source state, including explicit startup None. No success/body/Ready condition is assumed. -/
theorem ctx_run (key : CtxKey) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
      (ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore world stop direction ordinal)).run before =
      (do
        let actual ← packet configuration identityIndex identifier rng previous
        match actual.val.1.ready with
        | none => pure (none, before)
        | some ready => do
          let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
          let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
            configuration ready.initial.created ready.initial.credential target prepared
          (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
            RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
            (do let result ← ClientRun.ctxRun cfg rootIndex target world stop direction ordinal
                  (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public) previous ready
                pure (some (ready.initial.public, result)))).run before) := by
  unfold ctx
  rw [Sampling.prefix_source]
  congr 1
  funext actual
  cases actual.val.1.ready with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some ready => simp only [Sampling.prefix_source]

/-- The ENTIRE original startup/Prepared/CTX program is structurally independent of the selected eager key coordinate, in BOTH directions and for empty prior. All actual startup None branches, public metadata and adaptive work remain the SAME. -/
theorem ctx_key_independent (prior : List FullOutput) (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
        (CellIndependence.withResponse world direction prior (response key nonce next)) stop direction prior.length =
      ctx (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
        (CellIndependence.withResponse world direction prior (response key' nonce next)) stop direction prior.length := by
  unfold ctx
  congr 1
  funext actual
  cases actual.val.1.ready with
  | none => rfl
  | some ready =>
    dsimp only
    congr 1
    funext prepared
    rw [CellIndependence.run]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet_erasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_key_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_key_independent

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.sample]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet_erasure includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.packet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientRun.ctxRun,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.prefix_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx_key_independent includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Startup.ctx excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt]
