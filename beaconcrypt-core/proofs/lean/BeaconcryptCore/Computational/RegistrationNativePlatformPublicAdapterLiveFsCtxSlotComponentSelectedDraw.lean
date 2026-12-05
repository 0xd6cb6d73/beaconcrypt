-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCellIndependence
import BeaconcryptCore.Computational.PqxdhFinalMaterialKeySplit

/-! The existing complete76 sampling identity supplies the CTX challenger's uniform32 key after the SAME nonce12 and next32. Exact selected-world compilation independence then keeps every complete native/upper/counter/source coordinate. This is the local eager-draw joint law, before actual startup and two-direction world averaging. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
open CellIndependence (withResponse)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A J U : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget} {upperSpec : OracleSpec J}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (prior : List FullOutput)
variable (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : OracleComp upperSpec A) (upperBefore : U)
variable (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)

/-- The SAME selected uniform full76 response gives the challenger's independent uniform key after its retained nonce/next coordinates, with the ENTIRE actual World/Word/counter/source result kept jointly. No key inequality, final event, caller source or upper discipline condition is required. -/
theorem joint_full :
    EvalDistEq
      (do let output ← $ᵗ FullOutput
          let selectedWorld := withResponse world direction prior output
          let selectedKey := CellService.keyAt cfg.setup.source selectedWorld (direction, prior.length)
          (fun result => (selectedWorld, (selectedKey, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto selectedKey)
              (ClientRun.ctxRunFull cfg rootIndex target selectedWorld stop direction prior.length
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result => (withResponse world direction prior (response key nonce next), (key, result))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRunFull cfg rootIndex target
                (withResponse world direction prior (response default nonce next)) stop direction prior.length
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have split := PqxdhFinalMaterialKeySplit.complete (fun output =>
    let selectedWorld := withResponse world direction prior output
    let selectedKey := CellService.keyAt cfg.setup.source selectedWorld (direction, prior.length)
    (fun result => (selectedWorld, (selectedKey, result))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto selectedKey)
        (ClientRun.ctxRunFull cfg rootIndex target selectedWorld stop direction prior.length
          upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource)
  apply split.trans
  apply EvalDistEq.bind_right
  intro nonce
  apply EvalDistEq.bind_right
  intro next
  apply EvalDistEq.bind_right
  intro key
  change EvalDistEq
    ((fun result => (withResponse world direction prior (response key nonce next),
        (CellService.keyAt cfg.setup.source (withResponse world direction prior (response key nonce next))
          (direction, prior.length), result))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source (withResponse world direction prior (response key nonce next)) (direction, prior.length)))
        (ClientRun.ctxRunFull cfg rootIndex target (withResponse world direction prior (response key nonce next))
          stop direction prior.length upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource) _
  rw [CellIndependence.key_at, CellIndependence.full_run cfg rootIndex target world stop direction prior key default nonce next
    upper work upperBefore previous ready]

/-- Mapping the ONE complete joint law gives exactly the selected key paired with the actual full upper result/state. This explicit marginal does not reconstruct a joint from separate output laws. -/
theorem joint :
    EvalDistEq
      (do let output ← $ᵗ FullOutput
          let selectedWorld := withResponse world direction prior output
          let selectedKey := CellService.keyAt cfg.setup.source selectedWorld (direction, prior.length)
          (fun result : (A × U) × AdaptiveCtxDynamicKnownKeys.SourceState => (selectedKey, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto selectedKey)
              (ClientRun.ctxRun cfg rootIndex target selectedWorld stop direction prior.length
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result : (A × U) × AdaptiveCtxDynamicKnownKeys.SourceState => (key, result.1)) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRun cfg rootIndex target
                (withResponse world direction prior (response default nonce next)) stop direction prior.length
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have whole := joint_full cfg rootIndex target world stop direction prior upper work upperBefore previous ready
  have mapped := whole.map (fun result : CellService.World × (RootOutput × (((A × (U × State n source P KemSK)) × Nat) × AdaptiveCtxDynamicKnownKeys.SourceState)) =>
    (result.2.1, (result.2.2.1.1.1, result.2.2.1.1.2.1)))
  simpa only [map_bind, ClientRun.ctxRun, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

/-- The same complete joint also retains the actual sampled World for every later private root/lineage event observation, while the compiled CTX program uses its proved key-independent presentation. -/
theorem joint_world :
    EvalDistEq
      (do let output ← $ᵗ FullOutput
          let selectedWorld := withResponse world direction prior output
          let selectedKey := CellService.keyAt cfg.setup.source selectedWorld (direction, prior.length)
          (fun result : (A × U) × AdaptiveCtxDynamicKnownKeys.SourceState => (selectedWorld, (selectedKey, result.1))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto selectedKey)
              (ClientRun.ctxRun cfg rootIndex target selectedWorld stop direction prior.length
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource)
      (do let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result : (A × U) × AdaptiveCtxDynamicKnownKeys.SourceState =>
              (withResponse world direction prior (response key nonce next), (key, result.1))) <$>
            (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
              RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
              (ClientRun.ctxRun cfg rootIndex target
                (withResponse world direction prior (response default nonce next)) stop direction prior.length
                upper work upperBefore previous ready)).run AdaptiveCtxDynamicKnownKeys.initialSource) := by
  have whole := joint_full cfg rootIndex target world stop direction prior upper work upperBefore previous ready
  have mapped := whole.map (fun result : CellService.World × (RootOutput × (((A × (U × State n source P KemSK)) × Nat) × AdaptiveCtxDynamicKnownKeys.SourceState)) =>
    (result.1, (result.2.1, (result.2.2.1.1.1, result.2.2.1.1.2.1))))
  simpa only [map_bind, ClientRun.ctxRun, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_world

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_full includes [
  BeaconcryptCore.Computational.PqxdhFinalMaterialKeySplit.complete,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.key_at,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.full_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_full,
  EvalDistEq.map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_world includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SelectedDraw.joint_full,
  EvalDistEq.map]
