-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceWordAdaptive

/-! The literal initialized client is the same arbitrary upper Word AST with a pure full-result reassociation. Its complete Word/counter run and public output marginal therefore inherit one entering lifetime cap. The local nonce-flag bridge uses that same client and discharges the empty source internally; actual packet initialization must still supply the cold invariant and unit allowance, so no final caller certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A J U : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget} {upperSpec : OracleSpec J}
variable [AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
variable (upper : QueryImpl upperSpec (StateT U
  (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : OracleComp upperSpec A) (upperBefore : U)
variable (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)

/-- The actual full initialized client inherits one entering potential for any upper handler, syntax and private state. -/
theorem initialized_client_full_lifetime_bound
    (held : LifetimeInvariant rootIndex (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous))) :
    (Component.ClientRun.ctxRunFull cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready).IsQueryBoundP
      (fun query => selectedSealQuery query = true)
      (lifetimeAllowance direction ordinal cfg.selected (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous))) := by
  unfold Component.ClientRun.ctxRunFull
  rw [Component.InitializedWord.client_work_run]
  simp only [simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_word_program_lifetime_bound
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target world stop direction ordinal ((simulateQ upper work).run upperBefore)
    (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)) 0 held

/-- The explicit output projection removes only private result coordinates and preserves the same total selected-seal cap. -/
theorem initialized_client_lifetime_bound
    (held : LifetimeInvariant rootIndex (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous))) :
    (Component.ClientRun.ctxRun cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready).IsQueryBoundP
      (fun query => selectedSealQuery query = true)
      (lifetimeAllowance direction ordinal cfg.selected (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous))) := by
  unfold Component.ClientRun.ctxRun
  rw [isQueryBoundP_map_iff]
  exact initialized_client_full_lifetime_bound cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready held

/-- Internal local bridge: actual initialized client cap one and empty source imply its exact unfiltered sticky reuse flag is false. -/
theorem initialized_client_nonce_flag_of_initial_allowance
    (held : LifetimeInvariant rootIndex (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)))
    (unit : lifetimeAllowance direction ordinal cfg.selected (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)) ≤ 1)
    (key : CtxKey) (result : (A × U) × (AdaptiveCtxDynamicKnownKeys.SourceState × Bool))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
      (Component.ClientRun.ctxRun cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)).run
        (AdaptiveCtxDynamicKnownKeys.initialSource, false))) :
    result.2.2 = false := by
  exact nonce_single_seal_initial RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
    (Component.ClientRun.ctxRun cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready)
    ((initialized_client_lifetime_bound cfg rootIndex target world stop direction ordinal upper work upperBefore previous ready held).mono unit)
    result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_full_lifetime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_full_lifetime_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_full_lifetime_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_program_lifetime_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitializedWord.client_work_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_lifetime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_lifetime_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_lifetime_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_full_lifetime_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_nonce_flag_of_initial_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_nonce_flag_of_initial_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_nonce_flag_of_initial_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_lifetime_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_single_seal_initial]
