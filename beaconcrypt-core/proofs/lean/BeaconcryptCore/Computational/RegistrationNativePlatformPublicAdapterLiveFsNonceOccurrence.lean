-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceStartupAllowance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteRecord

/-! The exact unfiltered CTX reuse flag stays false for the literal original startup and every actual upper Word client, at every directional cell including Server-to-Beacon position zero. Actual packet support internally supplies the cold invariant and one total lifetime budget; startup/preparation/World draws preserve the entire source and flag. The original record joint is a direct instance, with its same key/result/World and private flag. No final client invariant, cost, origin, nonce or source certificate is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth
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
variable (target : Session budget) (rootIndex identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (direction : Direction) (depth : Nat)

/-- Generic every-upper-client exclusion on the literal CTX run, hence every SlotClient, at ALL directional positions including Server-to-Beacon zero. -/
theorem seals_once_of (key : CtxKey) :
    ∀ result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered ctxDecode setup.source.crypto key)
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth)).run
        (AdaptiveCtxDynamicKnownKeys.initialSource, false)), result.2.2 = false := by
  intro result supported
  unfold ctxRunOf at supported
  rw [nonce_sampling_prefix] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨packet, _, supported⟩ := supported
  cases returned : packet.val.1.ready with
  | none =>
    simp only [returned, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | some ready =>
    simp only [returned] at supported
    rw [nonce_sampling_prefix] at supported
    simp only [mem_support_bind_iff] at supported
    obtain ⟨prepared, _, supported⟩ := supported
    rw [nonce_sampling_prefix] at supported
    simp only [mem_support_bind_iff] at supported
    obtain ⟨world, _, supported⟩ := supported
    let cfg := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared
    have ⟨held, unit⟩ := physical_packet_lifetime_start setup configuration.generator configuration.view previous
      identityIndex identifier rng packet ready returned rootIndex cfg.selected direction depth
    simp only [slotReadyRun, simulateQ_map, StateT.run_map] at supported
    obtain ⟨actual, entered, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact initialized_client_nonce_flag_of_initial_allowance cfg rootIndex target world (stopFrom direction depth)
      direction depth (upper ready.initial.public) (work ready.initial.public) (upperBefore ready.initial.public)
      previous ready held unit key actual entered

/-- The generic unfiltered joint preserves the exact same key, optional result/World and flag, which is false on every supported outcome. -/
theorem seals_once_joint_of :
    ∀ result ∈ support (jointUOf ctxDecode setup.source.crypto
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth)),
      result.2.2 = false := by
  intro result supported
  simp only [jointUOf, mem_support_bind_iff] at supported
  obtain ⟨key, _, actual, entered, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact seals_once_of configuration target rootIndex identityIndex identifier rng previous upper work upperBefore direction depth key actual entered

/-- The original record client's exact unfiltered CTX joint is the generic instance; its winning bit, key and returned World are unchanged. -/
theorem seals_once (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    ∀ result ∈ support (ctxJointU (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning),
      result.2.2 = false := by
  unfold ctxJointU ctxRun
  exact seals_once_joint_of configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_of

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_of includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_lifetime_start, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initialized_client_nonce_flag_of_initial_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_prefix]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_joint_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_joint_of

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_joint_of includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_of]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.seals_once_joint_of, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.recordUpper, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH]
