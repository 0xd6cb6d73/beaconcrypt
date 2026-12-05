-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsObservations
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteChecked

/-! The concrete record client has at most six final candidates per public read on RAW CTX program support. Removing only interpretation layers transports the same supported full result to the generic-base observation theorem. Literal startup, its own Ready, one preparation, either direction and depth zero are all retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG ledgerG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open CtxRomAuth

private theorem simulate_supported {ι κ X : Type} {S : OracleSpec ι} {T : OracleSpec κ}
    (impl : QueryImpl S (OracleComp T)) (work : OracleComp S X) (result : X)
    (supported : result ∈ support (simulateQ impl work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa using supported
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at supported
    obtain ⟨answer, _head, rest⟩ := mem_support_bind_peel _ _ supported
    simp only [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer rest⟩

section Ready
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A : Type}
variable {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}

/-- The literal record continuation derives its history bound before any CTX interpreter is applied. All compiler, cell and full Word coordinates come from the same raw supported computation. -/
theorem record_ready_history
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (result : A × StateG CellService.Handle source KemSK)
    (supported : result ∈ support (ClientRun.ctxRun cfg rootIndex target world stop direction depth
      (ledgerG last cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val))
      (adversary ready.initial.public) RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH previous ready)) :
    result.2.history.observations.length ≤ qRead := by
  rw [ClientRun.ctxRun, support_map] at supported
  obtain ⟨full, reached, rfl⟩ := supported
  have compiled : full.1 ∈ support (simulateQ (evaluateCells cfg.setup.source world stop direction depth)
      (InitializedWord.clientWork cfg rootIndex target
        (ledgerG last cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val))
        (adversary ready.initial.public) RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH previous ready)) := by
    apply OracleComp.support_simulateQ_run'_subset Known.compiler _ 0
    rw [StateT.run'_eq, support_map]
    exact ⟨full, reached, rfl⟩
  have raw := simulate_supported (evaluateCells cfg.setup.source world stop direction depth) _ full.1 compiled
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH,
    List.length_nil, Nat.zero_add] using
    history_bound
      (wordQueries (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
      last cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val)
      (adversary ready.initial.public) qRead (respects ready.initial.public).2
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH,
        cold (RegistrationNativeKemServerState.project ready.initial.state, previous)) full.1 raw
end Ready

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A : Type}
variable {base : OracleSpec I}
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
variable {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat) (winning : Bool)

/-- On RAW challenger support, every actual candidate is charged to the original public read allowance. Startup refusal has the literal empty list; successful startup uses its own Ready and same prepared runtime. -/
theorem cands_slot (qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ∀ result ∈ support (ctxRun (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth winning),
      (ctxCands target index result).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  intro result supported
  unfold ctxRun ctxRunOf at supported
  obtain ⟨actual, _packet, continued⟩ := mem_support_bind_peel _ _ supported
  cases available : actual.val.1.ready with
  | none =>
    simp only [available, mem_support_pure_iff] at continued
    subst result
    exact Nat.zero_le _
  | some ready =>
    rw [available] at continued
    obtain ⟨prepared, _preparation, continued⟩ := mem_support_bind_peel _ _ continued
    obtain ⟨world, _world, continued⟩ := mem_support_bind_peel _ _ continued
    rw [slotReadyRun, support_map] at continued
    obtain ⟨point, reached, rfl⟩ := continued
    have observations := record_ready_history
      (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
        configuration ready.initial.created ready.initial.credential target prepared)
      index.val target bounds previous ready adversary qRead respects world
      (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth point reached
    have known := RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length [] point.2.history
    simp only [ctxCands, candsOf, RecordEvent.candidates, ClientReadSyntax.client_candidates,
      List.length_map, RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand]
    have disclosed : (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] point.2.history).length ≤
        6 * point.2.history.observations.length := by
      simpa only [List.length_nil, Nat.zero_add] using known
    exact disclosed.trans (Nat.mul_le_mul_left 6 observations)

/-- Interpreting the same raw challenger under the original checked source can restrict its support only. The retained key does not change the candidate list or its public bound. -/
theorem cands_joint (qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ∀ result ∈ support (ctxJoint (n := n) configuration target identityIndex identifier rng previous
      bounds adversary index direction depth winning),
      (ctxCands target index result.2).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  intro result supported
  unfold ctxJoint RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint at supported
  obtain ⟨key, _key, continued⟩ := mem_support_bind_peel _ _ supported
  obtain ⟨reached, actual, returned⟩ := mem_support_bind_peel _ _ continued
  have same := eq_of_mem_support_pure _ returned
  subst result
  apply cands_slot configuration target identityIndex identifier rng previous bounds adversary index direction depth winning qRead respects
  apply OracleComp.support_simulateQ_run'_subset
    (AdaptiveCtxDynamicKnownKeys.sourceImpl true ctxDecode setup.source.crypto key) _ AdaptiveCtxDynamicKnownKeys.initialSource
  rw [StateT.run'_eq, support_map]
  exact ⟨reached, actual, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_history includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.history_bound,
  OracleComp.support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_history]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot,
  OracleComp.support_simulateQ_run'_subset]
