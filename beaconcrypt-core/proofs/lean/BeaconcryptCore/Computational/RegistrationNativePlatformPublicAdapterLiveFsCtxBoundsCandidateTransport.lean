-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsRecordCandidates
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyBounds

/-! Approved generic candidate accounting transports an explicit client-family bound on ALL raw results. SlotClient is unchanged; concrete record candidates have their internally derived six-per-read bound. The checked interpreter can only restrict the same raw support, and probes add one hash per candidate without changing the other resources. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds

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
variable (direction : Direction) (depth : Nat)
variable (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)

/-- Generic raw candidate accounting uses the approved explicit family count, with no event filter and no stronger SlotClient. Concrete endpoints supply this property internally. -/
theorem cands_slot_of (qProbe : Nat)
    (count : ∀ result ∈ support (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth), (candsOf cands result).length ≤ qProbe) :
    ∀ result ∈ support (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth), (candsOf cands result).length ≤ qProbe := count

/-- The SAME raw candidate count holds on the original checked key-retaining joint, including startup None and either direction at depth zero. -/
theorem cands_joint_of (qProbe : Nat)
    (count : ∀ result ∈ support (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth), (candsOf cands result).length ≤ qProbe) :
    ∀ result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint ctxDecode setup.source.crypto
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction depth)), (candsOf cands result.2).length ≤ qProbe := by
  intro result supported
  unfold RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint at supported
  obtain ⟨key, _key, continued⟩ := mem_support_bind_peel _ _ supported
  obtain ⟨reached, actual, returned⟩ := mem_support_bind_peel _ _ continued
  have same := eq_of_mem_support_pure _ returned
  subst result
  apply cands_slot_of configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
    direction depth cands qProbe count
  apply OracleComp.support_simulateQ_run'_subset
    (AdaptiveCtxDynamicKnownKeys.sourceImpl true ctxDecode setup.source.crypto key) _ AdaptiveCtxDynamicKnownKeys.initialSource
  rw [StateT.run'_eq, support_map]
  exact ⟨reached, actual, rfl⟩

/-- The actual probe suffix charges the explicit qProbe family count and retains the original decision unchanged. This is an internal run-bound transport, not an endpoint caller budget. -/
theorem probing_hash_of (qHashRun qProbe : Nat)
    (decision : Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) → Bool)
    (runBound : (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth).IsQueryBoundP HashRoute qHashRun)
    (count : ∀ result ∈ support (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore direction depth), (candsOf cands result).length ≤ qProbe) :
    (RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient
      (ctxRunOf (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore direction depth) (candsOf cands) decision).IsQueryBoundP HashRoute (qHashRun + qProbe) :=
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound _ _ _ _ _ runBound
    (cands_slot_of configuration target rootIndex identityIndex identifier rng previous upper work upperBefore
      direction depth cands qProbe count)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.probing_hash_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.probing_hash_of

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_joint_of includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot_of,
  OracleComp.support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.probing_hash_of includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot_of,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound]
