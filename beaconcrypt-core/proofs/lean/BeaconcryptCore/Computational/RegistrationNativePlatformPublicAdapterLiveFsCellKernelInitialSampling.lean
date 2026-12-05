-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial
import BeaconcryptCore.Computational.PqxdhInitialSelectedService
import BeaconcryptCore.Computational.RawCtxInitialChildSecrecy
import BeaconcryptCore.Computational.PqxdhInitialAliasEvent
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! One uniform shared initializer cell is separated into the retained other half and the hidden target half before the same adaptive labelled client. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open PqxdhCorrelatedExpand PqxdhCorrelatedExtractFamily
variable {Context Result : Type}

/-- Both orientations of a single uniform initial64 draw separate into a retained half and an independent hidden half, for the same full adaptive labelled client and root cache. -/
theorem sampled_source (fixed : FixedHkdfSha512NoSaltSource) (prior : ProbComp Context)
    (selected : Context → Message) (second : Context → Bool)
    (client : Context → OracleComp PqxdhInitialLabelCompiler.Spec Result) (cache : RootOracle.QueryCache) :
    EvalDistEq
      (do let context ← prior
          let output ← $ᵗ HmacBlock
          (simulateQ (PqxdhInitialRootLabelService.labelledFull fixed (QueryImpl.ofLift unifSpec ProbComp)
            (selected context) (RawCtxSelectedInitialConstructor.response64 output)) (client context)).run cache)
      (do let context ← prior
          let other ← $ᵗ RootOutput
          let target ← $ᵗ RootOutput
          (simulateQ (PqxdhInitialSelectedService.reconstructed fixed (selected context) (second context) other target)
            (client context)).run cache) := by
  refine EvalDistEq.bind_right prior fun context => ?_
  have separated := RawCtxInitialChildSecrecy.parts_observed (second context) (fun other target =>
    (simulateQ (PqxdhInitialSelectedService.reconstructed fixed (selected context) (second context) other target)
      (client context)).run cache)
  simpa only [PqxdhInitialSelectedService.full_source, RawCtxInitialSentinelSampler.join_parts] using separated

/-- The selected half is independent of the retained opposite half and all context sampled before the shared initial cell. -/
theorem joint_separated (prior : ProbComp Context) (second : Context → Bool) :
    EvalDistEq (RawCtxInitialChildSecrecy.joint prior second) (RawCtxInitialChildSecrecy.separated prior) :=
  RawCtxInitialChildSecrecy.joint_separated prior second

/-- Equal-byte roots are reconciled by the existing value-consistent service; the coordinate/value mismatch is charged once per actual initializer request. -/
theorem alias_bound (fixed : FixedHkdfSha512NoSaltSource) (prior : ProbComp Context)
    (selected : Context → Message) (client : Context → OracleComp PqxdhInitialLabelCompiler.Spec Result)
    (event : Context → HmacBlock → (Result × RootOracle.QueryCache) → Bool) (qInitial : Nat)
    (bounded : ∀ context, (client context).IsQueryBoundP PqxdhInitialRootAliases.IsInitializer qInitial) :
    (PqxdhInitialAliasEvent.sourceGame fixed selected client event prior).boolDistance
      (PqxdhInitialAliasEvent.rightGame fixed selected client event prior) ≤ ((qInitial : ENNReal) / (2 ^ 256 : ENNReal)).toReal :=
  PqxdhInitialAliasEvent.bound fixed selected client event prior qInitial bounded


/-- The same full initializer event, including its actual output and final root cache, is sampled with only the other half given to the target-free service. -/
theorem sampled_event (fixed : FixedHkdfSha512NoSaltSource) (prior : ProbComp Context)
    (selected : Context → Message) (second : Context → Bool)
    (client : Context → OracleComp PqxdhInitialLabelCompiler.Spec Result)
    (event : Context → HmacBlock → (Result × RootOracle.QueryCache) → Bool) :
    EvalDistEq (PqxdhInitialAliasEvent.sourceGame fixed selected client event prior)
      (do let context ← prior
          let other ← $ᵗ RootOutput
          let target ← $ᵗ RootOutput
          event context (RawCtxInitialSentinelSampler.join (second context) other target) <$>
            (simulateQ (PqxdhInitialSelectedService.reconstructed fixed (selected context) (second context) other target)
              (client context)).run ∅) := by
  unfold PqxdhInitialAliasEvent.sourceGame
  refine EvalDistEq.bind_right prior fun context => ?_
  have separated := RawCtxInitialChildSecrecy.parts_observed (second context) (fun other target =>
    event context (RawCtxInitialSentinelSampler.join (second context) other target) <$>
      (simulateQ (PqxdhInitialSelectedService.reconstructed fixed (selected context) (second context) other target)
        (client context)).run ∅)
  simpa only [PqxdhInitialSelectedService.full_source, RawCtxInitialSentinelSampler.join_parts] using separated


noncomputable def separatedGame (fixed : FixedHkdfSha512NoSaltSource) (prior : ProbComp Context)
    (selected : Context → Message) (second : Context → Bool)
    (client : Context → OracleComp PqxdhInitialLabelCompiler.Spec Result)
    (event : Context → HmacBlock → (Result × RootOracle.QueryCache) → Bool) : ProbComp Bool := do
  let context ← prior
  let other ← $ᵗ RootOutput
  let target ← $ᵗ RootOutput
  event context (RawCtxInitialSentinelSampler.join (second context) other target) <$>
    (simulateQ (PqxdhInitialSelectedService.reconstructed fixed (selected context) (second context) other target)
      (client context)).run ∅

/-- The separated-half event and value-consistent event differ only by the explicit initializer-root alias charge. -/
theorem separated_alias_bound (fixed : FixedHkdfSha512NoSaltSource) (prior : ProbComp Context)
    (selected : Context → Message) (second : Context → Bool)
    (client : Context → OracleComp PqxdhInitialLabelCompiler.Spec Result)
    (event : Context → HmacBlock → (Result × RootOracle.QueryCache) → Bool) (qInitial : Nat)
    (bounded : ∀ context, (client context).IsQueryBoundP PqxdhInitialRootAliases.IsInitializer qInitial) :
    (separatedGame fixed prior selected second client event).boolDistance
      (PqxdhInitialAliasEvent.rightGame fixed selected client event prior) ≤ ((qInitial : ENNReal) / (2 ^ 256 : ENNReal)).toReal := by
  have equal := (sampled_event fixed prior selected second client event).prEvent_eq (fun result => result = true)
  have bound := alias_bound fixed prior selected client event qInitial bounded
  simpa only [separatedGame, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, equal] using bound

#guard_full_output_values separated_alias_bound includes [sampled_event, alias_bound]
#guard_full_output_values sampled_event includes [RawCtxInitialChildSecrecy.parts_observed,
  PqxdhInitialSelectedService.full_source, RawCtxInitialSentinelSampler.join_parts]
#guard_full_output_values sampled_source includes [RawCtxInitialChildSecrecy.parts_observed,
  PqxdhInitialSelectedService.full_source, RawCtxInitialSentinelSampler.join_parts]
#guard_full_output_values joint_separated includes [RawCtxInitialChildSecrecy.joint_separated]
#guard_full_output_values alias_bound includes [PqxdhInitialAliasEvent.bound, PqxdhInitialAliasBound.candidates_bound]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.sampled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.sampled_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.joint_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.joint_separated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.alias_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.alias_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.sampled_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.sampled_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.separatedGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.separatedGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.separated_alias_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling.separated_alias_bound
