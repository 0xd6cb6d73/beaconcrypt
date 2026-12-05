-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialSampling
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The shared initializer's hidden half becomes lineage index zero without exposing it to the handle client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle Kernel interpret nativeKernel)
open RawCtxChainInterpretation (mapChains)

/-- The selected half stays opaque as lineage zero; only the independently retained opposite half may be known. -/
def slot : RawCtxSelectedChain.Slot → Handle
  | .hidden => .lineage 0
  | .known chain => .known chain

/-- World-zero interpretation agrees exactly on each initializer slot. -/
theorem slot_source (source : FixedHkdfSha512NoSaltSource) (target : RootOutput) (value : RawCtxSelectedChain.Slot) :
    interpret source target [] (slot value) = RawCtxSelectedChain.interpret (RawCtxFreshChainCut.concreteChain target) value := by
  cases value <;> rfl

def kernel (value : RawCtxSelectedChain.Kernel) : Kernel := mapChains slot slot value

/-- The whole initialized kernel, including counters and cached slots, is preserved by the slot conversion. -/
theorem kernel_source (source : FixedHkdfSha512NoSaltSource) (target : RootOutput) (value : RawCtxSelectedChain.Kernel) :
    nativeKernel source target [] (kernel value) = RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target) value := by
  cases value
  simp only [kernel, nativeKernel, RawCtxSelectedChain.nativeKernel, mapChains, slot_source]

/-- The retained half initializes the same handle-only kernel in either source role and either selected direction. -/
noncomputable def selectedInitial (second beacon : Bool) (other : RootOutput) : RustM Kernel :=
  kernel <$> RawCtxInitialSentinelSampler.labelInitial second beacon other

/-- The exact actual initial64 constructor is the private handle constructor, with no extra draw or caller source premise. -/
theorem initial_source (source : FixedHkdfSha512NoSaltSource) (request : RawCtxInitializedKdfFamily.InitialRequest)
    (second : Bool) (other target : RootOutput) :
    RawCtxSelectedInitialConstructor.from64 request (RawCtxInitialSentinelSampler.join second other target) =
      nativeKernel source target [] <$> selectedInitial second request.1 other := by
  rw [RawCtxInitialSentinelSampler.constructor]
  simp only [selectedInitial, Functor.map_map, kernel_source]

/-- A target-free continuation sees only the retained opposite half and opaque initial kernel; the world evaluates the hidden-target event after it returns. -/
theorem sampled_target_free {Context Result : Type} (prior : ProbComp Context) (second beacon : Context → Bool)
    (work : Context → RootOutput → RustM Kernel → ProbComp Result) (event : Context → RootOutput → Result → Bool) :
    EvalDistEq
      (do let context ← prior
          let output ← $ᵗ HmacBlock
          let halves := RawCtxInitialChildSecrecy.parts (second context) output
          let result ← work context halves.1 (selectedInitial (second context) (beacon context) halves.1)
          pure (event context halves.2 result))
      (do let context ← prior
          let other ← $ᵗ RootOutput
          let result ← work context other (selectedInitial (second context) (beacon context) other)
          let target ← $ᵗ RootOutput
          pure (event context target result)) := by
  refine EvalDistEq.bind_right prior fun context => ?_
  refine (RawCtxInitialChildSecrecy.parts_observed (second context) (fun other target => do
    let result ← work context other (selectedInitial (second context) (beacon context) other)
    pure (event context target result))).trans ?_
  exact EvalDistEq.bind_right ($ᵗ RootOutput) fun other =>
    evalSPMF_sample_comm ($ᵗ RootOutput) (work context other (selectedInitial (second context) (beacon context) other))
      (fun target result => pure (event context target result))


/-- The real initial64 constructor and full world event share one draw while the opaque client runs without the selected half. -/
theorem sampled_native_source {Context Result : Type} (source : FixedHkdfSha512NoSaltSource)
    (prior : ProbComp Context) (request : Context → RawCtxInitializedKdfFamily.InitialRequest) (second : Context → Bool)
    (work : Context → RootOutput → RustM Kernel → ProbComp Result)
    (event : Context → HmacBlock → RustM ConcreteRatchetKernel → Result → Bool) :
    EvalDistEq
      (do let context ← prior
          let output ← $ᵗ HmacBlock
          let halves := RawCtxInitialChildSecrecy.parts (second context) output
          let result ← work context halves.1 (selectedInitial (second context) (request context).1 halves.1)
          pure (event context output (RawCtxSelectedInitialConstructor.from64 (request context) output) result))
      (do let context ← prior
          let other ← $ᵗ RootOutput
          let result ← work context other (selectedInitial (second context) (request context).1 other)
          let target ← $ᵗ RootOutput
          pure (event context (RawCtxInitialSentinelSampler.join (second context) other target)
            (nativeKernel source target [] <$> selectedInitial (second context) (request context).1 other) result)) := by
  refine EvalDistEq.bind_right prior fun context => ?_
  have separated := RawCtxInitialChildSecrecy.parts_observed (second context) (fun other target => do
    let result ← work context other (selectedInitial (second context) (request context).1 other)
    pure (event context (RawCtxInitialSentinelSampler.join (second context) other target)
      (nativeKernel source target [] <$> selectedInitial (second context) (request context).1 other) result))
  have left : EvalDistEq
      (do let output ← $ᵗ HmacBlock
          let halves := RawCtxInitialChildSecrecy.parts (second context) output
          let result ← work context halves.1 (selectedInitial (second context) (request context).1 halves.1)
          pure (event context output (RawCtxSelectedInitialConstructor.from64 (request context) output) result))
      (do let other ← $ᵗ RootOutput
          let target ← $ᵗ RootOutput
          let result ← work context other (selectedInitial (second context) (request context).1 other)
          pure (event context (RawCtxInitialSentinelSampler.join (second context) other target)
            (nativeKernel source target [] <$> selectedInitial (second context) (request context).1 other) result)) := by
    simpa only [RawCtxInitialSentinelSampler.join_parts, ← initial_source] using separated
  refine left.trans ?_
  exact EvalDistEq.bind_right ($ᵗ RootOutput) fun other =>
    evalSPMF_sample_comm ($ᵗ RootOutput) (work context other (selectedInitial (second context) (request context).1 other))
      (fun target result => pure (event context (RawCtxInitialSentinelSampler.join (second context) other target)
        (nativeKernel source target [] <$> selectedInitial (second context) (request context).1 other) result))


/-- Both role and selected-half orientations construct their private kernel without a success premise. -/
theorem initial_total (second beacon : Bool) (other : RootOutput) : ∃ result, selectedInitial second beacon other = .ok result := by
  cases second <;> cases beacon <;> exact ⟨_, rfl⟩

noncomputable def initialKernel (second beacon : Bool) (other : RootOutput) : Kernel :=
  (initial_total second beacon other).choose

theorem initialKernel_exact (second beacon : Bool) (other : RootOutput) :
    selectedInitial second beacon other = .ok (initialKernel second beacon other) :=
  (initial_total second beacon other).choose_spec

/-- The original initializer produces exactly the interpreted private kernel in either direction. -/
theorem initial_native (source : FixedHkdfSha512NoSaltSource) (request : RawCtxInitializedKdfFamily.InitialRequest)
    (second : Bool) (other target : RootOutput) :
    RawCtxSelectedInitialConstructor.from64 request (RawCtxInitialSentinelSampler.join second other target) =
      .ok (nativeKernel source target [] (initialKernel second request.1 other)) := by
  rw [initial_source, initialKernel_exact]
  rfl

#guard_full_output_values initial_native includes [initial_source, initialKernel_exact]
#guard_full_output_values sampled_native_source includes [initial_source, RawCtxInitialChildSecrecy.parts_observed,
  RawCtxInitialSentinelSampler.join_parts]
#guard_full_output_values initial_source includes [RawCtxInitialSentinelSampler.constructor, kernel_source]
#guard_full_output_values sampled_target_free includes [RawCtxInitialChildSecrecy.parts_observed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.slot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.slot_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.slot_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.selectedInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.selectedInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.sampled_target_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.sampled_target_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.sampled_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.sampled_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initialKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initialKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initialKernel_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initialKernel_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialBridge.initial_native
