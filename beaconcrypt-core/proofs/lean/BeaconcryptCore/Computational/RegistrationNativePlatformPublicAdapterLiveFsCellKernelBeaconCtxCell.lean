-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx
/-! The Beacon first opening obtains a key-free selected-or-known material slot from its actual lineage cell. The selected key and chain bytes remain inside the private source interpretations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (Kernel keyAt slotAt)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed)

abbrev Spec := RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec + AdaptiveCtxDynamicKnownKeys.Spec

def cellLift : QueryImpl RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec (OracleComp Spec) :=
  fun query => Spec.query (.inl query)
def openingLift : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp Spec) :=
  fun query => Spec.query (.inr query)

/-- Initial Beacon birth contains no selected key and retains the protected chain as a handle. -/
noncomputable def kernel (other : RootOutput) : Kernel :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxCell.fromKernel
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.firstKernel other)

/-- Restoring slots does not alter the initialized handle kernel or expose the selected CTX key. -/
theorem kernel_source (source : FixedHkdfSha512NoSaltSource) (start key other : RootOutput) (cells : List FullOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel source start cells
      (RawCtxMaterialInterpretation.mapRefined (RawCtxSelectedMessageKey.interpret key) (kernel other)) =
    RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel source start cells
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.firstKernel other) := by
  unfold kernel
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.kernel_roundtrip]

/-- The restored post-opening kernel is the exact source initializer's first-direction result. -/
theorem initial_kernel (source : FixedHkdfSha512NoSaltSource) (target key other : RootOutput) (output : FullOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel source target [output]
      (RawCtxMaterialInterpretation.mapRefined (RawCtxSelectedMessageKey.interpret key) (kernel other)) =
    PqxdhRecordLiftWorld.kernel .beacon (PqxdhOrderedChainHybrids.nextChain output, other) := by
  rw [kernel_source]
  have exactFirst : RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first true other =
      .ok (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.firstKernel other) := by
    unfold RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.firstKernel
    have witness : ∃ value, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first true other = .ok value := ⟨_, rfl⟩
    exact witness.choose_spec
  have h := RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first_source source true target other output
  rw [exactFirst] at h
  simp only [Functor.map, bind_tc_ok, ite_true] at h
  have actual := PqxdhRecordLiftWorld.kernel_exact .beacon (PqxdhOrderedChainHybrids.nextChain output, other)
  change PqxdhRecordLiftSeed.beaconKernel _ = _ at actual
  exact RustM.ok.inj (h.trans actual)

#guard_full_output_values kernel_source includes [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.kernel_roundtrip]
#guard_full_output_values initial_kernel includes [kernel_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first_source]
/-- The step returns only a selected nonce or known material; first opening then uses the same payload component. -/
noncomputable def client (slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (other : RootOutput) :
    OracleComp Spec (RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted)) := do
  let stepped ← simulateQ cellLift (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step (.lineage 0))
  simulateQ openingLift (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericClient slot descriptor stepped.2 (kernel other))

noncomputable def sourceImpl (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (stop target : Nat) : QueryImpl Spec (StateT AdaptiveCtxDynamicKnownKeys.SourceState ProbComp)
  | .inl query => StateT.lift (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation source start cells stop target query)
  | .inr query => AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      source.crypto (keyAt source start cells target) query

/-- Exact source semantics for every cell table and alias pattern, with all frame failures and the full shared CTX state. -/
theorem source (source : FixedHkdfSha512NoSaltSource) (start other : RootOutput) (cells : List FullOutput)
    (stop target slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (sourceImpl source start cells stop target) (client slot descriptor other)).run state =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericSource slot (keyAt source start cells target)
        (slotAt source start cells target 0) descriptor (kernel other) source.crypto state := by
  unfold client
  simp only [simulateQ_bind, StateT.run_bind]
  have cell : (sourceImpl source start cells stop target ∘ₛ cellLift) =
      (fun query => StateT.lift (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation source start cells stop target query)) := by
    funext query
    simp [QueryImpl.compose, cellLift, sourceImpl]
  have opening : (sourceImpl source start cells stop target ∘ₛ openingLift) =
      AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        source.crypto (keyAt source start cells target) := by
    funext query
    simp [QueryImpl.compose, openingLift, sourceImpl]
  rw [← QueryImpl.simulateQ_compose, cell]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation, StateT.run_bind, StateT.run_lift,
    simulateQ_pure, StateT.run_pure, pure_bind]
  rw [← QueryImpl.simulateQ_compose, opening]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source slot (keyAt source start cells target)
    (slotAt source start cells target 0) descriptor (kernel other) source.crypto state

private theorem knownKernel_total (next : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle) :
    ∃ value, ratchet.refined.RefinedRatchet.from_counters RawCtxSelectedMessageKey.Slot 0#u64 1#u64 (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage 0) next = .ok value := ⟨_, rfl⟩

/-- A second-direction-protected Beacon retains its chosen first-direction handle without exposing the selected chain. -/
noncomputable def knownKernel (next : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle) : Kernel :=
  (knownKernel_total next).choose

/-- The real first direction is queried as known, while the protected second direction remains an opaque handle. -/
noncomputable def knownClient (slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (other : RootOutput) :
    OracleComp Spec (RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted)) := do
  let stepped ← simulateQ cellLift (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step
    (.known (RawCtxFreshChainCut.concreteChain other)))
  simulateQ openingLift (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericClient slot descriptor stepped.2 (knownKernel stepped.1))

/-- The known first input uses its actual source KDF; the unchanged CTX service handles accidental byte-key aliases. -/
theorem known_source (source : FixedHkdfSha512NoSaltSource) (start other : RootOutput) (cells : List FullOutput)
    (stop target slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (sourceImpl source start cells stop target) (knownClient slot descriptor other)).run state =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericSource slot (keyAt source start cells target)
        (.known (RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (RawCtxFullPreimageTester.production source other))))
        descriptor (knownKernel (.known (RawCtxFreshChainCut.concreteChain (PqxdhOrderedChainHybrids.nextChain (RawCtxFullPreimageTester.production source other))))) source.crypto state := by
  have address : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain other)) =
      FixedHkdfDomain.ratchet.address other.toList := PqxdhLaterParentAlias.target_address other
  unfold knownClient
  simp only [simulateQ_bind, StateT.run_bind]
  have cell : (sourceImpl source start cells stop target ∘ₛ cellLift) =
      (fun query => StateT.lift (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation source start cells stop target query)) := by
    funext query
    simp [QueryImpl.compose, cellLift, sourceImpl]
  have opening : (sourceImpl source start cells stop target ∘ₛ openingLift) =
      AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        source.crypto (keyAt source start cells target) := by
    funext query
    simp [QueryImpl.compose, openingLift, sourceImpl]
  rw [← QueryImpl.simulateQ_compose, cell]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation, StateT.run_bind, StateT.run_lift,
    simulateQ_pure, StateT.run_pure, pure_bind, RawCtxSelectedParentPrivatePatch.targetAddress,
    RawCtxSelectedPendingCut.requestAddress, RawCtxSelectedQueryTrace.rootVector_concrete, address,
    RawCtxFullPreimageTester.production]
  rw [← QueryImpl.simulateQ_compose, opening]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source _ _ _ _ _ _ _

#guard_full_output_values known_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source, PqxdhLaterParentAlias.target_address]
#guard_full_output_values knownClient excludes [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt, RawCtxSelectedMessageKey.interpret]
/-- The native kernel interpreter is private to the source world, including selected-key material interpretation. -/
noncomputable def native (source : FixedHkdfSha512NoSaltSource) (start key : RootOutput) (cells : List FullOutput) :
    Kernel → ratchet.concrete.ConcreteRatchetKernel := fun value =>
  RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel source start cells
    (RawCtxMaterialInterpretation.mapRefined (RawCtxSelectedMessageKey.interpret key) value)

/-- The second-direction Slot kernel privately reconstructs the exact source post-opening kernel without a selected-key input to its client. -/
theorem known_kernel_source (source : FixedHkdfSha512NoSaltSource) (target key next : RootOutput) :
    native source target key [] (knownKernel (.known (RawCtxFreshChainCut.concreteChain next))) =
      PqxdhRecordLiftWorld.kernel .beacon (next, target) := by
  have mapped := RawCtxMaterialInterpretation.from_counters_map (RawCtxSelectedMessageKey.interpret key)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage 0)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.known (RawCtxFreshChainCut.concreteChain next)) 0#u64 1#u64
  have chosen := (knownKernel_total (.known (RawCtxFreshChainCut.concreteChain next))).choose_spec
  change ratchet.refined.RefinedRatchet.from_counters RawCtxSelectedMessageKey.Slot 0#u64 1#u64 _ _ =
    .ok (knownKernel (.known (RawCtxFreshChainCut.concreteChain next))) at chosen
  rw [chosen] at mapped
  simp only [Functor.map, bind_tc_ok] at mapped
  have actual := RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second_source source true target next
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second, ite_true] at actual
  rw [mapped] at actual
  simp only [Functor.map] at actual
  have exactKernel := PqxdhRecordLiftWorld.kernel_exact .beacon (next, target)
  change PqxdhRecordLiftSeed.beaconKernel _ = _ at exactKernel
  exact RustM.ok.inj (actual.trans exactKernel)

#guard_full_output_values known_kernel_source includes [RawCtxMaterialInterpretation.from_counters_map, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second_source]
/-- A privately restored CTX-slot cell execution is the exact canonical source primitive, including its native kernel result and all shared state. -/
theorem restored_source (source : FixedHkdfSha512NoSaltSource) (start other : RootOutput) (cells : List FullOutput)
    (stop target slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted
        (native source start (keyAt source start cells target) cells)) result.1, result.2)) <$>
      (simulateQ (sourceImpl source start cells stop target) (client slot descriptor other)).run state =
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericRestored slot (keyAt source start cells target)
      (slotAt source start cells target 0) descriptor (kernel other)
      (native source start (keyAt source start cells target) cells) source.crypto state := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.source,
    ← RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_restore _ _ _ _ _ _ _ _

/-- The second initial direction likewise preserves the exact source opening and full CTX state after private native restoration. -/
theorem known_restored_source (source : FixedHkdfSha512NoSaltSource) (start other : RootOutput) (cells : List FullOutput)
    (stop target slot : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.nativeCompleted
        (native source start (keyAt source start cells target) cells)) result.1, result.2)) <$>
      (simulateQ (sourceImpl source start cells stop target) (knownClient slot descriptor other)).run state =
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.genericRestored slot (keyAt source start cells target)
      (.known (RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (RawCtxFullPreimageTester.production source other))))
      descriptor (knownKernel (.known (RawCtxFreshChainCut.concreteChain (PqxdhOrderedChainHybrids.nextChain (RawCtxFullPreimageTester.production source other)))))
      (native source start (keyAt source start cells target) cells) source.crypto state := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_source,
    ← RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_restore _ _ _ _ _ _ _ _

#guard_full_output_values known_restored_source includes [known_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_restore]
#guard_full_output_values restored_source includes [source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_restore]
#guard_full_output_values client excludes [native]
#guard_full_output_values source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtx.generic_source]
#guard_full_output_values client excludes [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt, RawCtxSelectedMessageKey.interpret]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.cellLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.cellLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.openingLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.openingLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.sourceImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.sourceImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.kernel_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.initial_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.initial_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.restored_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.restored_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.knownKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.knownKernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.knownClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.knownClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_restored_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.known_restored_source
