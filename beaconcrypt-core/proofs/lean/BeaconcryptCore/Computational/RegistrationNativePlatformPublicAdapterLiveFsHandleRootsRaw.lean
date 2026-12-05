-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsCurrent
/-! The fixed public raw parser either refuses without a typed effect or maps only the reply of the actual checked Accept controller. Parsing keeps every reached opaque state and root observation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex parsed : Nat)

/-- The original raw parser preserves all reached typed effects and refuses before the typed call when parsing fails. -/
theorem low_accept_run (raw : Slice U8) (before : StateH n source P KemSK) :
    (lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before =
      match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => pure ((none, []), before)
      | some packet => (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
          (acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
            cfg.publicKey cfg.challenge
            (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
              (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
                (.inl (.inl (parsed, .inl (.inr (.accept raw))))))
            cfg.reserveRegistration rootIndex packet).run before := by
  cases decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decoded, simulateQ_pure,
        StateT.run, runObservedH, pure_apply, map_pure]
  | some packet =>
      simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter,
        RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decoded, simulateQ_map,
        typedH, acceptH, runObservedH, StateT.run, map_apply, Functor.map_map]
      rfl

/-- Actual raw Accept preserves the complete opaque invariant on both parser branches and all typed outcomes. -/
theorem low_accept_inv (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support ((lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before)) :
    InvW cfg.setup.hmac result.2 := by
  rw [low_accept_run] at supported
  split at supported
  · simp only [mem_support_pure_iff] at supported
    exact supported.symm ▸ prior
  · simp only [support_map] at supported
    obtain ⟨typed, first, rfl⟩ := supported
    exact accept_inv cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge _ cfg.reserveRegistration rootIndex _ before typed prior first

/-- Interpreting actual cells retains every supported raw Accept poststate. -/
theorem low_accept_inv_simulated (cells : QueryImpl CellSpec ProbComp) (raw : Slice U8)
    (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support (simulateQ cells
      ((lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before))) :
    InvW cfg.setup.hmac result.2 :=
  low_accept_inv cfg rootIndex parsed raw before result prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_inv_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_inv_simulated
