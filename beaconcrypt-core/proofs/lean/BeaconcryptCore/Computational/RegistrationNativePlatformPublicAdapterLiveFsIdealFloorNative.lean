-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish

/-! Every actual typed command and the unchanged adaptive low adapter preserve the operational Server peer counter floor. The concrete controller laws supply all callbacks and intermediate facts internally; reply maps retain the original optional and Rust outcomes and reached Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A B : Type} {base : OracleSpec I}

private theorem lift_floor (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 → ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.Commands.liftObserved work).run before)) : ServerFloorH result.2.2.1.1 := by
  rw [Component.Commands.lift_observed_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 held actual called

private theorem mapped_lift_floor (change : A → B) (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 → ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : B × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.Commands.liftObserved (change <$> work)).run before)) : ServerFloorH result.2.2.1.1 := by
  apply lift_floor _ _ before held result reached
  intro current floor after reached
  simp only [StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body current floor actual called

variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)

section ConcreteTyped
attribute [local irreducible] Component.ServerAccept.observed

/-- The literal original typed dispatcher supplies every concrete command floor internally. -/
theorem typed_floor (rootIndex : Nat) (exposed : Bool) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    ServerFloorH result.2.2.1.1 := by
  cases query with
  | inl coin =>
      exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_coins coin)
        before held result reached
  | inr command =>
      cases command with
      | create edPin mlPin keyId =>
          exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate.create_floor cfg.setup cfg.checks
            cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId)
            before held result reached
      | bundle owner =>
          exact mapped_lift_floor _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.bundle_floor cfg.setup cfg.checks
            cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)
            before held result reached
      | accept packet =>
          change result ∈ support ((Component.ServerAccept.observed cfg.setup cfg.checks cfg.representation cfg.created.seed
            cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet).run before) at reached
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept.observed_floor cfg.setup cfg.checks cfg.representation
            cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet
            before held result reached
      | build handle application =>
          exact mapped_lift_floor _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.build_floor cfg.setup.source
            RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential cfg.reservePeer
            cfg.helper cfg.writer handle application) before held result reached
      | finish owner packet =>
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorFinish.observed_floor cfg.setup cfg.selected cfg.pairs
            cfg.publicKey cfg.challenge exposed rootIndex owner packet before held result reached
      | hmac key message =>
          change result ∈ support (pure (_, before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | hash bytes =>
          exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash bytes)
            before held result reached
      | serverSend key plaintext =>
          exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries cfg.reserveFrame cfg.route
            (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inl (plaintext, key)))) before held result reached
      | serverRaw raw =>
          exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries cfg.reserveFrame cfg.route
            (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw))) before held result reached
      | beaconSend owner plaintext =>
          exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries cfg.reserveFrame cfg.route
            (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inl plaintext))) before held result reached
      | beaconRaw owner raw =>
          exact lift_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting.queries cfg.reserveFrame cfg.route
            (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (owner, .inr raw))) before held result reached

end ConcreteTyped

/-- Every adaptive typed program preserves the full actual reached Word floor without a caller query restriction. -/
theorem typed_program_floor (rootIndex : Nat) (exposed : Bool)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((simulateQ (Component.Commands.typedQueries cfg rootIndex exposed) work).run before)) :
    ServerFloorH result.2.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (typed_floor cfg rootIndex exposed query before held middle called) result continued

/-- The actual raw low adapter retains every original outcome and ordered observations with the Server floor. -/
theorem low_floor (rootIndex parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.Commands.lowQueries cfg rootIndex parsed query).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [Component.Commands.lowQueries, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact typed_program_floor cfg rootIndex _ _ ([], before) held actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild.build_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_program_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_program_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_program_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.low_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.low_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.low_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorNative.typed_program_floor]
