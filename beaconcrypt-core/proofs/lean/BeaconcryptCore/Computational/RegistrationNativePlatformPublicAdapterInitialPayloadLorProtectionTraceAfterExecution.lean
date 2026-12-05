-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformSelectiveEntropyExecution
/-! The game-side hidden execution and the R1 native warm execution are the same program.

`RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage` runs the literal selective-entropy execution `RegistrationNativePlatformSelectiveEntropyExecution.run` (the public frontend over the selective-entropy backend, with the World as an outer oracle) and then closes it by the guarded World simulation `CborRecordWorldSimulation.guarded`. The R1 protection trace instead runs `RegistrationNativeFullCompiler.run` with `LorProtectionTraceHiddenClosedSource.nativeTyped`, the same public frontend over the actual hidden callback that already carries the World in its state. `backend` proves that the two backends agree query by query (the platform coin goes through the public coin embedding to the same World coin), and `execution` proves that the two complete executions agree exactly, including the ledger, the frontend and platform state, the hidden cache and the reached World, by the VCVio state-flattening law. There is no premise: both sides are the concrete source programs. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}

/-- Routing the platform coin through the public coin embedding into the actual hidden callback under the guarded World is exactly the selective-entropy backend closed by that World. -/
theorem backend (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual (n := n)
        setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativePlatformPublicCoinEmbedding.embed) =
    ((CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route).mapStateTBase
      (RegistrationNativePlatformSelectiveEntropyBackend.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate))).flattenStateT := by
  funext query
  rcases query with query | coin
  · apply StateT.ext
    intro before
    simp [RegistrationNativePlatformPublicCoinEmbedding.embed,
      RegistrationNativePlatformSelectiveEntropyBackend.handler, QueryImpl.flattenStateT, QueryImpl.mapStateTBase]
    rfl
  · apply StateT.ext
    intro before
    have effect : (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
        (.inl (.inr (.inl (.inr (.inr (.inl coin))))))).run before.1 =
        (fun value => (value, before.1)) <$> PqxdhRecordLiftInterface.coinLift coin := by
      change RegistrationNativeSelectiveHiddenInterpreter.onBase _ before.1 = _
      simp only [RegistrationNativeSelectiveHiddenInterpreter.onBase]
      rw [RegistrationNativeHiddenInterpreter.effect_query]
      simp only [Functor.map_map]
      rfl
    simp [RegistrationNativePlatformPublicCoinEmbedding.embed,
      RegistrationNativePublicFrontend.effect, RegistrationNativePublicFrontend.liftLocal,
      RegistrationNativePlatformSelectiveEntropyBackend.handler, QueryImpl.flattenStateT, QueryImpl.mapStateTBase]
    change (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
          (.inl (.inr (.inl (.inr (.inr (.inl coin))))))).run before.1)).run before.2 = _
    rw [effect]
    simp [simulateQ_map]

/-- Closing a two-layer state handler stack by an outer state handler is the flattened three-layer handler, up to reassociation of states. -/
private theorem nested {ι₀ ι₁ ι₂ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {m : Type → Type} [Monad m] [LawfulMonad m] {S₁ S₂ W α : Type}
    (outer : QueryImpl spec₂ (StateT W m)) (inner : QueryImpl spec₁ (StateT S₂ (OracleComp spec₂)))
    (control : QueryImpl spec₀ (StateT S₁ (OracleComp spec₁))) (work : OracleComp spec₀ α)
    (first : S₁) (second : S₂) (world : W) :
    (simulateQ outer ((simulateQ (inner.mapStateTBase control).flattenStateT work).run (first, second))).run world =
    (fun result : α × (S₁ × (S₂ × W)) => ((result.1, (result.2.1, result.2.2.1)), result.2.2.2)) <$>
      (simulateQ ((outer.mapStateTBase inner).flattenStateT.mapStateTBase control).flattenStateT work).run
        (first, (second, world)) := by
  have h1 := simulateQ_mapStateTBase_run_eq_map_flattenStateT inner control work first second
  have back : (simulateQ (inner.mapStateTBase control).flattenStateT work).run (first, second) =
      (fun z : (α × S₁) × S₂ => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ inner ((simulateQ control work).run first)).run second := by
    rw [h1, Functor.map_map]
    simp
  have h2 := simulateQ_mapStateTBase_run_eq_map_flattenStateT outer inner ((simulateQ control work).run first) second world
  have h3 := simulateQ_mapStateTBase_run_eq_map_flattenStateT (outer.mapStateTBase inner).flattenStateT control work first
    (second, world)
  rw [back, simulateQ_map, StateT.run_map, h2, h3]
  simp only [Functor.map_map]

section
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
/-- The guarded-World closing of the literal selective-entropy execution is the full compiler run of the R1 native typed frontend at the same canonical wire, with the World carried inside the state. -/
theorem execution (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (route : RawCtxServerRouting.SenderDecoder) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    {Value : Type} (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (before : RegistrationNativePlatformSelectiveEntropyEnvironment.State n KemSK RegistrationNativeKemSwitchSource.Phase Platform source)
    (world : PqxdhRecordLiftWorld.State n) :
    (simulateQ (CborRecordWorldSimulation.guarded setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route)
      (RegistrationNativePlatformSelectiveEntropyExecution.run setup checks wire source credential seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
        selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        serverKeyId bounds mode work before)).run world =
    (fun result => (((result.1, result.2.1), (result.2.2.1, result.2.2.2.1)), result.2.2.2.2)) <$>
      RegistrationNativeFullCompiler.run setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
        serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped (n := n)
          setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
          (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar)
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route
          selected pairs publicKey challenge)
        mode work (before.1, (before.2, world)) := by
  rw [RegistrationNativeFullCompiler.compile_run]
  unfold RegistrationNativePlatformSelectiveEntropyExecution.run RegistrationNativePlatformSelectiveEntropyExecution.handler
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped
  rw [backend, nested]
  simp only [Functor.map_map]
end
#guard_full_output_values execution includes [backend, RegistrationNativeFullCompiler.compile_run, OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
#guard_full_output_values backend excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values execution excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.backend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.backend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.execution
