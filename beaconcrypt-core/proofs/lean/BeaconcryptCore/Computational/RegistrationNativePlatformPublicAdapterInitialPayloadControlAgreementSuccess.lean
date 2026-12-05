-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
import BeaconcryptCore.Computational.RegistrationServerNativeSource
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard


/-- Actual successful source insertion stores the same completed agreement at its literal new handle. -/
theorem retain {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (accepted : agreement.ServerAgreement)
    (before : RegistrationServerFrontendCompiler.State n) (empty : before.consumed = []) :
    (RegistrationServerNativeSource.retain created accepted).run before =
      pure (.ok (some before.sessions.length), {before with
        consumed := [PqxdhRefinement.absBytes accepted.pending.registration_id.bytes]
        sessions := before.sessions ++ [some ⟨accepted⟩]}) := by
  have fresh : before.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = false := by
    rw [empty]
    rfl
  simp only [RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore, StateT.run]
  rw [RegistrationReplaySchedule.consume_fresh accepted before.consumed fresh]
  simp only [map_pure]
  rw [empty]
  rfl

/-- Forgetting only the existing World instrumentation exposes the same actual source agreement primitive and complete local backend. -/
theorem world_query {n : Nat} (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationAgreementExecutor.Request)
    (before : RegistrationWorldAgreement.State n RegistrationServerRoleBackend.State) :
    Prod.map id RegistrationWorldAgreement.State.auxiliary <$>
      (RegistrationWorldAgreement.agreement setup.source
        (RegistrationServerRoleBackend.native setup checks configuration.agreement.representation seed) query).run before =
      (RegistrationAgreementShared.auxiliary setup.source
        (RegistrationServerRoleBackend.native setup checks configuration.agreement.representation seed) query).run before.auxiliary := by
  have erased := PqxdhRecordLiftWorld.countCoin_forget
    ((RegistrationAgreementShared.auxiliary setup.source
      (RegistrationServerRoleBackend.native setup checks configuration.agreement.representation seed) query).run before.auxiliary)
    before.world.1.primitive.1.uniform
  simpa only [RegistrationWorldAgreement.agreement, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, Prod.map, id_eq] using erased

/-- Adaptive source agreement keeps every original uniform draw under this exact instrumentation erasure. -/
theorem world_program {n : Nat} {Value : Type} (seed : PqxdhJointIdentity.IdentitySeed)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value)
    (before : RegistrationWorldAgreement.State n RegistrationServerRoleBackend.State) :
    Prod.map id RegistrationWorldAgreement.State.auxiliary <$>
      (simulateQ (RegistrationWorldAgreement.agreement setup.source
        (RegistrationServerRoleBackend.native setup checks configuration.agreement.representation seed)) work).run before =
      (simulateQ (RegistrationAgreementShared.auxiliary setup.source
        (RegistrationServerRoleBackend.native setup checks configuration.agreement.representation seed)) work).run before.auxiliary := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ RegistrationWorldAgreement.State.auxiliary
    (world_query seed) work before

noncomputable def callbacks (seed : PqxdhJointIdentity.IdentitySeed) :
    QueryImpl RegistrationAgreementExecutor.Spec (StateT RegistrationServerRoleBackend.State ProbComp) :=
  RegistrationAgreementShared.auxiliary setup.source
    (RegistrationServerRoleBackend.native setup checks configuration.agreement.representation seed)

/-- Typed public conversion succeeds through the actual source width parser. -/
theorem convert_public (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 32#usize) :
    callbacks seed (.convertPublic key) = pure (.Some (array 32#usize zero)) := by
  change pure (RegistrationPublicConversion.convert crypto key) = _
  unfold RegistrationPublicConversion.convert
  change pure (match PqxdhServerAuthExperiment.toWord32 (List.replicate 32 0) with
    | none => core.option.Option.None
    | some value => .Some value) = _
  have bytes : PqxdhRefinement.absBytes (array 32#usize zero) = List.replicate 32 0 := array_bytes 32#usize zero
  rw [← bytes, parsed]

/-- Conversion is accepted from the actual configured local-secret representation. -/
theorem convert_secret (seed : PqxdhJointIdentity.IdentitySeed) :
    callbacks seed (.convertSecret .LocalIdentity) = pure true := by
  change pure (RegistrationServerRoleBackend.selectedConversion setup.source.crypto (setup.secretOfSeed seed)) = _
  rw [RegistrationServerRoleBackend.selected_conversion setup configuration.agreement.representation seed]

attribute [local irreducible] PqxdhJointGapDh.sampleScalar

/-- Actual Server ephemeral generation retains the original scalar sampler and stores its sampled secret. -/
theorem generate (seed : PqxdhJointIdentity.IdentitySeed) :
    callbacks seed (.generate .ServerEphemeral) = fun before =>
      (fun secret => (.Some (PqxdhRootTableInitialization.rootArray (setup.dh.publicKey secret)),
        {before with ephemeral := some secret})) <$> PqxdhJointGapDh.sampleScalar := by
  unfold callbacks
  dsimp only [RegistrationAgreementShared.auxiliary, RegistrationServerRoleBackend.native,
    RegistrationServerRoleBackend.localBackend]
  funext before
  unfold PqxdhServerAuthExperiment.generateEphemeral
  simp only [bind_pure_comp, Functor.map_map]
  rfl

/-- Encapsulation runs the original ambient KEM source and returns its complete typed reply. -/
theorem encapsulate (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 1184#usize) :
    callbacks seed (.encapsulate (.Some key)) =
      pure (.Some (PqxdhAcceptedRegistration.ciphertextArray PqxdhHypothesisWitness.zeroCiphertext,
        PqxdhRootTableInitialization.rootArray PqxdhHypothesisWitness.zeroShared)) := by
  change StateT.lift (RegistrationAgreementRoot.nativeOption <$>
    PqxdhServerAuthExperiment.encapsulate setup (RegistrationRootInput.pqKey key)) = _
  simp only [PqxdhServerAuthExperiment.encapsulate, setup,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup, PqxdhHypothesisWitness.toyKem,
    simulateQ_pure, map_pure]
  rfl

def dhWord : Std.Array U8 32#usize := array 32#usize (List.Vector.replicate 32 1)

/-- The actual immutable identity DH callback returns the fixture's nonzero source reply. -/
theorem static_dh (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 32#usize) :
    callbacks seed (.dh ⟨.LocalIdentity, key⟩) = pure (.Some dhWord) := by
  change pure (RegistrationAgreementRoot.nativeOption
    ((if PqxdhServerAuthControlWitness.one32 = Pqxdh.zero32 then none else some _).map
      PqxdhRootTableInitialization.rootArray)) = _
  rw [ite_eq_right PqxdhServerAuthControlWitness.one32_ne]
  rfl

/-- Server-ephemeral DH uses the same scalar stored by actual generation and retains it. -/
theorem ephemeral_dh (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (key : Std.Array U8 32#usize) :
    (callbacks seed (.dh ⟨.ServerEphemeral, key⟩)).run ⟨some scalar⟩ =
      pure (.Some dhWord, ⟨some scalar⟩) := by
  change pure (RegistrationAgreementRoot.nativeOption
    ((if PqxdhServerAuthControlWitness.one32 = Pqxdh.zero32 then none else some _).map
      PqxdhRootTableInitialization.rootArray), (⟨some scalar⟩ : RegistrationServerRoleBackend.State)) = _
  rw [ite_eq_right PqxdhServerAuthControlWitness.one32_ne]
  rfl

/-- The original full-input root response never introduces an optional failure in this concrete source. -/
theorem root (seed : PqxdhJointIdentity.IdentitySeed) (request : agreement.RootKdfRequest) :
    callbacks seed (.root request) = pure (.Some (RegistrationAgreementShared.rootResponse crypto request)) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.world_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.world_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.world_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.world_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.convert_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.convert_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.generate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.encapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.static_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.static_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.ephemeral_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.ephemeral_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.root
