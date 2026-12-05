-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
import BeaconcryptCore.Computational.RegistrationServerNativeSource
/-! Local actual agreement replies for the variable-DH control retain the same source identity and generated ephemeral scalar. These are exact source callback laws, not an assumed completed agreement or initialized run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
attribute [local instance] material platform allocator ed

noncomputable def callbacks (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) :
    QueryImpl RegistrationAgreementExecutor.Spec (StateT RegistrationServerRoleBackend.State ProbComp) :=
  RegistrationAgreementShared.auxiliary (setup hmac).source
    (RegistrationServerRoleBackend.native (setup hmac) checks (representation hmac) seed)

noncomputable def dhWord (secret : RootOutput) (key : Std.Array U8 32#usize) : Std.Array U8 32#usize :=
  PqxdhRootTableInitialization.rootArray (PqxdhServerAuthWitnessDh.agreement secret
    (PqxdhPhase2GapDhSource.peer key))

/-- Actual immutable source identity DH keeps its sampled seed in the literal variable reply. -/
theorem static_dh (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 32#usize) :
    callbacks hmac seed (.dh ⟨.LocalIdentity, key⟩) = pure (.Some (dhWord seed key)) := by
  change pure (RegistrationAgreementRoot.nativeOption
    (((setup hmac).joint.staticDh seed (PqxdhPhase2GapDhSource.peer key)).map PqxdhRootTableInitialization.rootArray)) = _
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.joint
    PqxdhJointIdentity.sourceDhReply
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret_converted,
    List.Vector.toList_mk, PqxdhServerAuthWitnessDh.raw_nonzero, ↓reduceIte]
  simp only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word]
  rfl

/-- Actual ephemeral DH reads the same stored sampled scalar and preserves it. -/
theorem ephemeral_dh (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes) (key : Std.Array U8 32#usize) :
    (callbacks hmac seed (.dh ⟨.ServerEphemeral, key⟩)).run ⟨some scalar⟩ =
      pure (.Some (dhWord scalar key), ⟨some scalar⟩) := by
  change pure (RegistrationAgreementRoot.nativeOption
    ((PqxdhJointGapDh.sourceScalarDh (crypto hmac) scalar (PqxdhPhase2GapDhSource.peer key)).map
      PqxdhRootTableInitialization.rootArray), (⟨some scalar⟩ : RegistrationServerRoleBackend.State)) = _
  have nonzero : (PqxdhServerAuthWitnessDh.agreement scalar (PqxdhPhase2GapDhSource.peer key)).toList ≠ Pqxdh.zero32 := by
    simpa only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word] using
      PqxdhServerAuthWitnessDh.raw_nonzero scalar.toList (PqxdhPhase2GapDhSource.peer key).toList
  unfold PqxdhJointGapDh.sourceScalarDh
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.crypto,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto,
    List.Vector.toList_mk, PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word]
  rw [ite_eq_right nonzero]
  rfl

/-- Every actual variable source DH word satisfies the original nonzero admission check. -/
theorem dh_nonzero (secret : RootOutput) (key : Std.Array U8 32#usize) :
    PqxdhRefinement.absBytes (dhWord secret key) ≠ Pqxdh.zero32 := by
  unfold dhWord
  rw [PqxdhRootTableInitialization.rootArray_bytes]
  simpa only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word] using
    PqxdhServerAuthWitnessDh.raw_nonzero secret.toList (PqxdhPhase2GapDhSource.peer key).toList

/-- Fixed-width actual public conversion retains its original source bytes. -/
theorem convert_public (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 32#usize) :
    callbacks hmac seed (.convertPublic key) = pure (.Some key) := by
  change pure (RegistrationPublicConversion.convert (crypto hmac) key) = _
  unfold RegistrationPublicConversion.convert
  change pure (match PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes key) with
    | none => core.option.Option.None
    | some value => .Some value) = _
  rw [parsed]

/-- Identity conversion checks the same actual fixed-width sampled source secret. -/
theorem convert_secret (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) :
    callbacks hmac seed (.convertSecret .LocalIdentity) = pure true := by
  change pure (RegistrationServerRoleBackend.selectedConversion (setup hmac).source.crypto ((setup hmac).secretOfSeed seed)) = _
  rw [RegistrationServerRoleBackend.selected_conversion (setup hmac) (representation hmac) seed]

attribute [local irreducible] PqxdhJointGapDh.sampleScalar

/-- Generation keeps the original scalar sampler and the exact same private scalar in its returned source backend. -/
theorem generate (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) :
    callbacks hmac seed (.generate .ServerEphemeral) = fun before =>
      (fun secret => (.Some (PqxdhRootTableInitialization.rootArray ((setup hmac).dh.publicKey secret)),
        {before with ephemeral := some secret})) <$> PqxdhJointGapDh.sampleScalar := by
  unfold callbacks
  dsimp only [RegistrationAgreementShared.auxiliary, RegistrationServerRoleBackend.native,
    RegistrationServerRoleBackend.localBackend]
  funext before
  unfold PqxdhServerAuthExperiment.generateEphemeral
  simp only [bind_pure_comp, Functor.map_map]
  rfl

/-- The actual KEM callback retains its complete typed ciphertext/shared-secret reply. -/
theorem encapsulate (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 1184#usize) :
    callbacks hmac seed (.encapsulate (.Some key)) =
      pure (.Some (PqxdhAcceptedRegistration.ciphertextArray PqxdhHypothesisWitness.zeroCiphertext,
        PqxdhRootTableInitialization.rootArray PqxdhHypothesisWitness.zeroShared)) := by
  change StateT.lift (RegistrationAgreementRoot.nativeOption <$>
    PqxdhServerAuthExperiment.encapsulate (setup hmac) (RegistrationRootInput.pqKey key)) = _
  simp only [PqxdhServerAuthExperiment.encapsulate, setup,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup, PqxdhHypothesisWitness.toyKem,
    simulateQ_pure, map_pure]
  rfl

/-- Every actual full-input root callback returns its literal functional source response. -/
theorem root (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (request : agreement.RootKdfRequest) :
    callbacks hmac seed (.root request) = pure (.Some (RegistrationAgreementShared.rootResponse (crypto hmac) request)) := rfl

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
theorem world_query {n : Nat} (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationAgreementExecutor.Request)
    (before : RegistrationWorldAgreement.State n RegistrationServerRoleBackend.State) :
    Prod.map id RegistrationWorldAgreement.State.auxiliary <$>
      (RegistrationWorldAgreement.agreement (setup hmac).source
        (RegistrationServerRoleBackend.native (setup hmac) checks (representation hmac) seed) query).run before =
      (RegistrationAgreementShared.auxiliary (setup hmac).source
        (RegistrationServerRoleBackend.native (setup hmac) checks (representation hmac) seed) query).run before.auxiliary := by
  have erased := PqxdhRecordLiftWorld.countCoin_forget
    ((RegistrationAgreementShared.auxiliary (setup hmac).source
      (RegistrationServerRoleBackend.native (setup hmac) checks (representation hmac) seed) query).run before.auxiliary)
    before.world.1.primitive.1.uniform
  simpa only [RegistrationWorldAgreement.agreement, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, Prod.map, id_eq] using erased

/-- Adaptive source agreement keeps every original uniform draw under this exact instrumentation erasure. -/
theorem world_program {n : Nat} {Value : Type} (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value)
    (before : RegistrationWorldAgreement.State n RegistrationServerRoleBackend.State) :
    Prod.map id RegistrationWorldAgreement.State.auxiliary <$>
      (simulateQ (RegistrationWorldAgreement.agreement (setup hmac).source
        (RegistrationServerRoleBackend.native (setup hmac) checks (representation hmac) seed)) work).run before =
      (simulateQ (RegistrationAgreementShared.auxiliary (setup hmac).source
        (RegistrationServerRoleBackend.native (setup hmac) checks (representation hmac) seed)) work).run before.auxiliary := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ RegistrationWorldAgreement.State.auxiliary
    (world_query hmac seed) work before


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.static_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.static_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.ephemeral_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.ephemeral_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.convert_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.convert_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.generate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.encapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.world_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.world_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.world_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.world_program
