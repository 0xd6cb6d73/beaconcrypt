-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete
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


open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess
attribute [local irreducible] PqxdhJointGapDh.sampleScalar

private theorem bind_apply {S A B : Type} (work : StateT S ProbComp A)
    (next : A → StateT S ProbComp B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem map_apply {S A B : Type} (f : A → B) (work : StateT S ProbComp A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before

noncomputable def input (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (scalar : PqxdhJointGapDh.ScalarBytes) :
    PqxdhServerRootPreparation.Inputs registration.InitPacket Unit (Std.Array U8 32#usize) :=
  ⟨RegistrationRootInput.verified packet authenticated,
    ⟨(), PqxdhRootTableInitialization.rootArray (setup.dh.publicKey scalar)⟩,
    PqxdhAcceptedRegistration.ciphertextArray PqxdhHypothesisWitness.zeroCiphertext,
    array 32#usize zero, dhWord, dhWord, dhWord, dhWord,
    PqxdhRootTableInitialization.rootArray PqxdhHypothesisWitness.zeroShared⟩

/-- The complete actual eight-callback prefix succeeds and retains its original sampled scalar and all four ordered nonzero DH replies. -/
theorem collected (seed : PqxdhJointIdentity.IdentitySeed) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (before : RegistrationServerRoleBackend.State) :
    (simulateQ (callbacks seed) (simulateQ RegistrationAgreementRoot.callbacks
      (PqxdhServerRootPreparation.collectVerified (RegistrationRootInput.verified packet authenticated)))).run before =
      (fun scalar => (some (input packet authenticated scalar), (⟨some scalar⟩ : RegistrationServerRoleBackend.State))) <$>
        PqxdhJointGapDh.sampleScalar := by
  simp only [PqxdhServerRootPreparation.collectVerified, OptionT.run_bind, OptionT.run_monadLift,
    OptionT.run_mk, Option.elimM, Option.elim_some, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, RegistrationAgreementRoot.callbacks, map_pure, pure_bind, Bool.not_true,
    Bool.false_eq_true, ite_false]
  rw [generate]
  simp only [StateT.run, bind_map_left,
    RegistrationAgreementRoot.option, Option.elim_some]
  simp only [bind_apply, bind_map_left, Option.map_some,
    Option.elim_some]
  conv_rhs => rw [← bind_pure_comp]
  apply bind_congr
  intro scalar
  simp only [OptionT.run_bind, OptionT.run_monadLift, OptionT.run_mk, Option.elimM, Option.elim_some,
    simulateQ_bind, simulateQ_map, simulateQ_spec_query, RegistrationAgreementRoot.callbacks,
    encapsulate, convert_public, convert_secret, static_dh, RegistrationAgreementRoot.option,
    map_pure, pure_bind, Bool.not_true, Bool.false_eq_true, ite_false]
  have dh (key : Std.Array U8 32#usize) := ephemeral_dh seed scalar key
  simp only [StateT.run] at dh
  simp only [bind_apply, map_apply, dh, map_pure, pure_bind, RegistrationAgreementRoot.option,
    Option.elim_some,
    simulateQ_bind, simulateQ_map, simulateQ_spec_query, RegistrationAgreementRoot.callbacks]
  simp only [OptionT.run_pure, simulateQ_pure]
  rfl

/-- The exact collected four-DH source state passes the original nonzero admission check. -/
theorem input_nonzero (control : pqxdh.ServerState) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (scalar : PqxdhJointGapDh.ScalarBytes) :
    Pqxdh.dhNonZero (PqxdhRefinement.absDHs (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets
      (RegistrationAgreementRoot.state control authenticated (input packet authenticated scalar)))) := by
  have nonzero : PqxdhRefinement.absBytes dhWord ≠ Pqxdh.zero32 := by decide
  exact ⟨nonzero, nonzero, nonzero, nonzero⟩

/-- Actual root admission and the original full-input root callback complete the same collected source agreement. -/
theorem finish (seed : PqxdhJointIdentity.IdentitySeed) (control : pqxdh.ServerState)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (scalar : PqxdhJointGapDh.ScalarBytes) (before : RegistrationServerRoleBackend.State) :
    ∃ completed, (simulateQ (callbacks seed)
      (RegistrationAgreementRoot.finish control authenticated (input packet authenticated scalar))).run before =
      pure (.ok (.ServerComplete completed), before) := by
  obtain ⟨pending, began, _binding, _ephemeral, _ciphertext, _identifier, _input⟩ :=
    BeaconcryptCore.Refinement.KeyAgreement.server_root_admission_refines
      (RegistrationAgreementRoot.state control authenticated (input packet authenticated scalar))
      control authenticated.registration authenticated.binding (input_nonzero control packet authenticated scalar)
  change agreement.finish_dh (RegistrationAgreementRoot.state control authenticated (input packet authenticated scalar)) =
    .ok (.RootKdf ⟨.Server pending authenticated.binding⟩) at began
  unfold RegistrationAgreementRoot.finish
  rw [began]
  obtain ⟨request, requested, _bytes, _info⟩ := BeaconcryptCore.Refinement.KeyAgreement.root_request_refines
    (⟨.Server pending authenticated.binding⟩ : agreement.RootKdfPending)
  rw [RegistrationAgreementExecutor.continueWith, RegistrationAgreementFinish.root_step _ _ requested]
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, root, pure_bind,
    BeaconcryptCore.Refinement.KeyAgreement.root_success_refines]
  exact ⟨_, rfl⟩

/-- Every supported fresh actual Server agreement completes, with all original sampler outcomes retained. -/
theorem server (seed : PqxdhJointIdentity.IdentitySeed) (control : pqxdh.ServerState)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationServerRoleBackend.State)
    (result : RustM agreement.AgreementEffect × RegistrationServerRoleBackend.State)
    (supported : result ∈ support ((simulateQ (callbacks seed)
      (RegistrationAgreementExecutor.server control .Fresh authenticated)).run before)) :
    ∃ completed, result.1 = .ok (.ServerComplete completed) := by
  rw [RegistrationAgreementRoot.server_normalized control packet authenticated] at supported
  simp only [RegistrationAgreementRoot.normalized, simulateQ_bind, StateT.run, bind_apply] at supported
  have first := collected seed packet authenticated before
  simp only [StateT.run] at first
  rw [first] at supported
  simp only [bind_map_left, mem_support_bind_iff] at supported
  obtain ⟨scalar, _sampled, continued⟩ := supported
  obtain ⟨completed, ended⟩ := finish seed control packet authenticated scalar ⟨some scalar⟩
  change result ∈ support ((simulateQ (callbacks seed)
    (RegistrationAgreementRoot.finish control authenticated (input packet authenticated scalar))).run ⟨some scalar⟩) at continued
  rw [ended] at continued
  simp only [mem_support_pure_iff] at continued
  exact ⟨completed, by cases continued; rfl⟩

/-- Every actual agreement outcome preserves the original replay table and session table until actual insertion. -/
theorem agree_frame {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationServerFrontendCompiler.State n)
    (result : RustM agreement.AgreementEffect × RegistrationServerFrontendCompiler.State n)
    (supported : result ∈ support ((RegistrationServerNativeSource.agree setup checks configuration.agreement.representation
      created packet authenticated).run before)) :
    result.2.control = before.control ∧ result.2.pin = before.pin ∧
      result.2.consumed = before.consumed ∧ result.2.sessions = before.sessions := by
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨raw, _called, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Actual fresh source agreement completes under every original uniform draw; no whole-method success premise is supplied. -/
theorem agree {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationServerFrontendCompiler.State n) (empty : before.consumed = [])
    (result : RustM agreement.AgreementEffect × RegistrationServerFrontendCompiler.State n)
    (supported : result ∈ support ((RegistrationServerNativeSource.agree setup checks configuration.agreement.representation
      created packet authenticated).run before)) :
    ∃ completed, result.1 = .ok (.ServerComplete completed) := by
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨raw, called, same⟩ := supported
  rw [RegistrationReplaySchedule.begin_eq] at called
  simp only [empty, List.contains_nil, Bool.false_eq_true, ite_false] at called
  have projected : (raw.1, raw.2.auxiliary) ∈ support ((simulateQ (callbacks created.seed)
      (RegistrationAgreementExecutor.server before.control .Fresh authenticated)).run before.world.auxiliary) := by
    unfold callbacks
    rw [← world_program created.seed (RegistrationAgreementExecutor.server before.control .Fresh authenticated) before.world,
      support_map]
    exact ⟨raw, called, rfl⟩
  obtain ⟨completed, returned⟩ := server created.seed before.control packet authenticated before.world.auxiliary
    (raw.1, raw.2.auxiliary) projected
  exact ⟨completed, (congrArg Prod.fst same).symm.trans returned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.collected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.input_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.input_nonzero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.agree_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.agree_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.agree
