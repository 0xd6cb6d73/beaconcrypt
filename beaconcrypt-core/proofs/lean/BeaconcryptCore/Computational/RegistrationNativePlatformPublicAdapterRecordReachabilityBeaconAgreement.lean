-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux
import BeaconcryptCore.Computational.RegistrationBeaconRelatedRoot

/-! The tagged control Beacon collects the actual response operands and all ordered agreement replies before calling the native root service. The equations retain the original owners, agreement environment and native state through the nested interpreters. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord dh_nonzero)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux (beacon_decapsulate)

local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Created" => PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
local notation "Spec" => RegistrationAgreementExecutor.Spec
local notation "Request" => RegistrationAgreementExecutor.Request
local notation "Owners" => RegistrationNativeBeaconFrontend.State control
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- The ordered Beacon root operands from the retained response and the actual control callbacks. -/
noncomputable def beaconInput (sharedTag : RootOutput) (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) : PqxdhBeaconPhase2Preparation.Inputs registration.AuthenticatedResponse :=
  ⟨accepted, accepted.packet.public.kem_cipher_text, accepted.packet.public.ephemeral_key,
    ⟨accepted.packet.public.identity_key, accepted.packet.public.key_id,
      ⟨dhWord owner.prekeyScalar accepted.packet.public.identity_key, dhWord owner.identitySeed accepted.packet.public.ephemeral_key,
        dhWord owner.prekeyScalar accepted.packet.public.ephemeral_key, dhWord oneTime accepted.packet.public.ephemeral_key,
        PqxdhRootTableInitialization.rootArray sharedTag⟩⟩⟩

/-- Interpreting Beacon agreement work keeps both nested local states and the actual trusted-services state. -/
noncomputable def run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) {Result : Type} (work : OracleComp Spec Result)
    (owners : Owners) (env : Env) (before : Native) : ProbComp (((Result × Owners) × Env) × Native) :=
  (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created control)
    (((simulateQ (RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime) work).run owners).run env)).run before

private theorem run_bind (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) {A B : Type}
    (work : OracleComp Spec A) (next : A → OracleComp Spec B) (owners : Owners) (env : Env) (before : Native) :
    run sharedTag hmac created owner oneTime (work >>= next) owners env before =
      run sharedTag hmac created owner oneTime work owners env before >>= fun result =>
        run sharedTag hmac created owner oneTime (next result.1.1.1) result.1.1.2 result.1.2 result.2 := by
  simp only [run, simulateQ_bind, StateT.run_bind]

private theorem run_pure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) {Result : Type}
    (value : Result) (owners : Owners) (env : Env) (before : Native) :
    run sharedTag hmac created owner oneTime (pure value) owners env before = pure (((value, owners), env), before) := by
  simp only [run, simulateQ_pure, StateT.run_pure]

private theorem run_query (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : Request)
    (owners : Owners) (env : Env) (before : Native) :
    run sharedTag hmac created owner oneTime (liftM (RegistrationAgreementExecutor.Spec.query query) : OracleComp Spec _) owners env before =
      beaconStep sharedTag hmac created owner oneTime query owners env before := by
  simp only [run, beaconStep, simulateQ_spec_query]

private theorem decapsulate_run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : Owners) (env : Env) (before : Native)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit) (present : before.pool.keys[owner.kemHandle]? = some pair)
    (ciphertext : Std.Array U8 1088#usize) :
    beaconStep sharedTag hmac created owner oneTime (.decapsulate (.Some ciphertext)) owners env before =
      pure (((.Some (PqxdhRootTableInitialization.rootArray sharedTag), owners),
        {env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.decapsulate (.Some ciphertext))}),
        {before with pool := PqxdhLiveKemBirth.record (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext)) (some sharedTag) before.pool}) :=
  beacon_decapsulate sharedTag hmac created owner oneTime owners env before pair present ciphertext

/-- Collection retains the native state and records exactly the seven actual primitive calls. -/
theorem collected (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : Owners) (env : Env) (before : Native)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit) (present : before.pool.keys[owner.kemHandle]? = some pair)
    (accepted : registration.AuthenticatedResponse) :
    run sharedTag hmac created owner oneTime
      (simulateQ (RegistrationBeaconAgreementRoot.callbacks accepted) (PqxdhBeaconPhase2Preparation.collect () false true () []))
      owners env before =
    pure (((some (beaconInput sharedTag owner oneTime accepted), owners),
      {env with requests := env.requests ++
        [.convertPublic accepted.packet.public.identity_key, .convertSecret .LocalIdentity,
          .decapsulate (.Some accepted.packet.public.kem_cipher_text),
          .dh ⟨.BeaconPrekey, accepted.packet.public.identity_key⟩,
          .dh ⟨.LocalIdentity, accepted.packet.public.ephemeral_key⟩,
          .dh ⟨.BeaconPrekey, accepted.packet.public.ephemeral_key⟩,
          .dh ⟨.BeaconOneTime, accepted.packet.public.ephemeral_key⟩]}),
      {before with pool := (PqxdhLiveKemBirth.record
        (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext accepted.packet.public.kem_cipher_text))
        (some sharedTag) before.pool)}) := by
  simp only [PqxdhBeaconPhase2Preparation.collect, OptionT.run_bind, OptionT.run_monadLift,
    OptionT.run_mk, OptionT.run_pure, Option.elimM, bind_map_left, Option.elim_some, simulateQ_bind,
    simulateQ_spec_query, RegistrationBeaconAgreementRoot.callbacks, pure_bind, run_bind]
  rw [run_query, convert_public_run, pure_bind]
  simp only [RegistrationAgreementRoot.option, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, bind_map_left, run_bind]
  rw [run_query, convert_identity_run, pure_bind]
  simp only [↓reduceIte, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, bind_map_left, run_bind]
  rw [run_query, decapsulate_run _ _ _ _ _ _ _ before pair present, pure_bind]
  simp only [RegistrationAgreementRoot.option, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, bind_map_left, run_bind]
  rw [run_query, dh_run, pure_bind]
  simp only [Bool.false_eq_true, ite_false]
  simp only [beaconDh, RegistrationAgreementRoot.option, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, bind_map_left, run_bind]
  rw [run_query, dh_run, pure_bind]
  simp only [beaconDh, RegistrationAgreementRoot.option, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, bind_map_left, run_bind]
  rw [run_query, dh_run, pure_bind]
  simp only [Bool.false_eq_true, ite_false]
  simp only [beaconDh, RegistrationAgreementRoot.option, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, bind_map_left, run_bind]
  rw [run_query, dh_run, pure_bind]
  simp only [↓reduceIte]
  simp only [beaconDh, Option.elim_some, simulateQ_bind, simulateQ_spec_query,
    RegistrationBeaconAgreementRoot.callbacks, pure_bind, simulateQ_pure, run_pure,
    RegistrationWorldAgreement.recorded, List.append_assoc, List.cons_append, List.nil_append, beaconInput]

private theorem input_nonzero (sharedTag : RootOutput) (owner : Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (accepted : registration.AuthenticatedResponse) :
    Pqxdh.dhNonZero (PqxdhRefinement.absDHs (KeyAgreement.stateSecrets
      (RegistrationBeaconAgreementRoot.state accepted (beaconInput sharedTag owner oneTime accepted)))) :=
  ⟨dh_nonzero _ _, dh_nonzero _ _, dh_nonzero _ _, dh_nonzero _ _⟩

/-- After the native identity and nonzero checks, Finish asks for the root of the candidate's retained input and original domain, then resumes on the supplied reply. -/
theorem finish_query (sharedTag : RootOutput) (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse)
    (identity : accepted.control.expected_server_binding.identity_public_key = accepted.packet.public.identity_key) :
    ∃ (candidate : pqxdh.BeaconRegistrationCandidate) (request : agreement.RootKdfRequest),
      request.input = candidate.root_key_input.bytes ∧ request.info = pqxdh.PQXDH_INFO ∧
      RegistrationBeaconAgreementRoot.finish accepted (beaconInput sharedTag owner oneTime accepted) = (do
        let reply ← (liftM (RegistrationAgreementExecutor.Spec.query (.root request)) : OracleComp Spec _)
        pure ((⟨.Beacon candidate accepted.binding accepted.packet.application⟩ : agreement.RootKdfPending).resume reply)) := by
  obtain ⟨candidate, began, _, _, _⟩ := KeyAgreement.beacon_root_admission_refines
    (RegistrationBeaconAgreementRoot.state accepted (beaconInput sharedTag owner oneTime accepted))
    accepted.control accepted.binding accepted.packet.public accepted.packet.application
    identity.symm (input_nonzero sharedTag owner oneTime accepted)
  change agreement.finish_dh (RegistrationBeaconAgreementRoot.state accepted (beaconInput sharedTag owner oneTime accepted)) =
    .ok (.RootKdf ⟨.Beacon candidate accepted.binding accepted.packet.application⟩) at began
  obtain ⟨request, requested, input, info⟩ := KeyAgreement.root_request_refines
    (⟨.Beacon candidate accepted.binding accepted.packet.application⟩ : agreement.RootKdfPending)
  refine ⟨candidate, request, input, info, ?_⟩
  rw [RegistrationBeaconAgreementRoot.finish, began, RegistrationAgreementExecutor.continueWith,
    RegistrationBeaconRelatedRoot.root_step_two _ _ requested]

private theorem root_run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : Owners) (env : Env) (before : Native)
    (request : agreement.RootKdfRequest) :
    beaconStep sharedTag hmac created owner oneTime (.root request) owners env before =
      pure (((.Some (RegistrationAgreementShared.rootResponse (taggedSetup sharedTag hmac).source.crypto request), owners),
        env), before) := by
  simp only [beaconStep, RegistrationNativeBeaconFrontend.agreement, RegistrationNativeBeaconFrontend.agreementCore,
    RegistrationNativeBeaconFrontend.updateEnv, RegistrationWorldAgreement.recorded, List.append_nil,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]

private theorem finish_run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : Owners)
    (accepted : registration.AuthenticatedResponse)
    (identity : accepted.control.expected_server_binding.identity_public_key = accepted.packet.public.identity_key) :
    ∃ completed, ∀ (env : Env) (before : Native),
      run sharedTag hmac created owner oneTime
        (RegistrationBeaconAgreementRoot.finish accepted (beaconInput sharedTag owner oneTime accepted))
        owners env before =
      pure (((.ok (.BeaconComplete completed), owners), env), before) := by
  obtain ⟨candidate, request, _, _, queried⟩ := finish_query sharedTag owner oneTime accepted identity
  refine ⟨⟨{candidate with root_key_input := ⟨Std.Array.repeat 192#usize 0#u8⟩},
    accepted.binding, ⟨RegistrationAgreementShared.rootResponse (taggedSetup sharedTag hmac).source.crypto request⟩,
    accepted.packet.application⟩, ?_⟩
  intro env before
  rw [queried, run_bind, run_query, root_run, pure_bind, KeyAgreement.root_success_refines, run_pure]

/-- Every supported native Beacon agreement outcome completes on the explicit collected input and preserves the owner list and the private KEM key rows. -/
theorem beacon_agreed (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : Owners) (env : Env) (before : Native)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit) (present : before.pool.keys[owner.kemHandle]? = some pair)
    (accepted : registration.AuthenticatedResponse)
    (coherent : accepted.control.expected_server_binding = accepted.binding.server_pin.binding)
    (identity : accepted.control.expected_server_binding.identity_public_key = accepted.packet.public.identity_key)
    (result : _)
    (supported : result ∈ support (run sharedTag hmac created owner oneTime
      (RegistrationAgreementExecutor.beacon accepted) owners env before)) :
    ∃ completed, result.1.1.1 = .ok (.BeaconComplete completed) ∧
      run sharedTag hmac created owner oneTime
          (RegistrationBeaconAgreementRoot.finish accepted (beaconInput sharedTag owner oneTime accepted))
          owners result.1.2 result.2 =
        pure (((.ok (.BeaconComplete completed), owners), result.1.2), result.2) ∧
      result.1.1.2 = owners ∧ result.2.pool.keys = before.pool.keys := by
  rw [RegistrationBeaconAgreementRoot.beacon_normalized accepted coherent, RegistrationBeaconAgreementRoot.normalized,
    run_bind, collected sharedTag hmac created owner oneTime owners env before pair present accepted, pure_bind] at supported
  obtain ⟨completed, finished⟩ := finish_run (n := n) sharedTag hmac created owner oneTime owners accepted identity
  rw [finished, mem_support_pure_iff] at supported
  subst result
  exact ⟨completed, rfl, finished _ _, rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.beaconInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.beaconInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.collected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.finish_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.finish_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.beacon_agreed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement.beacon_agreed
