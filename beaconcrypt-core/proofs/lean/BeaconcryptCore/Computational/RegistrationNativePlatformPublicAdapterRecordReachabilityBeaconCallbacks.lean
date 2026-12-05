-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeExperiment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore

/-! In the tagged control, a Beacon's native agreement callbacks preserve the owner list and private KEM pool while returning the concrete converted public word, identity validity, or role-specific DH reply. The proof interprets each actual callback, including the request log and the native world's sampling of local work. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord)

local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Created" => PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
local notation "Word" => Std.Array U8 32#usize
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control
local notation "M" => RegistrationNativeBeaconFrontend.M n Unit control RegistrationServerRoleBackend.State

/-- The nested native interpretation for one Beacon agreement callback. -/
noncomputable def beaconStep (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Request)
    (owners : RegistrationNativeBeaconFrontend.State control) (env : Env) (before : Native) :=
  (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created control)
    (((RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime query).run owners).run env)).run before

private theorem step_pure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Request)
    (owners : RegistrationNativeBeaconFrontend.State control) (env : Env) (before : Native)
    (reply : RegistrationAgreementExecutor.Spec.Range query)
    (core : RegistrationNativeBeaconFrontend.agreementCore (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (taggedSetup sharedTag hmac) owner oneTime query = pure reply) :
    beaconStep sharedTag hmac created owner oneTime query owners env before =
      pure (((reply, owners), {env with requests := env.requests ++ RegistrationWorldAgreement.recorded query}), before) := by
  simp only [beaconStep, RegistrationNativeBeaconFrontend.agreement, core, RegistrationNativeBeaconFrontend.updateEnv,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]

private theorem primitive_other (sharedTag : RootOutput) (hmac : HmacSha512)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativeKemInterface.OtherRequest)
    (reply : RegistrationNativeKemInterface.OtherSpec.Range query)
    (localReply : Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther (taggedSetup sharedTag hmac) owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩ = pure reply) :
    (RegistrationNativeBeaconFrontend.primitive (taggedSetup sharedTag hmac) owner oneTime query.primitive :
      M (RegistrationNativeKemInterface.OtherSpec.Range query)) = pure reply := by
  cases query <;> simp only [RegistrationNativeKemInterface.OtherRequest.primitive,
    RegistrationNativeBeaconFrontend.primitive, RegistrationNativeKemInterface.beacon,
    RegistrationNativeKemInterface.other, simulateQ_spec_query]
  all_goals
    calc
      _ = RegistrationNativeBeaconFrontend.sample (n := n) (mldsaSource := control)
          (Auxiliary := RegistrationServerRoleBackend.State) (pure reply) :=
        congrArg (RegistrationNativeBeaconFrontend.sample (n := n) (mldsaSource := control)
          (Auxiliary := RegistrationServerRoleBackend.State)) localReply
      _ = pure reply := by simp only [RegistrationNativeBeaconFrontend.sample, simulateQ_pure]

/-- Public conversion returns the original fixed-width word and appends exactly its recorded request entries. -/
theorem convert_public_run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State control)
    (env : Env) (before : Native) (key : Word) :
    beaconStep sharedTag hmac created owner oneTime (.convertPublic key) owners env before =
      pure (((.Some key, owners),
        {env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.convertPublic key)}), before) := by
  have core : RegistrationNativeBeaconFrontend.agreementCore (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (taggedSetup sharedTag hmac) owner oneTime (.convertPublic key) = pure (.Some key) :=
    primitive_other sharedTag hmac owner oneTime (.convertPublic key) (.Some key) (by
      change (pure (RegistrationPublicConversion.convert
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac) key) : ProbComp _) = _
      unfold RegistrationPublicConversion.convert
      change (pure (match PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes key) with
        | none => core.option.Option.None
        | some value => .Some value) : ProbComp _) = _
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.parsed])
  exact step_pure _ _ _ _ _ _ _ _ _ _ core

/-- Public conversion returns the original fixed-width word and leaves both owner stores and the KEM pool intact. -/
theorem convert_public (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State control)
    (env : Env) (before : Native) (key : Word) (result : _)
    (supported : result ∈ support (beaconStep (n := n) sharedTag hmac created owner oneTime (.convertPublic key) owners env before)) :
    result.1.1.1 = .Some key ∧ result.1.1.2 = owners ∧ result.2.pool = before.pool ∧ result.2.beacons = before.beacons := by
  rw [convert_public_run sharedTag hmac created owner oneTime owners env before key, mem_support_pure_iff] at supported
  subst result
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Local identity conversion succeeds for the actual sampled source identity and appends exactly its recorded request entries. -/
theorem convert_identity_run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State control)
    (env : Env) (before : Native) :
    beaconStep sharedTag hmac created owner oneTime (.convertSecret .LocalIdentity) owners env before =
      pure (((true, owners),
        {env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.convertSecret .LocalIdentity)}), before) := by
  have core : RegistrationNativeBeaconFrontend.agreementCore (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (taggedSetup sharedTag hmac) owner oneTime (.convertSecret .LocalIdentity) = pure true :=
    primitive_other sharedTag hmac owner oneTime (.convertSecret .LocalIdentity) true (by
      change (pure (RegistrationServerRoleBackend.selectedConversion (taggedSetup sharedTag hmac).source.crypto
        ((taggedSetup sharedTag hmac).secretOfSeed owner.identitySeed)) : ProbComp _) = _
      rw [RegistrationServerRoleBackend.selected_conversion (taggedSetup sharedTag hmac)
        (taggedRepresentation sharedTag hmac) owner.identitySeed])
  exact step_pure _ _ _ _ _ _ _ _ _ _ core

/-- Local identity conversion succeeds on the actual sampled source identity and preserves the owner stores and KEM pool. -/
theorem convert_identity (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State control)
    (env : Env) (before : Native) (result : _)
    (supported : result ∈ support (beaconStep (n := n) sharedTag hmac created owner oneTime (.convertSecret .LocalIdentity) owners env before)) :
    result.1.1.1 = true ∧ result.1.1.2 = owners ∧ result.2.pool = before.pool ∧ result.2.beacons = before.beacons := by
  rw [convert_identity_run sharedTag hmac created owner oneTime owners env before, mem_support_pure_iff] at supported
  subst result
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Expected native DH reply for each secret role under the tagged control. -/
noncomputable def beaconDh (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    agreement.DhSecretRole → Word → core.option.Option Word
  | .LocalIdentity, key => .Some (dhWord owner.identitySeed key)
  | .BeaconPrekey, key => .Some (dhWord owner.prekeyScalar key)
  | .BeaconOneTime, key => .Some (dhWord oneTime key)
  | .ServerEphemeral, _ => .None

private theorem static_reply (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Word) :
    RegistrationAgreementRoot.nativeOption
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).joint.staticDh
        seed (PqxdhPhase2GapDhSource.peer key)).map PqxdhRootTableInitialization.rootArray) =
      .Some (dhWord seed key) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.joint PqxdhJointIdentity.sourceDhReply
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret_converted, List.Vector.toList_mk,
    PqxdhServerAuthWitnessDh.raw_nonzero, ↓reduceIte]
  simp only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word]
  rfl

private theorem scalar_reply (hmac : HmacSha512) (scalar : PqxdhJointGapDh.ScalarBytes) (key : Word) :
    RegistrationAgreementRoot.nativeOption
      ((PqxdhJointGapDh.sourceScalarDh (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac)
        scalar (PqxdhPhase2GapDhSource.peer key)).map PqxdhRootTableInitialization.rootArray) =
      .Some (dhWord scalar key) := by
  have nonzero : (PqxdhServerAuthWitnessDh.agreement scalar (PqxdhPhase2GapDhSource.peer key)).toList ≠ Pqxdh.zero32 := by
    simpa only [PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word] using
      PqxdhServerAuthWitnessDh.raw_nonzero scalar.toList (PqxdhPhase2GapDhSource.peer key).toList
  unfold PqxdhJointGapDh.sourceScalarDh
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto,
    List.Vector.toList_mk, PqxdhServerAuthWitnessDh.rawAgreement, PqxdhServerAuthWitnessDh.normalize_word]
  rw [ite_eq_right nonzero]
  rfl

/-- Each native DH callback returns the reply for its actual Beacon secret role and appends exactly its recorded request entries. -/
theorem dh_run (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State control)
    (env : Env) (before : Native) (role : agreement.DhSecretRole) (key : Word) :
    beaconStep sharedTag hmac created owner oneTime (.dh ⟨role, key⟩) owners env before =
      pure (((beaconDh owner oneTime role key, owners),
        {env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.dh ⟨role, key⟩)}), before) := by
  have core : RegistrationNativeBeaconFrontend.agreementCore (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (taggedSetup sharedTag hmac) owner oneTime (.dh ⟨role, key⟩) = pure (beaconDh owner oneTime role key) := by
    apply primitive_other sharedTag hmac owner oneTime (.dh ⟨role, key⟩)
    cases role with
    | LocalIdentity =>
      exact congrArg (fun reply => (pure reply : ProbComp (core.option.Option Word))) (static_reply hmac owner.identitySeed key)
    | BeaconPrekey =>
      exact congrArg (fun reply => (pure reply : ProbComp (core.option.Option Word))) (scalar_reply hmac owner.prekeyScalar key)
    | BeaconOneTime =>
      exact congrArg (fun reply => (pure reply : ProbComp (core.option.Option Word))) (scalar_reply hmac oneTime key)
    | ServerEphemeral => rfl
  exact step_pure _ _ _ _ _ _ _ _ _ _ core

/-- Each native DH callback returns the reply of its actual Beacon secret role and frames both owner stores and the pool. -/
theorem dh (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owner : Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : RegistrationNativeBeaconFrontend.State control)
    (env : Env) (before : Native) (role : agreement.DhSecretRole) (key : Word) (result : _)
    (supported : result ∈ support (beaconStep (n := n) sharedTag hmac created owner oneTime (.dh ⟨role, key⟩) owners env before)) :
    result.1.1.1 = beaconDh owner oneTime role key ∧ result.1.1.2 = owners ∧ result.2.pool = before.pool ∧ result.2.beacons = before.beacons := by
  rw [dh_run sharedTag hmac created owner oneTime owners env before role key, mem_support_pure_iff] at supported
  subst result
  exact ⟨rfl, rfl, rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.beaconStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.beaconStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_public_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_public_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_identity_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_identity_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.convert_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.beaconDh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.beaconDh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.dh_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.dh_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconCallbacks.dh
