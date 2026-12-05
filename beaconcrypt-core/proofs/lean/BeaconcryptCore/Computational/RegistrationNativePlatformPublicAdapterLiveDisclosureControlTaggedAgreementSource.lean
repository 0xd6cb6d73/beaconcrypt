-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks crypto parsed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord dh_nonzero retain)
attribute [local instance] material platform allocator ed

noncomputable def callbacks (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) :
    QueryImpl RegistrationAgreementExecutor.Spec (StateT RegistrationServerRoleBackend.State ProbComp) :=
  RegistrationAgreementShared.auxiliary (setup sharedTag hmac).source
    (RegistrationServerRoleBackend.native (setup sharedTag hmac) checks (representation sharedTag hmac) seed)

theorem static_dh (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 32#usize) :
    callbacks sharedTag hmac seed (.dh ⟨.LocalIdentity, key⟩) = pure (.Some (dhWord seed key)) := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.static_dh hmac seed key

theorem ephemeral_dh (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes) (key : Std.Array U8 32#usize) :
    (callbacks sharedTag hmac seed (.dh ⟨.ServerEphemeral, key⟩)).run ⟨some scalar⟩ =
      pure (.Some (dhWord scalar key), ⟨some scalar⟩) := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.ephemeral_dh hmac seed scalar key

theorem convert_public (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 32#usize) :
    callbacks sharedTag hmac seed (.convertPublic key) = pure (.Some key) := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.convert_public hmac seed key

theorem convert_secret (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) :
    callbacks sharedTag hmac seed (.convertSecret .LocalIdentity) = pure true := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.convert_secret hmac seed

theorem generate (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) :
    callbacks sharedTag hmac seed (.generate .ServerEphemeral) = fun before =>
      (fun secret => (.Some (PqxdhRootTableInitialization.rootArray ((setup sharedTag hmac).dh.publicKey secret)),
        {before with ephemeral := some secret})) <$> PqxdhJointGapDh.sampleScalar := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.generate hmac seed

theorem encapsulate (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 1184#usize) :
    callbacks sharedTag hmac seed (.encapsulate (.Some key)) =
      pure (.Some (PqxdhAcceptedRegistration.ciphertextArray PqxdhHypothesisWitness.zeroCiphertext,
        PqxdhRootTableInitialization.rootArray sharedTag)) := by
  change StateT.lift (RegistrationAgreementRoot.nativeOption <$>
    PqxdhServerAuthExperiment.encapsulate (setup sharedTag hmac) (RegistrationRootInput.pqKey key)) = _
  simp only [PqxdhServerAuthExperiment.encapsulate, setup,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem,
    simulateQ_pure, map_pure]
  rfl

theorem root (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (request : agreement.RootKdfRequest) :
    callbacks sharedTag hmac seed (.root request) = pure (.Some (RegistrationAgreementShared.rootResponse (crypto hmac) request)) := rfl

theorem world_query {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationAgreementExecutor.Request)
    (before : RegistrationWorldAgreement.State n RegistrationServerRoleBackend.State) :
    Prod.map id RegistrationWorldAgreement.State.auxiliary <$>
      (RegistrationWorldAgreement.agreement (setup sharedTag hmac).source
        (RegistrationServerRoleBackend.native (setup sharedTag hmac) checks (representation sharedTag hmac) seed) query).run before =
      (RegistrationAgreementShared.auxiliary (setup sharedTag hmac).source
        (RegistrationServerRoleBackend.native (setup sharedTag hmac) checks (representation sharedTag hmac) seed) query).run before.auxiliary := by
  have erased := PqxdhRecordLiftWorld.countCoin_forget
    ((RegistrationAgreementShared.auxiliary (setup sharedTag hmac).source
      (RegistrationServerRoleBackend.native (setup sharedTag hmac) checks (representation sharedTag hmac) seed) query).run before.auxiliary)
    before.world.1.primitive.1.uniform
  simpa only [RegistrationWorldAgreement.agreement, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, Prod.map, id_eq] using erased

theorem world_program {n : Nat} {Value : Type} (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value)
    (before : RegistrationWorldAgreement.State n RegistrationServerRoleBackend.State) :
    Prod.map id RegistrationWorldAgreement.State.auxiliary <$>
      (simulateQ (RegistrationWorldAgreement.agreement (setup sharedTag hmac).source
        (RegistrationServerRoleBackend.native (setup sharedTag hmac) checks (representation sharedTag hmac) seed)) work).run before =
      (simulateQ (RegistrationAgreementShared.auxiliary (setup sharedTag hmac).source
        (RegistrationServerRoleBackend.native (setup sharedTag hmac) checks (representation sharedTag hmac) seed)) work).run before.auxiliary := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ RegistrationWorldAgreement.State.auxiliary
    (world_query sharedTag hmac seed) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.static_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.static_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.ephemeral_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.ephemeral_dh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.convert_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.convert_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.convert_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.convert_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.generate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.encapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.world_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.world_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.world_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.world_program
