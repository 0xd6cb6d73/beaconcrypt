-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatBeaconScopes

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Actual driver callbacks spend no hidden-install allowance. Their source frames preserve the token/selected-owner quotas independently of private World replies and role arrival order. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Role)
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {P ι KemSK : Type} {base : OracleSpec ι}

section ReceiveFootprint
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins

private theorem receive_hidden_free (role : Role) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before).IsQueryBoundP
      (HiddenEnv role) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  dsimp only [StateT.run]
  split
  · split
    · trivial
    · rw [isQueryBoundP_map_iff]
      have free := coins_hidden_free (n := n) role ($ᵗ PqxdhServerAuthKeySchedule.Output)
      exact free
  · trivial

end ReceiveFootprint

private theorem lift_old_free (role : Role) (old : QueryImpl Old (StateT (Tail n mlSource KemSK P)
    (OracleComp (EnvEffects n))))
    (free : ∀ query before, ((old query).run before).IsQueryBoundP (HiddenEnv role) 0)
    (query : Old.Domain) (before : State n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run,
    isQueryBoundP_map_iff] using free query (tail before)

/-- The actual Server agreement is a local probabilistic callback; all outcomes and provider transitions are retained without issuing any installation request. -/
theorem server_old_hidden_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : Old.Domain) (before : Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
      selected pairs publicKey challenge exposed query).run before).IsQueryBoundP (HiddenEnv role) 0 :=
  local_hidden_free role _ before

private theorem beacon_kernel_hidden_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge
      exposed owner oneTime query).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  rcases query with (other | (provider | key)) | root
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
      StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact coins_hidden_free role _
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon]
    exact local_hidden_free role _ before
  · cases exposed
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, Bool.false_eq_true,
        ite_false, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
      exact coins_hidden_free role _
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, ite_true]
      exact local_hidden_free role _ before
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_pure]
    trivial

/-- Every actual Beacon agreement request preserves its original local journal/provider behavior and issues only the existing coin queries. It needs no getter-before-decapsulation or phase premise. -/
theorem beacon_old_hidden_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : Old.Domain) (before : Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
      exposed owner oneTime query).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  change ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
    setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run
      {before with world := {before.world with requests := before.world.requests ++ RegistrationWorldAgreement.recorded query.1}}).IsQueryBoundP
    (HiddenEnv role) 0
  apply (isQueryBoundP_false _ 0).simulateQ_run_StateT_of_step
  intro primitive current
  exact beacon_kernel_hidden_free role setup selected pairs publicKey challenge exposed owner oneTime primitive current

private theorem driver_hidden_free {Value : Type} (role : Role)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) (OracleComp (EnvEffects n))))
    (free : ∀ query before, ((old query).run before).IsQueryBoundP (HiddenEnv role) 0)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)) work).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_run_StateT_of_step
  intro query current
  cases query with
  | inl presence => exact receive_hidden_free role source hmac presence current
  | inr request => exact lift_old_free role old free request current

/-- Any adaptive original Beacon-driver work is free of hidden installation requests. The full actual old interpreter is supplied internally. -/
theorem beacon_driver_hidden_free {Value : Type} (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed owner oneTime))) work).run before).IsQueryBoundP (HiddenEnv role) 0 :=
  driver_hidden_free role setup.source setup.hmac _ (beacon_old_hidden_free role setup selected pairs publicKey challenge exposed owner oneTime)
    work before


/-- The actual Server driver also spends no hidden-install allowance, with its original agreement callback supplied internally. -/
theorem server_driver_hidden_free {Value : Type} (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
          selected pairs publicKey challenge exposed))) work).run before).IsQueryBoundP (HiddenEnv role) 0 :=
  driver_hidden_free role setup.source setup.hmac _ (server_old_hidden_free role setup checks representation seed selected pairs publicKey
    challenge exposed) work before

open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

private def DriverFrame (before after : State n mlSource KemSK P) : Prop :=
  after.front = before.front ∧ after.beacons = before.beacons ∧ after.provider.1.keys = before.provider.1.keys ∧ Mono before after

private theorem driver_frame_refl (before : State n mlSource KemSK P) : DriverFrame before before :=
  ⟨rfl, rfl, rfl, fun prior => prior⟩

private theorem driver_frame_trans (first middle last : State n mlSource KemSK P)
    (left : DriverFrame first middle) (right : DriverFrame middle last) : DriverFrame first last :=
  ⟨right.1.trans left.1, right.2.1.trans left.2.1, right.2.2.1.trans left.2.2.1,
    fun prior => right.2.2.2 (left.2.2.2 prior)⟩

private theorem receive_frame (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (result)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before)) :
    DriverFrame before result.2 := by
  rcases world_receive_shape source hmac query before result reached with same | ⟨output, same⟩
  · subst same
    exact driver_frame_refl _
  · subst same
    exact ⟨rfl, rfl, rfl, fun prior => prior⟩

private theorem beacon_old_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : Old.Domain) (before : State n mlSource KemSK P) (result)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
        exposed owner oneTime) query).run before)) : DriverFrame before result.2 := by
  have actual := (beacon_old setup selected pairs publicKey challenge exposed) owner oneTime query before trivial result reached
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  have owners := agreement_beacons setup selected pairs publicKey challenge exposed owner oneTime query (tail before) inner called
  have birth := birth_beacon_agreement setup selected pairs publicKey challenge exposed owner oneTime query (tail before) inner called
  exact ⟨actual.1, owners, birth.1, actual.2.2.1⟩

/-- Every supported actual Beacon-driver result keeps the live session store, owner roster and private pool rows, and never clears the provider phase. This is a source theorem for arbitrary original driver work, not a Ghost-to-hidden transport. -/
theorem beacon_driver_source_frame {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed owner oneTime))) work).run before),
      result.2.front = before.front ∧ result.2.beacons = before.beacons ∧ result.2.provider.1.keys = before.provider.1.keys ∧ Mono before result.2 := by
  refine simulateQ_run_preserves_inv_of_query _ (DriverFrame before) ?_ work before (driver_frame_refl before)
  intro query current held result reached
  apply driver_frame_trans before current result.2 held
  cases query with
  | inl presence => exact receive_frame setup.source setup.hmac presence current result reached
  | inr request => exact beacon_old_frame setup selected pairs publicKey challenge exposed owner oneTime request current result reached


private theorem server_old_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : Old.Domain) (before : State n mlSource KemSK P) (result)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
        selected pairs publicKey challenge exposed) query).run before)) : DriverFrame before result.2 := by
  have actual := (server_old setup checks representation seed selected pairs publicKey challenge exposed) before query before
    (fun prior => prior) result reached
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at called
  have bare := count_coins_support _ inner called
  have owners := (tail_quiet setup checks representation seed selected pairs publicKey challenge exposed query (tail before) inner bare).2.1
  have birth := birth_agreement_tail setup checks representation seed selected pairs publicKey challenge exposed query (tail before) inner bare
  exact ⟨actual.1, owners, birth.1, actual.2.2.1⟩

/-- The actual Server driver preserves the same source frame. Its exposed getter may set the provider phase, but cannot clear it or change the owner roster/pool rows. -/
theorem server_driver_source_frame {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
          selected pairs publicKey challenge exposed))) work).run before),
      result.2.front = before.front ∧ result.2.beacons = before.beacons ∧ result.2.provider.1.keys = before.provider.1.keys ∧ Mono before result.2 := by
  refine simulateQ_run_preserves_inv_of_query _ (DriverFrame before) ?_ work before (driver_frame_refl before)
  intro query current held result reached
  apply driver_frame_trans before current result.2 held
  cases query with
  | inl presence => exact receive_frame setup.source setup.hmac presence current result reached
  | inr request => exact server_old_frame setup checks representation seed selected pairs publicKey challenge exposed request current result reached

/-- The actual monitored Beacon driver preserves both role allowances and the owner/pool alignment. Its original callbacks and their zero-install scopes discharge all counter cuts internally. -/
theorem beacon_driver_monitored_quotas {Reader Response Value : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : State n mlSource KemSK P) (world : AttemptState n)
    (server : ServerCapacity before (world.counts .server))
    (beacon : BeaconCapacity before.beacons selected (world.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
            exposed owner oneTime))) work)).run before).run world)) :
    ServerCapacity result.1.2 (result.2.counts .server) ∧
      BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs result.1.2.provider.1.keys result.1.2.beacons := by
  have source := attempt_source_support setup codec route _ before world result reached
  have frame := beacon_driver_source_frame setup selected pairs publicKey challenge exposed owner oneTime work before result.1 source
  have counts : ∀ role, result.2.counts role = world.counts role := by
    intro role
    exact attempt_env_count_free setup codec route role _
      (beacon_driver_hidden_free role setup selected pairs publicKey challenge exposed owner oneTime work before) world result reached
  refine ⟨?_, ?_, ?_⟩
  · have held := server_capacity_frame before result.1.2 (world.counts .server) server
      (congrArg (fun front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State => front.sessions) frame.1) frame.2.2.2
    simpa only [counts .server] using held
  · simpa only [frame.2.1, counts .beacon] using beacon
  · simpa only [frame.2.2.1, frame.2.1] using aligned


private theorem server_capacity_leave (before : State n mlSource KemSK P) (after : Tail n mlSource KemSK P)
    (issued : Nat) (prior : ServerCapacity before issued) (provider : after.provider = before.provider) :
    ServerCapacity (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before after) issued := by
  apply server_capacity_frame before
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before after) issued prior
  · rfl
  · intro set
    change before.provider.2.isSome = true at set
    change after.provider.2.isSome = true
    simpa only [provider] using set

/-- The actual monitored Finish prefix preserves both internal quotas, the exact owner-index alignment and both issued counters. Its authenticated branch still performs the original early-Aborted transition before the driver. -/
theorem beacon_prepare_monitored_quotas {Reader Response : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (index selected : Nat) (packet : Option registration.ResponsePacket)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (before : State n mlSource KemSK P) (world : AttemptState n)
    (server : ServerCapacity before (world.counts .server))
    (beacon : BeaconCapacity before.beacons selected (world.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet)).run (tail before)).run world)) :
    let after := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.1.2
    ServerCapacity after (result.2.counts .server) ∧
      BeaconCapacity after.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs after.provider.1.keys after.beacons ∧ (∀ role, result.2.counts role = world.counts role) := by
  have actual := attempt_source_support setup codec route _ (tail before) world result reached
  have counts : ∀ role, result.2.counts role = world.counts role := by
    intro role
    exact attempt_env_count_free setup codec route role _ (beacon_prepare_attempt_free role setup index packet (tail before)) world result reached
  have provider := prepare_tail_provider setup index packet (tail before) result.1 actual
  have capacity := beacon_prepare_capacity setup index selected (world.counts .beacon) packet (tail before) result.1 beacon actual
  have birth := birth_prepare_tail setup index packet (tail before) result.1 actual
  refine ⟨?_, ?_, ?_, counts⟩
  · have held := server_capacity_leave before result.1.2 (world.counts .server) server provider
    simpa only [counts .server] using held
  · have owners : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.1.2).beacons =
        result.1.2.beacons := rfl
    simpa only [owners, counts .beacon] using capacity
  · exact birthKeep_aligned pairs before _ (birth_leave before result.1.2 birth) aligned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_old_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_old_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_old_hidden_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_old_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_old_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_old_hidden_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_hidden_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_old_hidden_free]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_driver_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_driver_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_driver_hidden_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_old_hidden_free]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_source_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_source_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_source_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.agreement_beacons, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_beacon_agreement]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_source_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_hidden_free]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_driver_source_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_driver_source_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_driver_source_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tail_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_agreement_tail]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_attempt_free, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_tail_provider, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_prepare_tail]
