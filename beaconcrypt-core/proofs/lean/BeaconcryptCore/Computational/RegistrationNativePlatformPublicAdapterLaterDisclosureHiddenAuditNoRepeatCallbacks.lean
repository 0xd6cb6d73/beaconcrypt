-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatDriver

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The complete original Finish client preserves the source quotas. Its actual authentication prefix makes the selected owner terminal before any driver/post work; no phase or arrival-order condition is supplied by the caller. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Role Slot)
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
  (finish finishHandler readySlot postTail agreementBeacon handler liftOld prepareTail slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {P ι KemSK Reader Response : Type} {base : OracleSpec ι}

private theorem attempt_join_tail {Value : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : StateT (Tail n mlSource KemSK P) (OracleComp (EnvEffects n)) Value)
    (before : State n mlSource KemSK P) (book : AttemptState n) :
    ((simulateQ (attemptEnv setup codec route)
      ((fun result => (result.1, leave tailLens before result.2)) <$> work.run (tail before))).run book) =
    (fun result => ((result.1.1, leave tailLens before result.1.2), result.2)) <$>
      (((attemptSource setup codec route work).run (tail before)).run book) := by
  simp only [simulateQ_map, StateT.run_map]
  rfl

private theorem post_source_frame (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) (before : State n mlSource KemSK P) (result)
    (reached : result ∈ support ((postTail slot setup wire index owner ready output).run (tail before))) :
    let after := leave tailLens before result.2
    after.front = before.front ∧ after.provider = before.provider ∧
      RankUp before.beacons after.beacons ∧ BirthKeep before after := by
  have provider := run_frontend_provider slot
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter setup wire index owner ready output)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_quiet setup wire index owner ready output)
    (tail before) result reached
  have birth := birth_run_frontend slot _
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_quiet setup wire index owner ready output)
    (kk_entryAfter setup wire index owner ready output) (tail before) result reached
  exact ⟨rfl, provider, (post_owner slot setup wire index owner ready output (tail before) result reached).1,
    birth_leave before result.2 birth⟩

private theorem post_monitored_quotas
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (slot : Option (Slot n)) (index selected : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (before : State n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before (book.counts .server))
    (beacon : BeaconCapacity before.beacons selected (book.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons)
    (spend : slot.isSome = true → book.counts .beacon = 0 ∧ OwnerFinal before.beacons selected)
    (result) (reached : result ∈ support (((attemptSource setup codec route
      (postTail slot setup wire index owner ready output)).run (tail before)).run book)) :
    let after := leave tailLens before result.1.2
    ServerCapacity after (result.2.counts .server) ∧
      BeaconCapacity after.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs after.provider.1.keys after.beacons := by
  have actual := attempt_source_support setup codec route _ (tail before) book result reached
  have frame := post_source_frame slot setup wire index owner ready output before result.1 actual
  have serverZero : result.2.counts .server = book.counts .server := by
    apply attempt_env_count_free setup codec route .server _ _ book result reached
    simpa using
      beacon_post_attempt_bound .server slot setup wire index owner ready output (tail before)
  have serverHeld := server_capacity_frame before (leave tailLens before result.1.2) (book.counts .server) server
    (congrArg (fun front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State => front.sessions) frame.1)
    (fun set => by
      change before.provider.2.isSome = true at set
      change result.1.2.provider.2.isSome = true
      have provider : result.1.2.provider = before.provider := frame.2.1
      simpa only [provider] using set)
  refine ⟨?_, ?_, birthKeep_aligned pairs before _ frame.2.2.2 aligned⟩
  · simpa only [serverZero] using serverHeld
  · by_cases someSlot : slot.isSome = true
    · have allowance := attempt_env_count_bound setup codec route .beacon _ 1
        (by simpa only [true_and, and_self, ite_true, someSlot] using
          beacon_post_attempt_bound .beacon slot setup wire index owner ready output (tail before)) book result reached
      obtain ⟨zero, terminal⟩ := spend someSlot
      exact ⟨by simpa only [zero, Nat.zero_add] using allowance,
        fun _ => ownerFinal_up before.beacons _ selected frame.2.2.1 terminal⟩
    · have zeroCount : result.2.counts .beacon = book.counts .beacon := by
        apply attempt_env_count_free setup codec route .beacon _ _ book result reached
        simpa [someSlot] using
          beacon_post_attempt_bound .beacon slot setup wire index owner ready output (tail before)
      simpa only [zeroCount] using beacon_capacity_up before.beacons _ selected (book.counts .beacon) beacon frame.2.2.1

private noncomputable def finishPostSource
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (completed : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    StateT (State n mlSource KemSK P) (OracleComp (EnvEffects n)) (RustM (Option Pqxdh.Bytes)) := fun before =>
  (fun result => (result.1, leave tailLens before result.2)) <$>
    (postTail (readySlot (slotOf true) before completed) setup wire index owner completed
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf
        setup.source setup.hmac before.entries completed)).run (tail before)

private theorem finish_monitored_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n mlSource KemSK P) (book : AttemptState n) :
    (((attemptSource setup codec route (finish (slotOf true) setup.hmac
      (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index packet)).run before).run book) =
    (((attemptSource setup codec route ((finishHandler (slotOf true) setup.hmac
      (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index packet) (.inl ()))).run before).run book) >>=
      fun first => match first.1.1 with
      | .finished reply => pure ((reply, first.1.2), first.2)
      | .authenticated owner oneTime authenticated =>
        (((attemptSource setup codec route (simulateQ (handler setup.source setup.hmac
          (liftOld (agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime)))
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated))).run first.1.2).run first.2) >>=
          fun middle =>
          (((attemptSource setup codec route (finishPostSource setup wire index owner
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1.1))).run middle.1.2).run middle.2) := by
  change (simulateQ (attemptEnv setup codec route) ((simulateQ
    (finishHandler (slotOf true) setup.hmac (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run before)).run book = _
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run]
  simp only [StateT.run_bind]
  apply bind_congr
  intro first
  rcases first with ⟨⟨prepared, after⟩, reached⟩
  cases prepared with
  | finished reply => rfl
  | authenticated owner oneTime authenticated =>
    dsimp only
    change (((simulateQ ((attemptEnv setup codec route).mapStateTBase
      (handler setup.source setup.hmac (liftOld
        (agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime))))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run after).run reached >>= _) = _
    rw [← QueryImpl.simulateQ_mapStateTBase_run]
    rfl

private theorem driver_slot_selected
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : Tail n mlSource KemSK P) (prepared)
    (preparedRun : prepared ∈ support ((prepareTail setup index packet).run before))
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (preparedReply : prepared.1 = .authenticated owner oneTime authenticated)
    (indexed : ∀ i (stored : Owner mlSource), before.beacons[i]? = some stored → stored.kemHandle = i)
    (current : State n mlSource KemSK P) (result)
    (driverRun : result ∈ support ((simulateQ (handler setup.source setup.hmac (liftOld
      (agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime)))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run current))
    (hasSlot : (readySlot (slotOf true) result.2
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result.1)).isSome = true) :
    index = selected := by
  cases outcome : result.1 with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion, outcome, readySlot] at hasSlot
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion, outcome, readySlot] at hasSlot
  | ok value =>
    cases value with
    | native frame => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion, outcome, readySlot] at hasSlot
    | completed final completed =>
      cases completed with
      | server ready => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion, outcome, readySlot] at hasSlot
      | rejected => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion, outcome, readySlot] at hasSlot
      | beacon ready =>
        have atom : ready.reference.word = Word.atom := by
          cases word : ready.reference.word with
          | atom => rfl
          | literal bytes => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion,
              outcome, readySlot, slotOf, word] at hasSlot
        exact beacon_prepared_atom_index setup selected pairs publicKey challenge exposed index packet before prepared preparedRun
          owner oneTime authenticated preparedReply indexed current result driverRun final ready outcome atom

/-- The complete actual hidden Finish preserves both issued-install quotas and the pool/owner-index invariant. All prepare, driver, opening, installation-refusal and terminal branches use their original supported executions. No role-order, source-origin or freshness certificate is supplied. -/
theorem finish_monitored_quotas
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before (book.counts .server))
    (beacon : BeaconCapacity before.beacons selected (book.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route (finish (slotOf true) setup.hmac
      (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index packet)).run before).run book)) :
    ServerCapacity result.1.2 (result.2.counts .server) ∧
      BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs result.1.2.provider.1.keys result.1.2.beacons := by
  rw [finish_monitored_run] at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨first, firstRun, later⟩ := reached
  change first ∈ support ((simulateQ (attemptEnv setup codec route)
    ((fun result => (result.1, leave tailLens before result.2)) <$>
      (prepareTail setup index packet).run (tail before))).run book) at firstRun
  rw [attempt_join_tail] at firstRun
  simp only [support_map] at firstRun
  obtain ⟨prepared, preparedRun, rfl⟩ := firstRun
  have preHeld := beacon_prepare_monitored_quotas setup codec route index selected packet pairs before book
    server beacon aligned prepared preparedRun
  have preparedActual := attempt_source_support setup codec route _ (tail before) book prepared preparedRun
  cases reply : prepared.1.1 with
  | finished value =>
    simp only [reply, mem_support_pure_iff] at later
    subst result
    exact ⟨preHeld.1, preHeld.2.1, preHeld.2.2.1⟩
  | authenticated owner oneTime authenticated =>
    simp only [reply] at later
    simp only [mem_support_bind_iff] at later
    obtain ⟨middle, middleRun, postRun⟩ := later
    have middleActual := attempt_source_support setup codec route _ _ _ middle middleRun
    have middleHeld := beacon_driver_monitored_quotas setup codec route selected pairs publicKey challenge exposed owner oneTime
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
      (leave tailLens before prepared.1.2) prepared.2 preHeld.1 preHeld.2.1 preHeld.2.2.1 middle middleRun
    let completed := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1.1
    let slot := readySlot (slotOf true) middle.1.2 completed
    let output := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf
      setup.source setup.hmac middle.1.2.entries completed
    change result ∈ support ((simulateQ (attemptEnv setup codec route)
      ((fun result => (result.1, leave tailLens middle.1.2 result.2)) <$>
        (postTail slot setup wire index owner completed output).run (tail middle.1.2))).run middle.2) at postRun
    rw [attempt_join_tail] at postRun
    simp only [support_map] at postRun
    obtain ⟨posted, postedRun, rfl⟩ := postRun
    apply post_monitored_quotas setup codec route wire slot index selected owner completed output pairs middle.1.2 middle.2
      middleHeld.1 middleHeld.2.1 middleHeld.2.2 _ posted postedRun
    intro slotPresent
    have chosen := driver_slot_selected setup selected pairs publicKey challenge exposed index packet
      (tail before) prepared.1 preparedActual owner oneTime authenticated reply aligned.2.2
      (leave tailLens before prepared.1.2) middle.1 middleActual slotPresent
    have admission := beacon_prepare_admission setup index packet (tail before) prepared.1 preparedActual
      owner oneTime authenticated reply
    have started : OwnerStarted before.beacons selected := by
      change OwnerStarted (tail before).beacons selected
      simpa only [chosen] using admission.2.1
    have zero := beacon_capacity_fresh before.beacons selected (book.counts .beacon) beacon started
    have middleCount := attempt_env_count_free setup codec route .beacon _
      (beacon_driver_hidden_free .beacon setup selected pairs publicKey challenge exposed owner oneTime
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
        (leave tailLens before prepared.1.2)) prepared.2 middle middleRun
    have frame := beacon_driver_source_frame setup selected pairs publicKey challenge exposed owner oneTime
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
      (leave tailLens before prepared.1.2) middle.1 middleActual
    refine ⟨middleCount.trans ((preHeld.2.2.2 .beacon).trans zero), ?_⟩
    have terminal : OwnerFinal (leave tailLens before prepared.1.2).beacons selected := by
      change OwnerFinal prepared.1.2.beacons selected
      simpa only [chosen] using admission.2.2
    simpa only [frame.2.1] using terminal

section AcceptQuota
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

private theorem accept_auth_hidden_free (role : Role) (crypto : Pqxdh.Crypto)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet).IsQueryBoundP
      (HiddenEnv role) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  cases query <;> simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks,
    HiddenEnv, hiddenAttempt, isQueryBoundP_query_iff]

/-- The complete original Accept issues no hidden installation request. Authentication, reservation, retention and every agreement response keep their actual effects and optional failures. -/
theorem accept_hidden_attempt_free (role : Role) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (packet : registration.InitPacket) (before : State n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
        selected pairs publicKey challenge exposed) crypto verify reserveRegistration packet).run before).IsQueryBoundP
      (HiddenEnv role) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
  apply (isQueryBoundP_false _ 0).simulateQ_run_StateT_of_step
  intro query current
  rcases query with (driver | ready) | side
  · change ((handler setup.source setup.hmac (liftOld
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
        selected pairs publicKey challenge exposed)) driver).run current).IsQueryBoundP (HiddenEnv role) 0
    simpa only [simulateQ_spec_query] using server_driver_hidden_free role setup checks representation seed selected pairs publicKey
      challenge exposed (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.query driver) current
  · exact local_hidden_free role _ current
  · cases side with
    | view | tick | pin => trivial
    | authenticate pin packet =>
      change ((fun reply => (reply, current)) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv crypto verify pin packet).IsQueryBoundP (HiddenEnv role) 0
      rw [isQueryBoundP_map_iff]
      exact accept_auth_hidden_free role crypto verify pin packet
    | reserve =>
      change ((fun result => (result.1, {current with platform := result.2})) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (reserveRegistration.run current.platform)).IsQueryBoundP
          (HiddenEnv role) 0
      rw [isQueryBoundP_map_iff]
      exact coins_hidden_free role _

/-- Every supported actual monitored Accept preserves both issued-install quotas and the same pool/owner-index alignment. The unset-to-set atom-token law and actual Server agreement are supplied internally. -/
theorem accept_monitored_quotas
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (packet : registration.InitPacket) (before : State n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before (book.counts .server))
    (beacon : BeaconCapacity before.beacons selected (book.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
          selected pairs publicKey challenge exposed) crypto verify reserveRegistration packet)).run before).run book)) :
    ServerCapacity result.1.2 (result.2.counts .server) ∧
      BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs result.1.2.provider.1.keys result.1.2.beacons := by
  have actual := attempt_source_support setup codec route _ before book result reached
  have counts : ∀ role, result.2.counts role = book.counts role := by
    intro role
    exact attempt_env_count_free setup codec route role _
      (accept_hidden_attempt_free role setup checks representation seed selected pairs publicKey challenge exposed crypto verify
        reserveRegistration packet before) book result reached
  have atomStore := accept_atom_store setup.source setup.hmac _ crypto verify reserveRegistration
    (server_old setup checks representation seed selected pairs publicKey challenge exposed) packet before result.1 actual
  have frame := acc_accept setup checks representation seed selected pairs publicKey challenge setup.source setup.hmac crypto verify
    reserveRegistration exposed packet before result.1 actual
  have birth := birth_accept setup checks representation seed selected pairs publicKey challenge setup.source setup.hmac crypto verify
    reserveRegistration exposed packet before result.1 actual
  refine ⟨?_, ?_, birthKeep_aligned pairs before result.1.2 birth aligned⟩
  · simpa only [counts .server] using server_capacity_accept before result.1.2 (book.counts .server) server atomStore
  · simpa only [counts .beacon, frame.beacons] using beacon

end AcceptQuota

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_admission, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_selected, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_hidden_attempt_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_hidden_attempt_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_hidden_attempt_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_old_hidden_free, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_atom_store, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acc_accept, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_accept]
