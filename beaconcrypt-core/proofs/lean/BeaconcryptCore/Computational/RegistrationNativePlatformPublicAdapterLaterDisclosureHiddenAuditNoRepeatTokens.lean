-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeat

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Atom-token accounting is internal to the supported hidden execution. Accept can create one atom token only at the unique provider transition; Build consumes its exact token before any installation. The attempt counter is proof bookkeeping, not an external query or resource premise. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The actual optional one-use token is marked only when its root-reference KEM word is the atom. -/
def atomToken (token : Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) : Bool :=
  token.any fun ready => decide (ready.reference.word = Word.atom)

/-- The count is over the actual live session store, including consumed holes; it is not the retained-history instrumentation. -/
def atomTokens (before : State n mlSource KemSK P) : Nat := before.front.sessions.countP atomToken

private def phaseQuota (before : State n mlSource KemSK P) : Nat := if before.provider.2.isSome then 1 else 0

/-- Issued hidden Server attempts and remaining live atom tokens share one internal phase quota. The counter is supplied by the proof interpreter, never by the client. -/
def ServerCapacity (before : State n mlSource KemSK P) (issued : Nat) : Prop :=
  issued + atomTokens before ≤ phaseQuota before

private theorem phase_quota_mono (before after : State n mlSource KemSK P)
    (mono : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono before after) :
    phaseQuota before ≤ phaseQuota after := by
  cases prior : before.provider.2.isSome with
  | false => simp only [phaseQuota, prior, Bool.false_eq_true, ite_false]; exact Nat.zero_le _
  | true =>
    have next : after.provider.2.isSome = true := mono prior
    simp only [phaseQuota, prior, next, ite_true, le_refl]

/-- Every actual Accept append preserves the internal quota; an atom append consumes the sole unset-to-set transition, even when earlier callbacks failed or used the other role first. -/
theorem server_capacity_accept (before after : State n mlSource KemSK P) (issued : Nat)
    (prior : ServerCapacity before issued) (post : AtomStorePost before after) : ServerCapacity after issued := by
  have quota := phase_quota_mono before after post.1
  rcases post.2 with same | ⟨ready, appended, good⟩
  · have count : atomTokens after = atomTokens before := by simp only [atomTokens, same]
    change issued + atomTokens after ≤ phaseQuota after
    rw [count]
    exact Nat.le_trans prior quota
  · cases word : ready.reference.word with
    | literal value =>
      have count : atomTokens after = atomTokens before := by simp [atomTokens, appended, atomToken, word]
      change issued + atomTokens after ≤ phaseQuota after
      rw [count]
      exact Nat.le_trans prior quota
    | atom =>
      obtain ⟨unset, set⟩ := good word
      change after.provider.2.isSome = true at set
      have zero : issued + atomTokens before = 0 := by
        apply Nat.eq_zero_of_le_zero
        simpa only [ServerCapacity, phaseQuota, unset, Option.isSome_none, Bool.false_eq_true, ite_false] using prior
      have count : atomTokens after = atomTokens before + 1 := by simp [atomTokens, appended, atomToken, word]
      change issued + atomTokens after ≤ phaseQuota after
      simp only [count, phaseQuota, set, ite_true]
      omega

private theorem countP_consumed {A : Type} (p : Option A → Bool) (empty : p none = false)
    (values : List (Option A)) (index : Nat) (value : A) (found : values[index]? = some (some value)) :
    (values.set index none).countP p + (if p (some value) then 1 else 0) = values.countP p := by
  induction values generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      have same : head = some value := Option.some.inj found
      subst head
      simp only [List.set, List.countP_cons, empty, Bool.false_eq_true, ite_false]
      split <;> omega
    | succ index =>
      have actual : tail[index]? = some (some value) := found
      have next := ih index actual
      simp only [List.set, List.countP_cons]
      omega

/-- Taking the actual handle removes precisely its optional atom token; missing and consumed handles change neither count. -/
theorem atom_take_count (before : State n mlSource KemSK P) (handle : Nat) :
    atomTokens (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 +
      (if atomToken (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).1 then 1 else 0) =
      atomTokens before := by
  cases found : before.front.sessions[handle]? with
  | none =>
    simp [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, found, atomTokens, atomToken]
  | some token =>
    cases token with
    | none =>
      simp [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, found, atomTokens, atomToken]
    | some ready =>
      have count := countP_consumed atomToken rfl before.front.sessions handle ready found
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, found, atomTokens] using count

/-- The actual one-use take funds at most one hidden Server attempt from the token it removes, without changing the provider quota. -/
theorem server_capacity_take (before : State n mlSource KemSK P) (issued handle : Nat)
    (prior : ServerCapacity before issued) :
    ServerCapacity (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2
      (issued + if atomToken (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).1 then 1 else 0) := by
  have count := atom_take_count before handle
  have quota : phaseQuota (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 =
      phaseQuota before := rfl
  unfold ServerCapacity at prior ⊢
  rw [quota]
  omega

/-- Every internally maintained Server attempt counter is at most one. -/
theorem server_capacity_bound (before : State n mlSource KemSK P) (issued : Nat)
    (prior : ServerCapacity before issued) : issued ≤ 1 := by
  have quota : phaseQuota before ≤ 1 := by unfold phaseQuota; split <;> omega
  unfold ServerCapacity at prior
  omega

/-- A live atom token proves that no earlier hidden Server attempt has been issued. This derives the local freshness cut from the maintained quota and actual stored token. -/
theorem server_capacity_atom_fresh (before : State n mlSource KemSK P) (issued handle : Nat)
    (prior : ServerCapacity before issued)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : before.front.sessions[handle]? = some (some ready)) (atom : ready.reference.word = Word.atom) :
    issued = 0 := by
  have count := countP_consumed atomToken rfl before.front.sessions handle ready found
  have marked : atomToken (some ready) = true := by simp [atomToken, atom]
  simp only [marked, ite_true] at count
  change (before.front.sessions.set handle none).countP atomToken + 1 = atomTokens before at count
  have quota : phaseQuota before ≤ 1 := by unfold phaseQuota; split <;> omega
  unfold ServerCapacity at prior
  omega

/-- Fewer issued attempts retain the same internal capacity; a refused pre-install branch may leave part of the consumed-token allowance unused. -/
theorem server_capacity_mono (before : State n mlSource KemSK P) (first second : Nat)
    (prior : ServerCapacity before second) (less : first ≤ second) : ServerCapacity before first := by
  unfold ServerCapacity at *
  omega

/-- The actual empty session store and unset provider phase establish zero issued attempts. Surrounding frame fields are irrelevant. -/
theorem server_capacity_empty (before : State n mlSource KemSK P) :
    ServerCapacity {before with front := {before.front with sessions := []}, provider := (before.provider.1, none)} 0 := by
  simp [ServerCapacity, atomTokens, phaseQuota]


open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeBeaconFrontend (Owner)

/-- The selected source owner supplies at most one Beacon attempt. A nonzero internal counter entails that this owner is already terminal. The stored abort snapshot inside initSent is not a terminal owner phase. -/
def BeaconCapacity (owners : RegistrationNativeBeaconFrontend.State mlSource) (selected issued : Nat) : Prop :=
  issued ≤ 1 ∧ (issued ≠ 0 → OwnerFinal owners selected)

/-- Actual source rank growth preserves the Beacon allowance, including creation of other owners. -/
theorem beacon_capacity_up (before after : RegistrationNativeBeaconFrontend.State mlSource) (selected issued : Nat)
    (prior : BeaconCapacity before selected issued) (up : RankUp before after) :
    BeaconCapacity after selected issued := by
  exact ⟨prior.1, fun nonzero => ownerFinal_up before after selected up (prior.2 nonzero)⟩

/-- An owner that can enter the actual Finish prefix has issued no previous selected-owner attempt. -/
theorem beacon_capacity_fresh (owners : RegistrationNativeBeaconFrontend.State mlSource) (selected issued : Nat)
    (prior : BeaconCapacity owners selected issued) (started : OwnerStarted owners selected) : issued = 0 := by
  by_contra nonzero
  exact ownerStarted_final owners selected started (prior.2 nonzero)

/-- The one post callback may issue zero or one attempts; the actual prefix has already made its selected owner terminal. -/
theorem beacon_capacity_spend (before after : RegistrationNativeBeaconFrontend.State mlSource) (selected issued cost : Nat)
    (prior : BeaconCapacity before selected issued) (started : OwnerStarted before selected)
    (final : OwnerFinal after selected) (one : cost ≤ 1) : BeaconCapacity after selected (issued + cost) := by
  have zero := beacon_capacity_fresh before selected issued prior started
  subst issued
  exact ⟨by simpa only [Nat.zero_add] using one, fun _ => final⟩

/-- The empty initial counter is valid at every source owner state; initialization does not need an owner-existence certificate. -/
theorem beacon_capacity_zero (owners : RegistrationNativeBeaconFrontend.State mlSource) (selected : Nat) :
    BeaconCapacity owners selected 0 := by
  exact ⟨Nat.zero_le _, fun nonzero => False.elim (nonzero rfl)⟩

section BeaconPrefix
variable {ι : Type} {base : OracleSpec ι}

/-- Every actual prepare outcome preserves the current attempt allowance. This uses all initSent abort-snapshot branches of the original prefix. -/
theorem beacon_prepare_capacity (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index selected issued : Nat)
    (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (result)
    (prior : BeaconCapacity before.beacons selected issued)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
      (P := P) setup index packet).run before)) :
    BeaconCapacity result.2.beacons selected issued := by
  exact beacon_capacity_up before.beacons result.2.beacons selected issued prior
    (prepare_owner setup index packet before result reached).1

/-- Actual authentication exposes the same stored owner, needs initSent, and leaves it terminal before the driver begins. The active initSent/aborted.ok path is included by the original prepare theorem. -/
theorem beacon_prepare_admission (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (result)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
      (P := P) setup index packet).run before))
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (reply : result.1 = .authenticated owner oneTime authenticated) :
    before.beacons[index]? = some owner ∧ OwnerStarted before.beacons index ∧ OwnerFinal result.2.beacons index := by
  have found := (prepare_auth setup index packet before result reached owner oneTime authenticated reply).1
  obtain ⟨_, alternatives⟩ := prepare_owner setup index packet before result reached
  rcases alternatives with ⟨value, finished, _⟩ | ⟨other, secret, checked, authenticatedResult, started, final⟩
  · rw [reply] at finished
    cases finished
  · exact ⟨found, started, final⟩

/-- A completed atom ready from that actual prepared owner identifies the queried owner index as the selected KEM handle. The roster index equality is an internal source invariant, not a phase or arrival-order premise. -/
theorem beacon_prepared_atom_index (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (prepared)
    (preparedRun : prepared ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
      (P := P) setup index packet).run before))
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (preparedReply : prepared.1 = .authenticated owner oneTime authenticated)
    (indexed : ∀ i (stored : Owner mlSource), before.beacons[i]? = some stored → stored.kemHandle = i)
    (current : State n mlSource KemSK P) (result)
    (driverRun : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
            setup selected pairs publicKey challenge exposed owner oneTime)))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run current))
    (final : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (completed : result.1 = .ok (.completed final (.beacon ready))) (atom : ready.reference.word = Word.atom) :
    index = selected := by
  have found := (prepare_auth setup index packet before prepared preparedRun owner oneTime authenticated preparedReply).1
  have selectedOwner := beacon_driver_selected setup.source setup.hmac setup selected pairs publicKey challenge exposed
    owner oneTime authenticated current result driverRun final ready completed atom
  exact (indexed index owner found).symm.trans selectedOwner

end BeaconPrefix


/-- Other callbacks preserve the Server allowance from their actual session frame and monotone provider phase. -/
theorem server_capacity_frame (before after : State n mlSource KemSK P) (issued : Nat)
    (prior : ServerCapacity before issued) (sessions : after.front.sessions = before.front.sessions)
    (mono : Mono before after) : ServerCapacity after issued := by
  have quota := phase_quota_mono before after mono
  have counts : atomTokens after = atomTokens before := congrArg (List.countP atomToken) sessions
  unfold ServerCapacity at prior ⊢
  rw [counts]
  exact prior.trans quota

section Build
variable {E ι : Type} {base : OracleSpec ι} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The actual arbitrary-hide Build consumes its exact atom token before publication and preserves the resulting internal quota on every reply, including refusal and allocation failures. Whether that allowance is actually spent at an install is proved at the service leaf. -/
theorem server_capacity_build
    (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (issued : Nat) (prior : ServerCapacity before issued) (result)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
      hide setup credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    ServerCapacity result.2 (issued + if atomToken
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).1 then 1 else 0) := by
  have framed := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame
    (fun request => StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request))
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve reservePeer)
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service hide setup.source view failure allocation
      erased helper (RegistrationNativeMldsa.owned mlSource credential) writer hmac before) handle application before.front
  rw [world_build_run] at reached
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend at reached
  rw [← framed, StateT.run_map, Functor.map_map, support_map] at reached
  obtain ⟨inner, _, rfl⟩ := reached
  exact server_capacity_take before issued handle prior

end Build

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atomToken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atomToken

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atomToken excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atomTokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atomTokens

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atomTokens excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ServerCapacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ServerCapacity

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ServerCapacity excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_accept

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_accept excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_take_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_take_count

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_take_count excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_take

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_take excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_bound excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_atom_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_atom_fresh

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_atom_fresh excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_mono excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_empty

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_empty excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.BeaconCapacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.BeaconCapacity

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.BeaconCapacity excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_up

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_up excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_fresh

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_fresh excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_spend

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_spend excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_capacity_zero excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_capacity

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_capacity includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_owner]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_admission

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_admission includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_owner, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_auth]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepared_atom_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepared_atom_index

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepared_atom_index includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_selected, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_auth]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_frame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_build

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_build includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_take]
