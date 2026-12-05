-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeAccept
/-! Session-store, parsed-Accept counter and provider-phase frames of the decorated known client (A-FA-17 step V3, clause 1).

`SessKeep e e'` says that the live session store, the parsed-Accept counter and the early-provider phase are unchanged. Every quiet callback (`quiet_keep`) and the decorated Finish (`ghost_finish_keep`) satisfy it; the Build callback replaces the store by the store after taking its handle and keeps counter and provider (`template_build_front`). At the native level: `native_keep` (every query other than Accept and Build) and `native_build_front`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## The frames -/

/-- Live session store, parsed-Accept counter and early-provider phase unchanged. -/
def SessKeep (e e' : State n mlSource KemSK P) : Prop :=
  e'.front.sessions = e.front.sessions ∧ e'.parsedAccepts = e.parsedAccepts ∧ e'.provider.2 = e.provider.2

theorem sessKeep_refl (e : State n mlSource KemSK P) : SessKeep e e := ⟨rfl, rfl, rfl⟩

theorem sessKeep_trans (a b c : State n mlSource KemSK P) (first : SessKeep a b) (second : SessKeep b c) : SessKeep a c :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

/-- Tail frame: parsed-Accept counter and provider phase unchanged. -/
def TailKeep (t t' : Tail n mlSource KemSK P) : Prop := t'.parsedAccepts = t.parsedAccepts ∧ t'.provider.2 = t.provider.2

theorem leave_keep (e : State n mlSource KemSK P) (t : Tail n mlSource KemSK P) (kept : TailKeep (tail e) t) :
    SessKeep e (leave tailLens e t) := ⟨rfl, kept.1, kept.2⟩

/-- Core frame: parsed-Accept counter and provider phase unchanged. -/
def CoreKeep (c c' : Core n mlSource KemSK P) : Prop := c'.parsedAccepts = c.parsedAccepts ∧ c'.provider.2 = c.provider.2

/-! ## Finish -/

section Finish
variable {ι : Type} {base : OracleSpec ι}

theorem run_frontend_keep {Value : Type} (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot work
      quiet).run before)) : TailKeep before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend, StateT.run, support_map] at mem
  obtain ⟨r, -, rfl⟩ := mem
  exact ⟨rfl, rfl⟩

theorem prepare_tail_keep (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail (P := P) setup
      index packet).run before)) : TailKeep before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail, StateT.run_bind,
    StateT.run_get, pure_bind] at mem
  split at mem
  · simp only [StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    exact ⟨rfl, rfl⟩
  · split at mem
    · split at mem
      · simp only [StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        exact ⟨rfl, rfl⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        exact ⟨rfl, rfl⟩
      · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail, StateT.run_bind,
          mem_support_bind_iff] at mem
        obtain ⟨r, called, mem⟩ := mem
        have first := run_frontend_keep _ _ _ _ r called
        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail at mem
        split at mem
        all_goals first
          | (simp only [StateT.run_pure, mem_support_pure_iff] at mem
             subst mem
             exact first)
          | (simp only [StateT.run_map, support_map] at mem
             obtain ⟨z, called, rfl⟩ := mem
             have second := run_frontend_keep _ _ _ _ z called
             exact ⟨second.1.trans first.1, second.2.trans first.2⟩)
    all_goals
      simp only [StateT.run_pure, mem_support_pure_iff] at mem
      subst mem
      exact ⟨rfl, rfl⟩

/-- The Beacon agreement on the tail keeps the parsed-Accept counter and the provider phase. -/
theorem beacon_agreement_keep (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (t : Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected
      pairs publicKey challenge exposed owner oneTime query).run t)) : TailKeep t r.2 := by
  change r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup
    selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run
      { t with world := { t.world with requests := t.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }) at hr
  rcases query with ⟨request, current⟩
  cases request
  case decapsulate ciphertext =>
    cases ciphertext with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at hr
      subst hr
      exact ⟨rfl, rfl⟩
    | some ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_map, simulateQ_spec_query,
        StateT.run_map, support_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at hq
      have inner := count_coins_support _ q hq
      rw [support_map] at inner
      obtain ⟨w, hw, rfl⟩ := inner
      exact ⟨rfl, early_pool_phase setup selected pairs publicKey challenge _ _ w hw⟩
  case encapsulate key =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl⟩
  case root request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_pure,
      mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl⟩
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_lift,
      mem_support_bind_iff, mem_support_pure_iff] at hr
    obtain ⟨w, -, rfl⟩ := hr
    exact ⟨rfl, rfl⟩

/-- The decorated World Finish keeps the live session store, the parsed-Accept counter and the provider phase. -/
theorem ghost_finish_keep (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostFinish setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
        challenge exposed) setup wire index packet).run s), SessKeep s.1 y.2.1 := by
  refine simulateQ_run_preserves_inv_of_query _ (fun s' => SessKeep s.1 s'.1) ?_ _ s (sessKeep_refl s.1)
  intro query s' held z hz
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s' z hz
  refine sessKeep_trans _ _ _ held ?_
  rcases query with ⟨⟩ | ⟨owner, oneTime, query | ready⟩
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, StateT.run,
      support_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact leave_keep _ _ (prepare_tail_keep setup index packet _ q hq)
  · rcases query with selected' | query
    · rcases world_receive_shape setup.source setup.hmac selected' s'.1 r hr with refused | ⟨output, received⟩
      · subst refused
        exact sessKeep_refl _
      · subst received
        exact sessKeep_refl _
    · change r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
          challenge exposed owner oneTime) query).run s'.1) at hr
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      exact leave_keep _ _ (beacon_agreement_keep setup selected pairs publicKey challenge exposed owner oneTime query _ q hq)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, StateT.run,
      support_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact leave_keep _ _ (run_frontend_keep _ _ _ _ q hq)

end Finish

/-! ## Quiet callbacks -/

section Quiet
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

theorem trusted_core_keep (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks
      representation created selected pairs publicKey challenge query).run before)) : CoreKeep before y.2 := by
  rcases query with query | query | (query | key)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore, StateT.run_lift, mem_support_bind_iff,
      mem_support_pure_iff] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore, StateT.run, support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact ⟨rfl, rfl⟩
  · cases query with
    | create =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at mem
      have inner := count_coins_support _ y mem
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore, StateT.run,
        support_map] at inner
      obtain ⟨r, called, rfl⟩ := inner
      exact ⟨rfl, early_pool_phase setup selected pairs publicKey challenge _ _ r called⟩
    | reveal handle =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at mem
      have inner := count_coins_support _ y mem
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore, StateT.run,
        support_map] at inner
      obtain ⟨r, called, rfl⟩ := inner
      exact ⟨rfl, early_pool_phase setup selected pairs publicKey challenge _ _ r called⟩
    | decapsulate handle ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, StateT.run_pure,
        mem_support_pure_iff] at mem
      subst mem
      exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, StateT.run_pure,
      mem_support_pure_iff] at mem
    subst mem
    exact ⟨rfl, rfl⟩

theorem bundle_core_keep (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks
      representation created selected pairs publicKey challenge writer query).run before)) : CoreKeep before y.2 := by
  rcases query with query | query
  · exact trusted_core_keep setup checks representation created selected pairs publicKey challenge query before y mem
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore, StateT.run, support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact ⟨rfl, rfl⟩

theorem core_block_keep {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (leaf : ∀ query before, ∀ y ∈ support ((handler query).run before), CoreKeep before y.2)
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V)
    (finish : V → R) (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock handler work
      finish).run before)) : CoreKeep before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock, StateT.run,
    mem_support_bind_iff, mem_support_pure_iff] at mem
  obtain ⟨r, called, rfl⟩ := mem
  exact simulateQ_run_preserves_inv_of_query handler (fun c => CoreKeep before c)
    (fun query c prior z hz => ⟨(leaf query c z hz).1.trans prior.1, (leaf query c z hz).2.trans prior.2⟩) _ before
    ⟨rfl, rfl⟩ r called

/-- Every World quiet callback keeps the live session store, the parsed-Accept counter and the provider phase. -/
theorem quiet_keep (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks
      representation created selected pairs publicKey challenge writer query rootFree).run before)) :
    SessKeep before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, support_map] at mem
  obtain ⟨c, called, rfl⟩ := mem
  suffices kept : CoreKeep (entryCore before) c.2 from ⟨rfl, kept.1, kept.2⟩
  rcases query with (coin | command) | oversized
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore] at called
    rw [lift_state _ _ c called]
    exact ⟨rfl, rfl⟩
  · cases command
    case create edPin mlPin keyId =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet] at called
      split at called
      · rw [StateT.run_map, support_map] at called
        obtain ⟨z, inner, rfl⟩ := called
        exact core_block_keep _ (fun q b z hz => trusted_core_keep setup checks representation created selected pairs
          publicKey challenge q b z hz) _ _ _ z inner
      · rw [StateT.run_pure, mem_support_pure_iff] at called
        subst called
        exact ⟨rfl, rfl⟩
    case bundle owner =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet] at called
      rw [StateT.run_map, support_map] at called
      obtain ⟨z, inner, rfl⟩ := called
      exact core_block_keep _ (fun q b z hz => bundle_core_keep setup checks representation created selected pairs
        publicKey challenge writer q b z hz) _ _ _ z inner
    case accept | build | finish => exact False.elim rootFree
    case hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore] at called
      rw [lift_state _ _ c called]
      exact ⟨rfl, rfl⟩
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet, StateT.run_pure,
        mem_support_pure_iff] at called
      subst called
      exact ⟨rfl, rfl⟩
  · cases oversized
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet, StateT.run_pure,
        mem_support_pure_iff] at called
      subst called
      exact ⟨rfl, rfl⟩

end Quiet

/-! ## Template and native levels -/

section Template
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- Every World family callback other than Accept, Build and Finish is a quiet callback and keeps the frame. -/
theorem family_quiet_keep (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (hide : State n mlSource KemSK P → Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (notAccept : ∀ raw, query ≠ .inl (.inr (.accept raw)))
    (notBuild : ∀ session payload, query ≠ .inl (.inr (.build session payload)))
    (notFinish : ∀ owner raw, query ≠ .inl (.inr (.finish owner raw))) (e : State n mlSource KemSK P) :
    ∀ r ∈ support ((family setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper hide exposed query).run e), SessKeep e r.2 := by
  rcases query with (coin | command) | refused
  · exact quiet_keep setup checks representation created selected pairs publicKey challenge writer _ (by trivial) e
  · cases command
    case accept raw => exact absurd rfl (notAccept raw)
    case build session payload => exact absurd rfl (notBuild session payload)
    case finish owner raw => exact absurd rfl (notFinish owner raw)
    all_goals exact quiet_keep setup checks representation created selected pairs publicKey challenge writer _ (by trivial) e
  · cases refused
    all_goals exact quiet_keep setup checks representation created selected pairs publicKey challenge writer _ (by trivial) e

/-- Every decorated template query other than Accept and Build keeps the frame. -/
theorem template_keep (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (notAccept : ∀ raw, query ≠ .inl (.inr (.accept raw)))
    (notBuild : ∀ session payload, query ≠ .inl (.inr (.build session payload))) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inl (ordinal, query))).run s),
      SessKeep s.1 y.2.1 := by
  intro y hy
  by_cases isFinish : ∃ owner raw, query = .inl (.inr (.finish owner raw))
  · obtain ⟨owner, raw, rfl⟩ := isFinish
    change y ∈ support ((RegistrationNativeRawAdapter.resultOption <$> ghostFinish setup.hmac
      (agreementBeacon setup selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.finish owner raw))))))
      setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
      (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run s) at hy
    rw [StateT.run_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ghost_finish_keep setup selected pairs publicKey challenge _ _ owner _ s z hz
  · have notFinish : ∀ owner raw, query ≠ .inl (.inr (.finish owner raw)) :=
      fun owner raw same => isFinish ⟨owner, raw, same⟩
    have generic : y ∈ support ((tap (templateService setup checks representation created selected pairs publicKey challenge
        writer credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
        (.inl (ordinal, query))) (fun _ _ log => log)).run s) := by
      rcases query with (coin | command) | refused
      · exact hy
      · cases command
        case build session payload => exact absurd rfl (notBuild session payload)
        case finish owner raw => exact absurd rfl (notFinish owner raw)
        all_goals exact hy
      · cases refused <;> exact hy
    obtain ⟨r, hr, rfl⟩ := tap_support _ _ s y generic
    exact family_quiet_keep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper created selected pairs publicKey challenge (slotOf false) _ query notAccept notBuild notFinish
      s.1 r hr

/-- The decorated template Build replaces the live store by the store after taking its handle and keeps counter and provider. -/
theorem template_build_front (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.build session payload))))).run s),
      y.2.1.front.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take session s.1.front).2.sessions ∧
        y.2.1.parsedAccepts = s.1.parsedAccepts ∧ y.2.1.provider = s.1.provider := by
  intro y hy
  simp only [ghostTemplate, tap, StateT.run, support_map] at hy
  obtain ⟨r, mem, rfl⟩ := hy
  change r ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
    build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
      (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1) at mem
  rw [StateT.run_map, support_map] at mem
  obtain ⟨q, built, rfl⟩ := mem
  have framed := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame
    (fun request => StateT.lift (adHashEnv request)) pin (reserve reservePeer) present
    (service (slotOf false) setup.source view failure allocation erased helper (RegistrationNativeMldsa.owned mlSource credential)
      writer setup.hmac s.1) session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) s.1.front
  rw [world_build_run] at built
  unfold frontend at built
  rw [← framed, StateT.run_map, Functor.map_map, support_map] at built
  obtain ⟨inner, -, rfl⟩ := built
  exact ⟨rfl, rfl, rfl⟩

/-- Every decorated environment step other than Accept and Build keeps the frame. -/
theorem step_keep (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvQuery) (notAccept : ∀ raw, command.val ≠ .accept raw)
    (notBuild : ∀ session payload, command.val ≠ .build session payload) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared command).run s)) :
    SessKeep s.1.entry y.2.1.entry := by
  have annotated : ∀ (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain),
      (∀ raw, low ≠ .inl (.inr (.accept raw))) → (∀ session payload, low ≠ .inl (.inr (.build session payload))) →
      ∀ z ∈ support ((ghostAnnotated setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper selectedAccept selected prepared low).run s),
        SessKeep s.1.entry z.2.1.entry := by
    intro low na nb z hz
    obtain ⟨r, hr, -, entry, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared low s z hz
    rw [entry]
    exact template_keep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper _ _ _ _ _ _ _ low na nb _ r hr
  rcases command with ⟨command, environment⟩
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command))).run s) at hy
  cases command with
  | accept raw => exact absurd rfl (notAccept raw)
  | build session payload => exact absurd rfl (notBuild session payload)
  | _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      repeat' split at hy
      all_goals first
        | (simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
           subst hy
           exact sessKeep_refl _)
        | (simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
           exact annotated _ (fun _ same => by simp at same) (fun _ _ same => by simp at same) _ hy)

/-- Native-level frame of every decorated query other than Accept and Build (any World). -/
theorem native_keep {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (notAccept : ∀ raw, query ≠ .inr (.accept raw))
    (notBuild : ∀ session payload, query ≠ .inr (.build session payload))
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run x)) :
    SessKeep x.1.1.entry y.2.1.1.entry := by
  have bare := native_bare _ _ world _ x y hy
  by_cases quiet : NonEnv query
  · obtain ⟨platform, same⟩ := native_quiet_state _ reserveFrame query quiet x.1 _ bare
    rw [show y.2.1 = _ from same]
    exact ⟨rfl, rfl, rfl⟩
  · rcases query with coin | command
    · exact absurd trivial quiet
    · cases command
      case accept raw => exact absurd rfl (notAccept raw)
      case build session payload => exact absurd rfl (notBuild session payload)
      all_goals first
        | exact absurd trivial quiet
        | (simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
            RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
            StateT.run] at bare
           exact step_keep setup checks representation writer credential view failure allocation reserveRegistration
             reservePeer erased helper selectedAccept selected prepared _ (fun _ same => by simp at same)
             (fun _ _ same => by simp at same) x.1 _ (support_simulate_subset _ _ bare))

/-- Native-level summary of a decorated Build query (any World) on the live store: counter and provider are kept, and the store is either unchanged (oversized payload) or the store after taking the handle. -/
theorem native_build_front {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (session : Nat)
    (payload : Option Pqxdh.Bytes) (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.build session payload))).run x)) :
    y.2.1.1.entry.parsedAccepts = x.1.1.entry.parsedAccepts ∧ y.2.1.1.entry.provider = x.1.1.entry.provider ∧
      (y.2.1.1.entry.front.sessions = x.1.1.entry.front.sessions ∨
        y.2.1.1.entry.front.sessions =
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take session x.1.1.entry.front).2.sessions) := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  have stepped := support_simulate_subset _ _ bare
  have annotated : ∀ (payload : Option (Slice U8)) z, z ∈ support ((ghostAnnotated setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.build session payload)))).run x.1) →
      z.2.1.entry.parsedAccepts = x.1.1.entry.parsedAccepts ∧ z.2.1.entry.provider = x.1.1.entry.provider ∧
        (z.2.1.entry.front.sessions = x.1.1.entry.front.sessions ∨
          z.2.1.entry.front.sessions =
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take session x.1.1.entry.front).2.sessions) := by
    intro payload z hz
    obtain ⟨r, hr, -, entry, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ x.1 z hz
    rw [entry]
    obtain ⟨front, parsed, provider⟩ := template_build_front setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper _ _ _ _ _ _ _ session payload _ r hr
    exact ⟨parsed, provider, .inr front⟩
  change (y.1, y.2.1) ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build session payload)))).run x.1) at stepped
  cases payload with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
    exact annotated none _ stepped
  | some bytes =>
    simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at stepped
    split at stepped
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
      exact annotated _ _ stepped
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at stepped
      have same : y.2.1 = x.1 := congrArg Prod.snd stepped
      rw [same]
      exact ⟨rfl, rfl, .inl rfl⟩

end Template

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.SessKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.SessKeep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sessKeep_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sessKeep_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sessKeep_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.sessKeep_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TailKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TailKeep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.leave_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.leave_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.CoreKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.CoreKeep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.run_frontend_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.run_frontend_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_tail_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_tail_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_agreement_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_agreement_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.trusted_core_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.trusted_core_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundle_core_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundle_core_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.core_block_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.core_block_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.family_quiet_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.family_quiet_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_build_front' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_build_front

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_front' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_front
