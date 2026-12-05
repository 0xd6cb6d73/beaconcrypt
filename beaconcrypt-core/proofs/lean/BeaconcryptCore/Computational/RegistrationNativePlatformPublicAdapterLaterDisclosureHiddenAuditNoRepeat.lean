-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFixedControllers

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Binding1440 step1 concerns every actual hidden installation attempt whose administrative gate passes. The local monitor records exactly a violation of that property in the unchanged guarded World run; it is proof instrumentation, not the package audit. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec)

private def InstallFresh {n : Nat} (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n) : Prop :=
  match query with
  | .inr (.inl (.inr (.installServer keyId _ (.hidden slot)))) =>
      PqxdhRecordLiftWorld.ServerVacant before keyId → before.used slot .server = false
  | .inr (.inl (.inr (.installBeacon owner _ (.hidden slot)))) =>
      PqxdhRecordLiftWorld.BeaconReady before owner → before.used slot .beacon = false
  | _ => True

private noncomputable def watchInstalls {n : Nat} {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT (PqxdhRecordLiftWorld.State n × Bool) ProbComp) := by
  classical
  exact fun query before => do
    let result ← (CborRecordWorldSimulation.guarded setup codec route query).run before.1
    pure (result.1, (result.2, before.2 || !decide (InstallFresh query before.1)))

private theorem mapped_query_support {ι κ S B : Type} {spec : OracleSpec ι} {lower : OracleSpec κ}
    (impl : QueryImpl spec (StateT S (OracleComp lower))) (query : spec.Domain)
    (f : spec.Range query → B) (before : S) (result : B × S)
    (reached : result ∈ support ((simulateQ impl
      (f <$> (OracleComp.lift (spec.query query) : OracleComp spec _))).run before)) :
    ∃ inner ∈ support ((impl query).run before), result = (f inner.1, inner.2) := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at reached
  obtain ⟨inner, called, same⟩ := reached
  exact ⟨inner, called, same.symm⟩

private theorem beacon_decap_selected {n : Nat} {mlSource : RegistrationNativeMldsa.Source}
    {ι KemSK P : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ciphertext : Array U8 1088#usize) (word : RegistrationNativeSecretWord.Word)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (result : core.option.Option RegistrationNativeSecretWord.Word ×
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (reached : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
        setup selected pairs publicKey challenge exposed owner oneTime (.decapsulate (.Some ciphertext), word)).run before))
    (atom : result.1 = .Some .atom) : owner.kemHandle = selected := by
  change result ∈ support ((simulateQ
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
      setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle)
      (.decapsulate (.Some ciphertext), word))).run
      {before with world := {before.world with requests := before.world.requests ++ RegistrationWorldAgreement.recorded _}}) at reached
  obtain ⟨inner, called, same⟩ := mapped_query_support
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon
      (n := n) (P := P) (mlSource := mlSource) setup selected pairs publicKey challenge exposed owner oneTime)
    (.inl (.inr (.inl (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext)))))
    RegistrationAgreementRoot.nativeOption _ result reached
  cases same
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at called
  have actual := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support _ inner called
  rw [support_map] at actual
  obtain ⟨provider, supported, rfl⟩ := actual
  change RegistrationAgreementRoot.nativeOption provider.1 = .Some .atom at atom
  have atomValue : provider.1 = some RegistrationNativeSecretWord.Word.atom := by
    cases returned : provider.1 with
    | none => simp only [returned, RegistrationAgreementRoot.nativeOption, reduceCtorEq] at atom
    | some next =>
      simp only [returned, RegistrationAgreementRoot.nativeOption] at atom
      have equal : next = RegistrationNativeSecretWord.Word.atom := by injection atom
      simp only [equal]
  have exactReply : (some RegistrationNativeSecretWord.Word.atom, provider.2) ∈ support
      ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext))))).run before.provider) := by
    exact (Prod.ext atomValue rfl : provider = (some RegistrationNativeSecretWord.Word.atom, provider.2)) ▸ supported
  exact (RegistrationNativeSecretWordKemEarlyAtom.decapsulate setup.baseImpl setup.kem selected pairs publicKey challenge
    (PqxdhPhase2InputBytes.ciphertext ciphertext) owner.kemHandle before.provider provider.2 exactReply).1


/-- Every actual completed Beacon atom reference originates at the selected private KEM handle, without an arrival-order or phase premise. -/
theorem beacon_driver_selected {n : Nat} {mlSource : RegistrationNativeMldsa.Source}
    {ι KemSK P : Type} {base : OracleSpec ι}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
            setup selected pairs publicKey challenge exposed owner oneTime)))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before))
    (final : RegistrationNativeSecretWord.Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (completed : result.1 = .ok (.completed final (.beacon ready)))
    (atom : ready.reference.word = .atom) : owner.kemHandle = selected := by
  have decap : ∀ word current actual, actual ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
            (n := n) (P := P) setup selected pairs publicKey challenge exposed owner oneTime))
        (.inr (.decapsulate (.Some authenticated.packet.public.kem_cipher_text), word))).run current) →
      ∀ next, actual.1 = .Some next → next = RegistrationNativeSecretWord.Word.atom → owner.kemHandle = selected := by
    intro word current actual called next same isAtom
    subst next
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at called
    obtain ⟨middle, supported, rfl⟩ := called
    exact beacon_decap_selected setup selected pairs publicKey challenge exposed owner oneTime
      authenticated.packet.public.kem_cipher_text word _ middle supported same
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_drive_good
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
          setup selected pairs publicKey challenge exposed owner oneTime)))
    (fun word => word = .atom → owner.kemHandle = selected) authenticated decap before result reached final ready completed atom


section DriverOrigin
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State remember)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private def ReadyGood (Good : Word → State n mlSource KemSK P → Prop) (before : State n mlSource KemSK P) :
    RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome → Prop
  | .ok (.completed _ (.server ready)) => Good ready.reference.word before
  | .ok (.completed _ (.beacon ready)) => Good ready.reference.word before
  | _ => True

private theorem driver_ready_good
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (Inv : State n mlSource KemSK P → Prop) (Good : Word → State n mlSource KemSK P → Prop)
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OldStep other Inv Good)
    (stable : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.GoodStable Good) :
    ∀ (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : State n mlSource KemSK P),
      Inv before → Good frame.word before → ∀ result ∈ support
        ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac other)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before),
        ReadyGood Good result.2 result.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro frame before _ _ result reached
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at reached
    subst reached
    trivial
  | succ fuel ih =>
    intro frame before invariant good result reached
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
        simulateQ_map, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler, StateT.run_map,
        support_map] at reached
      obtain ⟨middle, supported, same⟩ := reached
      obtain ⟨actual, called, rfl⟩ := supported
      subst same
      rcases RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_receive_shape
        source hmac _ before actual called with refused | ⟨output, received⟩
      · subst refused
        cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
            Bool.false_eq_true, ite_false, candidate, ReadyGood]
      · subst received
        have kept := stable word before
          (remember (RegistrationNativePlatformPublicAdapterArchivalRootReference.key
            (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
              RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) word) output before)
          (fun flipped => flipped) good
        cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;>
          simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
            ite_true, candidate, ReadyGood, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.key_word] using kept
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.old_lift_simulate] at reached
      obtain ⟨⟨reply, middle⟩, called, rest⟩ := reached
      obtain ⟨_, _, _, preserved, words⟩ := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_step
        other Inv Good hold stable _ before invariant good _ called
      cases reply with
      | ok next => exact ih next middle preserved (words next rfl) result rest
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        trivial
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        trivial


private theorem server_entry_post
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : State n mlSource KemSK P)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × State n mlSource KemSK P)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    result.2.front = before.front ∧ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono before result.2 ∧
      ReadyGood (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip before) result.2 result.1 := by
  cases began : agreement.begin_server_agreement control status authenticated with
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, began] at reached
    have initialGood : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip before
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before := by
      intro impossible
      cases impossible
    have driven := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_drive
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono before)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip before)
      source hmac (hold before) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomFlip_stable before)
      (fun _ _ _ mono flipped => mono flipped)
      9 ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl before) initialGood result reached
    exact ⟨driven.1, driven.2.1, driver_ready_good source hmac _
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono before)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip before)
      (hold before) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomFlip_stable before)
      9 ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl before) initialGood result reached⟩
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, began,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact ⟨rfl, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl before, trivial⟩
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, began,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact ⟨rfl, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl before, trivial⟩



/-- Actual Accept stores either keep the session list or append their exact completed token. An appended atom requires the provider transition from unset to set. -/
def AtomStorePost (before after : State n mlSource KemSK P) : Prop :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono before after ∧
    (after.front.sessions = before.front.sessions ∨
      ∃ ready, after.front.sessions = before.front.sessions ++ [some ready] ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip before ready.reference.word after)

section Store
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
local notation "H" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
  source hmac old crypto verify reserveRegistration

private theorem retain_client_atom_store
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : State n mlSource KemSK P) (result : RustM (Option Nat) × State n mlSource KemSK P)
    (reached : result ∈ support ((simulateQ H
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before)) :
    AtomStorePost before result.2 := by
  classical
  rw [← QueryImpl.simulateQ_compose] at reached
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at reached
  obtain ⟨⟨outcome, middle⟩, driven, rest⟩ := reached
  rw [← QueryImpl.simulateQ_compose] at driven
  have lifted : (H ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift) ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old) := by
    funext query
    rcases query with query | query
    all_goals simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query]
    all_goals rfl
  rw [lifted] at driven
  obtain ⟨front, mono, good⟩ := server_entry_post source hmac old hold control status authenticated before
    (outcome, middle) driven
  have settled : ∀ value, ∀ after ∈ support
      ((simulateQ (H ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
        (pure value : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec (RustM (Option Nat)))).run middle),
      AtomStorePost before after.2 := by
    intro value after supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    exact ⟨mono, Or.inl (congrArg (fun state => state.sessions) front)⟩
  cases outcome with
  | ok outcome =>
    cases outcome with
    | native frame =>
      exact settled _ result (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
    | completed word completion =>
      cases completion with
      | rejected reason =>
        exact settled _ result (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
      | beacon ready =>
        exact settled _ result (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at rest
        have retained := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support _ result rest
        obtain ⟨_, _, provider, kept, appended⟩ := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_sessions
          ready middle result retained
        refine ⟨?_, ?_⟩
        · intro flipped
          have set := mono flipped
          unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Flipped at set ⊢
          rw [provider]
          exact set
        · by_cases returned : ∃ handle, result.1 = .ok (some handle)
          · obtain ⟨handle, returned⟩ := returned
            refine Or.inr ⟨ready, ?_, ?_⟩
            · exact (appended handle returned).2.trans
                (congrArg (fun state => state.sessions ++ [some ready]) front)
            · intro atom
              obtain ⟨unset, set⟩ := good atom
              refine ⟨unset, ?_⟩
              unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Flipped at set ⊢
              rw [provider]
              exact set
          · exact Or.inl ((kept (fun handle same => returned ⟨handle, same⟩)).trans
              (congrArg (fun state => state.sessions) front))
  | fail error =>
    exact settled _ result (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
  | div =>
    exact settled _ result (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)


private theorem atom_store_calm (before middle after : State n mlSource KemSK P)
    (calm : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Calm before middle)
    (post : AtomStorePost middle after) : AtomStorePost before after := by
  rcases calm with ⟨front, _, provider⟩
  refine ⟨?_, ?_⟩
  · intro flipped
    apply post.1
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Flipped at flipped ⊢
    rw [provider]
    exact flipped
  · rcases post.2 with same | ⟨ready, appended, good⟩
    · exact Or.inl (same.trans (congrArg (fun state => state.sessions) front))
    · refine Or.inr ⟨ready, appended.trans (congrArg (fun state => state.sessions ++ [some ready]) front), ?_⟩
      intro atom
      obtain ⟨unset, set⟩ := good atom
      exact ⟨(congrArg Prod.snd provider).symm.trans unset, set⟩

private theorem pure_atom_store {A : Type} (value : A) (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((simulateQ H
      (pure value : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)).run before),
      AtomStorePost before result.2 := by
  intro result reached
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at reached
  subst reached
  exact ⟨RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl before, Or.inl rfl⟩

private theorem boundary_atom_store {A : Type}
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)
    (before : State n mlSource KemSK P)
    (rest : ∀ reply middle, ∀ result ∈ support ((simulateQ H (next reply)).run middle), AtomStorePost middle result.2) :
    ∀ result ∈ support ((simulateQ H
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary request >>= next)).run before),
      AtomStorePost before result.2 := by
  intro result reached
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at reached
  obtain ⟨⟨reply, middle⟩, called, continued⟩ := reached
  exact atom_store_calm before middle result.2
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_side_calm
      crypto verify reserveRegistration request before _ called) (rest reply middle result continued)

private theorem begin_atom_store
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (authenticated : registration.AuthenticatedInit) (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((simulateQ H
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before),
      AtomStorePost before result.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  refine boundary_atom_store source hmac old crypto verify reserveRegistration _ _ before ?_
  intro view middle
  split
  · exact pure_atom_store source hmac old crypto verify reserveRegistration _ middle
  · exact retain_client_atom_store source hmac old crypto verify reserveRegistration hold _ _ _ middle

private theorem authenticated_atom_store
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (authenticated : registration.AuthenticatedInit) (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((simulateQ H
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before),
      AtomStorePost before result.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  refine boundary_atom_store source hmac old crypto verify reserveRegistration _ _ before ?_
  intro view middle
  split
  · exact pure_atom_store source hmac old crypto verify reserveRegistration _ middle
  · refine boundary_atom_store source hmac old crypto verify reserveRegistration _ _ middle ?_
    intro admitted after
    split
    · exact begin_atom_store source hmac old crypto verify reserveRegistration hold authenticated after
    · exact pure_atom_store source hmac old crypto verify reserveRegistration _ after

private theorem pinned_atom_store
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((simulateQ H
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before),
      AtomStorePost before result.2 := by
  cases pin with
  | fail error => exact pure_atom_store source hmac old crypto verify reserveRegistration _ before
  | div => exact pure_atom_store source hmac old crypto verify reserveRegistration _ before
  | ok pin =>
    cases pin with
    | none => exact pure_atom_store source hmac old crypto verify reserveRegistration _ before
    | some pin =>
      refine boundary_atom_store source hmac old crypto verify reserveRegistration _ _ before ?_
      intro checked middle
      cases checked with
      | fail error => exact pure_atom_store source hmac old crypto verify reserveRegistration _ middle
      | div => exact pure_atom_store source hmac old crypto verify reserveRegistration _ middle
      | ok pair =>
        rcases pair with ⟨_, outcome⟩
        cases outcome
        case Accepted authenticated =>
          exact authenticated_atom_store source hmac old crypto verify reserveRegistration hold authenticated middle
        all_goals exact pure_atom_store source hmac old crypto verify reserveRegistration _ middle

/-- The complete original World Accept retains exact atom-token origin through all authentication, replay, reservation, failure and retention branches. The actual Server agreement supplies ServerOld internally when this local fact is instantiated. -/
theorem accept_atom_store
    (hold : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld old)
    (packet : registration.InitPacket) (before : State n mlSource KemSK P) :
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
      source hmac old crypto verify reserveRegistration packet).run before), AtomStorePost before result.2 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  refine boundary_atom_store source hmac old crypto verify reserveRegistration _ _ before ?_
  intro ticked middle
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
  refine boundary_atom_store source hmac old crypto verify reserveRegistration _ _ middle ?_
  intro pin after
  exact pinned_atom_store source hmac old crypto verify reserveRegistration hold packet pin after

end Store

end DriverOrigin

section Client
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
variable {ι KemSK P E R Error Value Out : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (identityIndex : Nat) (serverKeyId : U64)


local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private def NoRepeatTarget (target : Fin budget.accept × Fin budget.capacity) : Prop :=
  ∀ result ∈ support ((simulateQ (watchInstalls setup codecD routeD)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work
      (n := budget.cap 4 + budget.cap 5) configuration bounds first second budget previous (pure true)
        identityIndex serverKeyId target)).run (PqxdhRecordLiftWorld.initial, false)), result.2.2 = false


end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_selected

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_driver_selected includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_drive_good, BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyAtom.decapsulate]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AtomStorePost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AtomStorePost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AtomStorePost excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_atom_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_atom_store

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_atom_store includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_sessions, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_side_calm]
