-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked
/-! Real coupling of the later-disclosure entry service with the archival Codex service: post interface, Get observation and assembly.

The first part treats the archival post interface (coins, public HMAC and public hash queried by the adaptive post continuation). `codex_service_post` unfolds one post query of the Codex indexed service to the plain Word interpreter on the actual archival post callback `ArchivalRootClient.post`, through the public Word literal compiler of `EntryCallbacksRealBuild`. `codex_post_coin`, `codex_post_hash` and `codex_post_hmac` then show, with no premise, that each Codex post query is literally the same computation as the corresponding Codex low callback at the selected Accept ordinal (whose mode is the exposed mode of the post interface): coins and hashes run the same trusted World leaf, and HMAC is the root-coin lift of the public evaluation `setup.hmac.eval`. Since the entry post interface runs the same quiet callbacks as the entry low family, `post_real` follows from the quiet coupling `EntryCallbacks.family_real_quiet`.

The second part treats the template Get. `codex_get` computes the Codex Get at the concrete Current ambient: it returns the uniform-masked client and writes that masked client back. `entry_get` computes the entry Get shadow: it returns the zero-root rendering and changes nothing. `get_view` shows that from jointly related states whose entry state is masked (its World uniform-accounting counter is already reset, `EntryCallbacks.maskEntry before = before`) the two Get replies have the same template projection (`EntryCallbacksBoundary.project_native`) and the poststates are again jointly related. The masking premise is necessary for the exact joint relation (`EntryCallbacksRealMasked.joint_get_masked`) and is an invariant of the actual execution (`EntryCallbacksRealMasked`: it holds at every actual cold start and is preserved by every callback and template query).

The third part assembles `family_real` (every low query, by the quiet, Build, Accept and Finish cases of the earlier work packages) and `all_real`. `family_real_masked`, `post_real_masked` and `get_view_masked` restate the three couplings with the masking invariant carried in the postcondition, which is the form the template-level composition consumes. No cryptographic assumption, probability bound or whole-execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhCorrelatedExpand (RootSpec rootCoins)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild (plain realizeWord kem)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

section Codex
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource)
          (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- One post query of the Codex indexed service (coin, public HMAC or public hash) is the root-coin lift of the plain Word interpreter on the actual archival post callback (`ArchivalRootClient.post`), in the exposed mode of the post interface. -/
theorem codex_service_post (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inr (.inr query))).run before =
      rootCoins ((simulateQ (plain setup ambient selected pairs publicKey challenge true ∘ₛ realizeWord)
        (RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query)).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service,
            RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed]
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_family_literal setup ambient selected pairs
    publicKey challenge true _ _ before

/-- The Codex post coin is exactly the Codex low coin callback at the selected Accept ordinal (both run the trusted World coin leaf in the exposed mode). -/
theorem codex_post_coin (selectedAccept : Nat) (coin : ℕ)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inr (.inr (.inl coin)))).run before =
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inl (selectedAccept, .inl (.inl coin)))).run before := by
  rw [codex_service_post, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_service_low]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decide_true]
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_kem setup checks ambient selected pairs
    publicKey challenge true _ (.inl coin) trivial]
  rw [show RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := mlSource) (E := E) setup (.inl coin) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks RegistrationNativeConcreteCodec.wire
                  (.inl coin)) from rfl,
    ← QueryImpl.simulateQ_compose]
  rfl

/-- The Codex post hash is exactly the Codex low hash callback at the selected Accept ordinal. -/
theorem codex_post_hash (selectedAccept : Nat) (bytes : Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inr (.inr (.inr (.hash bytes))))).run before =
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inl (selectedAccept, .inl (.inr (.hash bytes))))).run before := by
  rw [codex_service_post, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_service_low]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decide_true]
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_kem setup checks ambient selected pairs
    publicKey challenge true _ (.inr (.hash bytes)) trivial]
  rw [show RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := mlSource) (E := E) setup (.inr
            (.hash bytes)) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks RegistrationNativeConcreteCodec.wire
                  (.inr (.hash bytes))) from rfl,
    ← QueryImpl.simulateQ_compose]
  rfl

/-- The Codex post HMAC is exactly the Codex low HMAC callback at the selected Accept ordinal (both are the root-coin lift of the public HMAC evaluation). -/
theorem codex_post_hmac (selectedAccept : Nat) (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inr (.inr (.inr (.hmac key message))))).run before =
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inl (selectedAccept, .inl (.inr (.hmac key message))))).run before := by
  rw [codex_service_post, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_service_low]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, decide_true]
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_hmac]
  rfl


/-- The Codex template Get is the root-coin lift of the typed KEM interpreter on the native Get leaf. -/
theorem codex_service_get (selectedAccept : Nat)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey
              challenge selectedAccept
      (.inr (.inl ()))).run before =
      rootCoins ((kem setup ambient selected pairs publicKey challenge true (.inl (.inl .get))).run before) := by
  have realize := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_family_realize setup ambient selected
    pairs publicKey challenge true (.inl (.inl (.inl .get))) before
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service,
            RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient]
  simp only [realizeWord, simulateQ_spec_query] at realize
  rw [realize]
  simp only [kem, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, realizeWord]
end Codex

open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks (Joint FamilyReal PostReal family service maskEntry)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native restore)

section Family
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- At the concrete Current ambient the Codex template Get returns the uniform-masked client and writes it back, leaving the platform, provider and Word root history unchanged. -/
theorem codex_get (selectedAccept : Nat)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge selectedAccept
      (.inr (.inl ()))).run before =
      rootCoins (pure (RegistrationNativeKemServerState.mask before.1.1,
        ((RegistrationNativeKemServerState.mask before.1.1, before.1.2), before.2))) := by
  rw [codex_service_get, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_ambient]
  rfl

/-- The entry template Get (zero-root shadow) under the real entry service returns the zero-root rendering and changes neither the entry state nor the entry table. -/
theorem entry_get (selectedAccept : Nat) (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl setup.source)
      ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
        failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inl ()))).run before)).run state =
      pure ((native RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots before, before), state) := by
  change (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl setup.source)
    (pure (native RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots before, before))).run state = _
  rw [simulateQ_pure, StateT.run_pure]

/-- Get observation: from jointly related states whose entry state is masked, the Codex Get under the uniform-root service and the entry Get shadow under the real entry service have equal template projections of their replies and jointly related poststates. -/
theorem get_view (selectedAccept : Nat) (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (masked : maskEntry before = before)
    (joint : Joint setup.source setup.hmac (before, state) (codex, cache)) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inr (.inl ()))).run codex)).run cache)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl setup.source)
        ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
          failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inl ()))).run before)).run state)
      (fun left right => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created left.1.1 =
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created right.1.1 ∧
        Joint setup.source setup.hmac (right.1.2, right.2) (left.1.2, left.2)) := by
  obtain ⟨memo, history, prior, codexState, tabled, cached⟩ := joint
  simp only at codexState cached
  subst codexState cached
  have settled : RegistrationNativeKemServerState.mask (native memo.roots before) = native memo.roots before :=
    (rfl : RegistrationNativeKemServerState.mask (native memo.roots before) = native memo.roots (maskEntry before)).trans
      (congrArg (native memo.roots) masked)
  rw [codex_get, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_uniform_lift, entry_get, map_pure]
  apply OracleComp.ProgramLogic.Relational.relTriple_pure_pure
  refine ⟨?_, memo, history, prior, ?_, tabled, rfl⟩
  · change RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created
      (RegistrationNativeKemServerState.mask (native memo.roots before)) = _
    rw [settled]
    exact (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project_native created memo.roots before).trans
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project_native created _ before).symm
  · change ((RegistrationNativeKemServerState.mask (native memo.roots before), before.platform), (before.provider, history)) = _
    rw [settled]
    rfl

/-- The post-interface coupling target `EntryCallbacks.PostReal` holds for every post query; its only premise is the joint relation inside `PostReal`. -/
theorem post_real (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Domain) :
    PostReal (n := n) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept query := by
  intro before state codex cache joint
  rcases query with coin | (⟨key, message⟩ | bytes)
  · have coupled := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet setup checks representation
      created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept (.inl (.inl coin)) trivial selectedAccept before state codex cache joint
    rw [← codex_post_coin] at coupled
    exact coupled
  · have coupled := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet setup checks representation
      created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept (.inl (.inr (.hmac key message))) trivial selectedAccept before state codex cache joint
    rw [← codex_post_hmac] at coupled
    exact coupled
  · have coupled := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet setup checks representation
      created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept (.inl (.inr (.hash bytes))) trivial selectedAccept before state codex cache joint
    rw [← codex_post_hash] at coupled
    exact coupled

/-- The per-callback coupling target `EntryCallbacks.FamilyReal` holds for every low query; its only premise is the joint relation inside `FamilyReal`. -/
theorem family_real (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    FamilyReal (n := n) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query := by
  rcases query with (coin | command) | refused
  · exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet
      setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept _ trivial
  · cases command with
    | accept raw =>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.family_real_accept
        setup checks representation created selected pairs publicKey challenge wire route
          reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept raw
    | build session payload =>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.family_real_build
        setup checks representation created selected pairs publicKey challenge wire route
          reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept session payload
    | finish owner raw =>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.family_real_finish
        setup checks representation created selected pairs publicKey challenge wire route
          reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept owner raw
    | _ =>
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet
        setup checks representation created selected pairs publicKey challenge wire route
          reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept _ trivial
  · exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet
      setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept _ trivial

/-- All per-callback and post coupling targets hold (the planned `AllReal`). -/
theorem all_real (selectedAccept : Nat) :
    (∀ query, FamilyReal (n := n) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query) ∧
    (∀ query, PostReal (n := n) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query) :=
  ⟨family_real setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept, post_real setup
                checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential
                view failure allocation reserveRegistration reservePeer erased helper selectedAccept⟩

omit primitive in
private theorem with_support {α β : Type} (left : ProbComp α) (right : ProbComp β) (relation : α → β → Prop)
    (coupled : OracleComp.ProgramLogic.Relational.RelTriple left right relation) :
    OracleComp.ProgramLogic.Relational.RelTriple left right (fun a b => relation a b ∧ a ∈ support left ∧ b ∈ support right) := by
  rw [OracleComp.ProgramLogic.Relational.relTriple_iff_relWP, OracleComp.ProgramLogic.Relational.relWP_iff_couplingPost] at coupled ⊢
  obtain ⟨coupling, holds⟩ := coupled
  exact ⟨coupling, holds.and (OracleComp.ProgramLogic.Relational.ae_mem_support_prod coupling)⟩

/-- `family_real` with the masking invariant: from jointly related states with a masked entry state, the coupling also keeps the entry poststate masked. -/
theorem family_real_masked (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (ordinal : Nat)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (masked : maskEntry before = before)
    (joint : Joint setup.source setup.hmac (before, state) (codex, cache)) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl setup.source)
        ((family setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
            credential view failure allocation reserveRegistration reservePeer erased helper
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, query))) query).run before)).run state)
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inl (ordinal, query))).run codex)).run cache)
      (fun left right => left.1.1 = right.1.1 ∧ Joint setup.source setup.hmac (left.1.2, left.2) (right.1.2, right.2) ∧
        maskEntry left.1.2 = left.1.2) := by
  refine OracleComp.ProgramLogic.Relational.relTriple_post_mono
    (with_support _ _ _ (family_real setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query ordinal before
                  state codex cache joint)) ?_
  intro left right related
  exact ⟨related.1.1, related.1.2,
            RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.family_masked setup checks
            representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper _ query before state masked left related.2.1⟩

/-- `post_real` with the masking invariant: from jointly related states with a masked entry state, the coupling also keeps the entry poststate masked. -/
theorem post_real_masked (selectedAccept : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Domain)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (masked : maskEntry before = before)
    (joint : Joint setup.source setup.hmac (before, state) (codex, cache)) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl setup.source)
        ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
            credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inr
                      query))).run before)).run state)
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inr (.inr query))).run codex)).run cache)
      (fun left right => left.1.1 = right.1.1 ∧ Joint setup.source setup.hmac (left.1.2, left.2) (right.1.2, right.2) ∧
        maskEntry left.1.2 = left.1.2) := by
  refine OracleComp.ProgramLogic.Relational.relTriple_post_mono
    (with_support _ _ _ (post_real setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query before state
                  codex cache joint)) ?_
  intro left right related
  exact ⟨related.1.1, related.1.2,
            RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.service_masked setup checks
            representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inr query))
                before state masked left related.2.1⟩

/-- `get_view` with the masking invariant: the entry poststate of the Get shadow is again masked. -/
theorem get_view_masked (selectedAccept : Nat) (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (masked : maskEntry before = before)
    (joint : Joint setup.source setup.hmac (before, state) (codex, cache)) :
    OracleComp.ProgramLogic.Relational.RelTriple
      ((simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inr (.inl ()))).run codex)).run cache)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl setup.source)
        ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
            credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inl
                      ()))).run before)).run state)
      (fun left right => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created left.1.1 =
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created right.1.1 ∧
        Joint setup.source setup.hmac (right.1.2, right.2) (left.1.2, left.2) ∧ maskEntry right.1.2 = right.1.2) := by
  refine OracleComp.ProgramLogic.Relational.relTriple_post_mono
    (with_support _ _ _ (get_view setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept before state codex
                  cache masked joint)) ?_
  intro left right related
  exact ⟨related.1.1, related.1.2,
            RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.service_masked setup checks
            representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inr (.inl ()))
                before state masked right related.2.2⟩

end Family
#guard_full_output_values family_real includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.family_real_build,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.family_real_accept,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.family_real_finish]
#guard_full_output_values get_view includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project_native, codex_get, entry_get]
#guard_full_output_values post_real includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family_real_quiet, codex_post_coin, codex_post_hmac, codex_post_hash]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_service_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_service_post
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_post_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_post_coin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_post_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_post_hash
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_post_hmac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_post_hmac
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_service_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_service_get
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.codex_get
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.entry_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.entry_get
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.get_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.get_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.post_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.post_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.family_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.family_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.all_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.all_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.family_real_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.family_real_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.post_real_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.post_real_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.get_view_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksReal.get_view_masked
