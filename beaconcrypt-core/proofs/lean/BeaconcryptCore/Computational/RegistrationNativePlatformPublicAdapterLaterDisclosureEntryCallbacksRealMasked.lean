-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks
/-! Uniform-accounting masking invariant of the later-disclosure entry layer.

The World of the native Server state carries a private uniform-accounting counter that the counted sampler increments and that `RegistrationNativeKemWorldUniform.mask` resets; it is never read by any reply. `EntryCallbacks.maskEntry` applies this mask to the entry state. An entry state is called masked when `maskEntry` leaves it unchanged. The archival Codex Get leaf (`RegistrationNativeKemServerInterface.other` at `.get`) writes back the masked client, while the entry Get shadow leaves the entry state unchanged, so the exact joint relation `EntryCallbacks.Joint` survives a Get step only from masked entry states; `joint_get_masked` records this: if the Codex state with a masked client is jointly related to an entry state, that entry state is masked.

This module shows that masking is an invariant of the actual entry execution. `cold_masked` and `cold_start_masked` give it for the cold entry state of every startup client produced by the actual projection (`RegistrationNativeKemServerState.project` masks). `quiet_masked`, `family_masked` and `service_masked` show that every quiet callback, every low callback of the entry family and every template query of the entry service, under the real entry service, keeps a masked entry state masked on every supported result: coins, hashes, record sends, Beacon creation and Init bundles end with the actual uniform mask, Accept and Finish with `maskEntry`, Build with the write-back mask, and the remaining paths (public HMAC, refused parses, Get) leave the state unchanged. No premise beyond the masked prestate and the support fact is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks (Joint family service maskEntry)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native restore)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core coreQuiet maskLocal maskCore worldCore recordWorld
  recordCore coreBlock entryPut entryCore QuietQuery)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (realImpl)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- The entry mask is idempotent. -/
theorem maskEntry_idempotent (before : State n mlSource KemSK P) : maskEntry (maskEntry before) = maskEntry before := rfl

/-- The cold entry state of a masked startup client is masked. -/
theorem cold_masked (client : RegistrationNativeKemServerState.State n mlSource) (previous : P) :
    maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK)
      (RegistrationNativeKemServerState.mask client) previous) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK)
        (RegistrationNativeKemServerState.mask client) previous := rfl

/-- The cold entry state of every actual startup is masked: the startup projection masks the client. -/
theorem cold_start_masked (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) (previous : P) :
    maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK)
      (RegistrationNativeKemServerState.project initial.state) previous) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (KemSK := KemSK)
        (RegistrationNativeKemServerState.project initial.state) previous :=
  cold_masked (RegistrationNativeKemServerState.ofNative initial.state) previous

/-- If a Codex Word state whose client is masked (the poststate of the Codex Get leaf) is jointly related to an entry state, that entry state is masked: the joint relation after a Get step forces the masking invariant. -/
theorem joint_get_masked (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (codex : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK) × PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (joint : Joint source hmac entry (((RegistrationNativeKemServerState.mask codex.1.1.1, codex.1.1.2), codex.1.2), codex.2)) :
    maskEntry entry.1 = entry.1 := by
  obtain ⟨memo, history, _, restored, _, _⟩ := joint
  have client := congrArg (fun word => word.1.1.server.world) restored
  have world : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld entry.1.world = entry.1.world := by
    exact (congrArg RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld client.symm).trans client
  change { entry.1 with
    world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld entry.1.world } = entry.1
  rw [world]

private theorem worldCore_masked (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (c : Core n mlSource KemSK P) (result)
    (supported : result ∈ support ((worldCore query).run c)) : maskLocal result.2.world = result.2.world := by
  simp only [worldCore, StateT.run] at supported
  obtain ⟨reached, _, rfl⟩ := mem_support_map_peel _ _ supported
  rfl

private theorem recordWorld_masked {V : Type} (work : RegistrationNativePlatformOrdinaryWorld.M n P V) (c : Core n mlSource KemSK P)
    (result) (supported : result ∈ support ((recordWorld work).run c)) : maskLocal result.2.world = result.2.world := by
  simp only [recordWorld, StateT.run] at supported
  obtain ⟨reached, _, rfl⟩ := mem_support_map_peel _ _ supported
  rfl

private theorem coreBlock_masked {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R)
    (c : Core n mlSource KemSK P) (result) (supported : result ∈ support ((coreBlock handler work finish).run c)) :
    maskLocal result.2.world = result.2.world := by
  simp only [coreBlock, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨reached, _, rfl⟩ := supported
  rfl

section Family
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

omit primitive in
private theorem recordCore_masked (query : PqxdhRecordLiftInterface.RecordQuery) (c : Core n mlSource KemSK P) (result)
    (supported : result ∈ support ((recordCore setup wire route reserveFrame query).run c)) :
    maskLocal result.2.world = result.2.world := by
  rcases query with query | ⟨owner, plaintext | raw⟩
  · exact recordWorld_masked _ c result supported
  · simp only [recordCore, StateT.run] at supported
    split at supported
    · simp only [support_pure, Set.mem_singleton_iff] at supported
      subst supported
      rfl
    · exact recordWorld_masked _ c result supported
  · simp only [recordCore, StateT.run] at supported
    split at supported
    · simp only [support_pure, Set.mem_singleton_iff] at supported
      subst supported
      rfl
    · exact recordWorld_masked _ c result supported

omit primitive in
private theorem core_masked (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (c : Core n mlSource KemSK P) (masked : maskLocal c.world = c.world) (result)
    (supported : result ∈ support ((coreQuiet setup checks representation created selected pairs publicKey challenge wire route
      reserveFrame writer query rootFree).run c)) :
    maskLocal result.2.world = result.2.world := by
  rcases query with (coin | command) | refused
  · exact worldCore_masked (.inl coin) c result supported
  · cases command with
    | accept raw => exact False.elim rootFree
    | build session payload => exact False.elim rootFree
    | finish owner raw => exact False.elim rootFree
    | create edPin mlPin keyId =>
      simp only [coreQuiet] at supported
      split at supported
      · rw [StateT.run_map] at supported
        obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
        exact coreBlock_masked _ _ _ c reached called
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst supported
        exact masked
    | bundle owner =>
      simp only [coreQuiet] at supported
      rw [StateT.run_map] at supported
      obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
      exact coreBlock_masked _ _ _ c reached called
    | hmac key message =>
      simp only [coreQuiet, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      exact masked
    | hash bytes => exact worldCore_masked (.inr (.hash bytes)) c result supported
    | serverSend keyId plaintext =>
      exact recordCore_masked setup wire route reserveFrame
        (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId))) c result supported
    | serverRaw raw =>
      exact recordCore_masked setup wire route reserveFrame
        (.inl (.inr (TranscriptAuthParts.absSlice raw))) c result supported
    | beaconSend owner plaintext =>
      exact recordCore_masked setup wire route reserveFrame
        (.inr (owner, .inl (TranscriptAuthParts.absSlice plaintext))) c result supported
    | beaconRaw owner raw =>
      exact recordCore_masked setup wire route reserveFrame
        (.inr (owner, .inr (TranscriptAuthParts.absSlice raw))) c result supported
  · rcases refused with ⟨keyId, bytes, oversized⟩ | ⟨owner, bytes, oversized⟩
    · exact recordCore_masked setup wire route reserveFrame (.inl (.inl (bytes, keyId))) c result supported
    · exact recordCore_masked setup wire route reserveFrame (.inr (owner, .inl bytes)) c result supported

omit primitive in
/-- Every quiet callback under the real entry service keeps a masked entry state masked on every supported result. -/
theorem quiet_masked (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (masked : maskEntry before = before)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P) ×
      PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (supported : result ∈ support ((simulateQ (realImpl setup.source)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet (n := n) setup checks representation created
        selected pairs publicKey challenge wire route reserveFrame writer query rootFree).run before)).run state)) :
    maskEntry result.1.2 = result.1.2 := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_real setup checks representation created selected
    pairs publicKey challenge wire route reserveFrame writer setup.source query rootFree before state] at supported
  obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom, StateT.run] at called
  obtain ⟨inner, innerCalled, rfl⟩ := mem_support_map_peel _ _ called
  have world := core_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query
    rootFree (entryCore before) (congrArg State.world masked) inner innerCalled
  change entryPut before { inner.2 with world := maskLocal inner.2.world } = entryPut before inner.2
  rw [world]

variable (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- Every low callback of the entry family under the real entry service keeps a masked entry state masked on every supported result. -/
theorem family_masked (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (masked : maskEntry before = before)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P) ×
      PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (supported : result ∈ support ((simulateQ (realImpl setup.source)
      ((family setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
          credential view failure allocation reserveRegistration reservePeer erased helper exposed query).run before)).run state)) :
    maskEntry result.1.2 = result.1.2 := by
  rcases query with (coin | command) | refused
  · exact quiet_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
            _ (by trivial) before state masked result supported
  · cases command with
    | accept raw =>
      rcases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
        _ | packet
      · simp only [family, parsed, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        subst supported
        exact masked
      · simp only [family, parsed, StateT.run_map, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback_run,
          simulateQ_map, Functor.map_map] at supported
        obtain ⟨reached, _, rfl⟩ := mem_support_map_peel _ _ supported
        rfl
    | build session payload =>
      simp only [family, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildCallback, StateT.run_map, simulateQ_map,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real, Functor.map_map] at supported
      obtain ⟨reached, called, rfl⟩ := mem_support_map_peel _ _ supported
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal, StateT.run] at called
      obtain ⟨inner, _, rfl⟩ := mem_support_map_peel _ _ called
      rfl
    | finish owner raw =>
      simp only [family, StateT.run_map, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback_run,
        simulateQ_map, Functor.map_map] at supported
      obtain ⟨reached, _, rfl⟩ := mem_support_map_peel _ _ supported
      rfl
    | _ => exact quiet_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame
              writer _ (by trivial) before state masked result supported
  · cases refused <;> exact quiet_masked setup checks representation created selected pairs publicKey challenge wire route
            reserveFrame writer _ (by trivial) before state masked result supported

/-- Every template query of the entry service under the real entry service keeps a masked entry state masked on every supported result; Get changes nothing. -/
theorem service_masked (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (masked : maskEntry before = before)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Range query ×
      State n mlSource KemSK P) × PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (supported : result ∈ support ((simulateQ (realImpl setup.source)
      ((service setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
          credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run before)).run state)) :
    maskEntry result.1.2 = result.1.2 := by
  rcases query with ⟨ordinal, query⟩ | (get | postQuery)
  · exact family_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper _ query before state masked result supported
  · change result ∈ support ((simulateQ (realImpl setup.source)
      (pure (native RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots before, before) :
        OracleComp RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec _)).run state) at supported
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact masked
  · rcases postQuery with coin | (⟨key, message⟩ | bytes)
    · exact quiet_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame
              writer (.inl (.inl coin)) trivial before state masked result supported
    · exact quiet_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame
              writer (.inl (.inr (.hmac key message))) trivial before state masked result supported
    · exact quiet_masked setup checks representation created selected pairs publicKey challenge wire route reserveFrame
              writer (.inl (.inr (.hash bytes))) trivial before state masked result supported

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.maskEntry_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.maskEntry_idempotent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.cold_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.cold_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.cold_start_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.cold_start_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.joint_get_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.joint_get_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.quiet_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.quiet_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.family_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.family_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.service_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealMasked.service_masked
