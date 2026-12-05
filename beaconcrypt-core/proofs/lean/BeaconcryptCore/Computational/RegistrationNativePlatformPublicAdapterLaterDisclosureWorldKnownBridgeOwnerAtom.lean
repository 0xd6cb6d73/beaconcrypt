-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeBeaconDrive
/-! The owner atom at the decorated Finish (A-FA-17 step V3, item R5, step level).

* Finish prefix (`prepare_auth`): an `authenticated` prefix result carries the owner stored at the Finish index and an authenticated response whose packet is the supplied packet (`RegistrationResponseNormal.begin_shape`).
* Decorated Finish (`ghost_finish_atom`): `ghost_finish_owner` (WK.BridgeOwnerFront) with one more conclusion in its second case. The `ready` whose reference is logged at the ready query has the atom word whenever the stored owner's KEM handle is `selected` and the supplied response packet carries the ciphertext `ciphertextArray challenge`. Route: `prepare_auth`, then `beacon_drive_good` (WK.BridgeBeaconDrive) for the ghost Finish driver interpreter, whose decapsulations are the World Beacon agreement's (`beacon_decap_atom`).
* Lifts (`template_finish_atom`, `step_finish_atom`, `native_finish_atom`): the same through the decorated template, environment step and native query against any World, with the packet read from the raw Finish bytes on the canonical concrete wire. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativeBeaconFrontend (Owner)

/-! ## Finish prefix and decorated Finish -/

section World
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}

private theorem frontend_simulation_support {J Auxiliary Value : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary))
    (work : OracleComp oracle Value) (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (result : (Value × RegistrationNativeBeaconFrontend.State mlSource) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (called : result ∈ support (((simulateQ implementation work).run owners).run environment)) :
    result.1.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation.flattenStateT work (owners, environment)
  rw [StateT.run'_eq, simulateQ_flattenStateT_run, bind_pure_comp, support_map, support_map]
  exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ called)

/-- The Finish prefix callback: an `authenticated` result carries the owner stored at the index and an authenticated response whose packet is the supplied packet. -/
theorem prepare_auth (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (before : Tail n mlSource KemSK P) (q)
    (mem : q ∈ support ((prepareTail (P := P) setup index packet).run before))
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (result : q.1 = .authenticated owner oneTime authenticated) :
    before.beacons[index]? = some owner ∧ ∃ value, packet = some value ∧ authenticated.packet = value := by
  simp only [prepareTail, StateT.run_bind, StateT.run_get, pure_bind] at mem
  cases found : before.beacons[index]? with
  | none =>
    simp only [found, StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    cases result
  | some current =>
    simp only [found] at mem
    cases phase : current.phase
    case initSent pending oneTime' =>
      simp only [phase] at mem
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [aborted, StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        cases result
      | div =>
        simp only [aborted, StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        cases result
      | ok value =>
        simp only [aborted, activeTail, StateT.run_bind, mem_support_bind_iff] at mem
        obtain ⟨r, called, mem⟩ := mem
        obtain ⟨res, reached, replied, -⟩ := run_frontend_support none _ _ before r called
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
          RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, pure_bind] at reached
        have raw := frontend_simulation_support (RegistrationNativeBeaconFrontend.authentication setup mlSource) _ _ _ res
          reached
        have shape := RegistrationResponseNormal.begin_shape pending _ res.1.1 raw
        have finished : ∀ (reply : RustM (Option Pqxdh.Bytes)),
            q ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished <$>
              runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected current reply)
                (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet current _)).run r.2) → False := by
          intro reply mem
          rw [StateT.run_map, support_map] at mem
          obtain ⟨z, -, rfl⟩ := mem
          cases result
        have restored : ∀ (reply : RustM (Option Pqxdh.Bytes)),
            q ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished <$>
              runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index current reply)
                (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index current _)).run r.2) → False := by
          intro reply mem
          rw [StateT.run_map, support_map] at mem
          obtain ⟨z, -, rfl⟩ := mem
          cases result
        unfold choiceTail at mem
        split at mem
        · exact (finished _ mem).elim
        · exact (finished _ mem).elim
        · exact (restored _ mem).elim
        · exact (finished _ mem).elim
        · rename_i accepted chosen
          have reply : res.1.1 = .ok (.Ok accepted) := replied.symm.trans chosen
          simp only [StateT.run_pure, mem_support_pure_iff] at mem
          subst mem
          cases result
          rcases shape with rejected | ⟨supplied, accepted', supplied_eq, packet_eq, -, returned⟩
          · rw [reply] at rejected
            rcases rejected with impossible | impossible <;> cases impossible
          · rw [reply] at returned
            cases returned
            refine ⟨rfl, supplied, ?_, packet_eq⟩
            cases packet with
            | none => cases supplied_eq
            | some value => cases supplied_eq; rfl
    all_goals
      simp only [phase, StateT.run_pure, mem_support_pure_iff] at mem
      subst mem
      cases result

private theorem completion_some (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (same : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result = .ok (some ready)) :
    ∃ word, result = .ok (.completed word (.beacon ready)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion at same
  split at same
  · cases same
  · cases same
  · cases same
    exact ⟨_, rfl⟩
  · cases same

/-- `ghost_finish_owner` with the owner atom: in the second case the logged ready reference has the atom word whenever the stored owner's KEM handle is `selected` and the supplied packet carries the ciphertext `ciphertextArray challenge`. -/
theorem ghost_finish_atom (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostFinish setup.hmac (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index
      packet).run s),
      RankUp s.1.beacons y.2.1.beacons ∧
        ((y.2.2 = s.2 ∧ ∀ bytes, y.1 ≠ .ok (some bytes)) ∨
          (OwnerStarted s.1.beacons index ∧ OwnerFinal y.2.1.beacons index ∧
            ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
              y.2.2 = ⟨.owner index, ready.reference, slotOf true mid ready.reference⟩ :: s.2 ∧
              ∀ owner, s.1.beacons[index]? = some owner → owner.kemHandle = selected →
                ∀ value, packet = some value →
                  value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray challenge →
                    ready.reference.word = .atom)) := by
  intro y hy
  simp only [ghostFinish, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, simulateQ_bind,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨p, hp, hy⟩ := hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s p hp
  simp only [finishHandler, StateT.run, support_map] at hr
  obtain ⟨q, hq, rfl⟩ := hr
  obtain ⟨up₁, outcome⟩ := prepare_owner setup index packet (tail s.1) q hq
  have auth := prepare_auth setup index packet (tail s.1) q hq
  rcases q with ⟨prep, tl⟩
  rcases outcome with ⟨result, rfl, nonsome⟩ | ⟨owner, oneTime, authenticated, rfl, started, final⟩
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨up₁, .inl ⟨rfl, nonsome⟩⟩
  · obtain ⟨stored, value, supplied, packetEq⟩ := auth owner oneTime authenticated rfl
    dsimp only at hy
    rw [finish_agreement_compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client,
      simulateQ_bind, finish_driver_compose, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨m, hm, hy⟩ := hy
    have driver : m.2.1.beacons = tl.beacons ∧ m.2.2 = s.2 := by
      refine simulateQ_run_preserves_inv_of_query _
        (fun st : State n mlSource KemSK P × Log n => st.1.beacons = tl.beacons ∧ st.2 = s.2) ?_ _ _ ?_ m hm
      swap
      · exact ⟨rfl, rfl⟩
      intro query st held z hz
      obtain ⟨r, hr, rfl⟩ := tap_support _ _ st z hz
      refine ⟨?_, held.2⟩
      rw [← held.1]
      rcases query with selected' | query
      · rcases world_receive_shape setup.source setup.hmac selected' st.1 r hr with refused | ⟨output, received⟩
        · subst refused
          rfl
        · subst received
          rfl
      · change r ∈ support ((liftOld (agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime)
          query).run st.1) at hr
        simp only [liftOld, StateT.run, support_map] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        exact agreement_beacons setup selected pairs publicKey challenge exposed owner oneTime query _ q hq
    have atom : ∀ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1 =
        .ok (some ready) → owner.kemHandle = selected →
        value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray challenge → ready.reference.word = .atom := by
      intro ready same handle target
      obtain ⟨word, completed⟩ := completion_some m.1 ready same
      refine beacon_drive_good _ (fun word => word = .atom) authenticated ?_ _ m hm word ready completed
      intro word' st z hz next replied
      obtain ⟨r, hr, rfl⟩ := tap_support _ _ st z hz
      rw [packetEq, target] at hr
      change r ∈ support ((liftOld (agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime)
        (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray challenge)), word')).run st.1) at hr
      simp only [liftOld, StateT.run, support_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      exact beacon_decap_atom setup selected pairs publicKey challenge exposed owner oneTime handle word' _ q hq next replied
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query] at hy
    obtain ⟨z, hz, rfl⟩ := tap_support _ _ m.2 y hy
    simp only [finishHandler, StateT.run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨up₃, value'⟩ := post_owner _ setup wire index owner _ _ _ w hw
    have upPost : RankUp tl.beacons w.2.beacons := by
      rw [← driver.1]
      exact up₃
    have up : RankUp s.1.beacons w.2.beacons := rankUp_trans _ _ _ up₁ upPost
    by_cases complete : ∃ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1 =
        .ok (some ready)
    · obtain ⟨ready, same⟩ := complete
      refine ⟨up, .inr ⟨started, ownerFinal_up _ _ index upPost final, ready, m.2.1, ?_, ?_⟩⟩
      · change finishNote index m.2.1 (.inr (owner, oneTime, .inr
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1))) m.2.2 = _
        rw [same, ← driver.2]
        rfl
      · intro owner' stored' handle value'' supplied' target
        have sameOwner : owner' = owner := Option.some.inj (stored'.symm.trans stored)
        have sameValue : value'' = value := Option.some.inj (supplied'.symm.trans supplied)
        subst sameOwner sameValue
        exact atom ready same handle target
    · have incomplete : ∀ beacon, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1 ≠
          .ok (some beacon) := fun beacon same => complete ⟨beacon, same⟩
      refine ⟨up, .inl ⟨?_, value' incomplete⟩⟩
      change finishNote index m.2.1 (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1))) m.2.2 = s.2
      rw [finishNote_other index m.2.1 owner oneTime _ incomplete]
      exact driver.2

end World

/-! ## Template, step and native lifts -/

section Template
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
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

/-- The decorated template Finish with the owner atom (packet read on the canonical concrete wire). -/
theorem template_finish_atom (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal owner : Nat) (raw : Slice U8)
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.finish owner raw))))).run s),
      RankUp s.1.beacons y.2.1.beacons ∧
        ((y.2.2 = s.2 ∧ y.1 = none) ∨
          (OwnerStarted s.1.beacons owner ∧ OwnerFinal y.2.1.beacons owner ∧
            ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
              y.2.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: s.2 ∧
              ∀ current, s.1.beacons[owner]? = some current → current.kemHandle = selected →
                ∀ value, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
                    (TranscriptAuthParts.absSlice raw) = some value →
                  value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray challenge →
                    ready.reference.word = .atom)) := by
  intro y hy
  change y ∈ support ((RegistrationNativeRawAdapter.resultOption <$> ghostFinish setup.hmac
    (agreementBeacon setup selected pairs publicKey challenge
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, .inl (.inr (.finish owner raw))))))
    setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
    (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run s) at hy
  rw [StateT.run_map, support_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨up, outcome⟩ := ghost_finish_atom setup selected pairs publicKey challenge _ _ owner _ s z hz
  refine ⟨up, ?_⟩
  rcases outcome with ⟨log, nonsome⟩ | later
  · exact .inl ⟨log, resultOption_none z.1 nonsome⟩
  · exact .inr later

/-- A decorated environment Finish step with the owner atom (see `template_finish_atom`). -/
theorem step_finish_atom (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (owner : Nat) (raw : Pqxdh.Bytes) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared ⟨.finish owner raw, trivial⟩).run s)) :
    RankUp s.1.entry.beacons y.2.1.entry.beacons ∧
      ((y.2.2 = s.2 ∧ y.1 = none) ∨
        (OwnerStarted s.1.entry.beacons owner ∧ OwnerFinal y.2.1.entry.beacons owner ∧
          ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
            y.2.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: s.2 ∧
            ∀ current, s.1.entry.beacons[owner]? = some current → current.kemHandle = selected →
              ∀ value, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some value →
                value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray prepared.challenge →
                  ready.reference.word = .atom)) := by
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.finish owner raw)))).run s) at hy
  have annotated : ∀ (raw' : Slice U8) z, z ∈ support ((ghostAnnotated setup checks representation writer credential view
      failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.finish owner raw')))).run s) →
      RankUp s.1.entry.beacons z.2.1.entry.beacons ∧
        ((z.2.2 = s.2 ∧ z.1 = none) ∨
          (OwnerStarted s.1.entry.beacons owner ∧ OwnerFinal z.2.1.entry.beacons owner ∧
            ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
              z.2.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: s.2 ∧
              ∀ current, s.1.entry.beacons[owner]? = some current → current.kemHandle = selected →
                ∀ value, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
                    (TranscriptAuthParts.absSlice raw') = some value →
                  value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray prepared.challenge →
                    ready.reference.word = .atom)) := by
    intro raw' z hz
    obtain ⟨r, hr, reply, entry, log, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ s z hz
    obtain ⟨up, outcome⟩ := template_finish_atom setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper _ _ _ _ _ _ _ owner _ _ r hr
    rw [entry, log, reply]
    exact ⟨up, outcome⟩
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
  split at hy
  · rename_i fits
    simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
    have result := annotated _ y hy
    rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes raw fits] at result
    exact result
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨rankUp_refl _, .inl ⟨rfl, rfl⟩⟩

/-- Native-level decorated Finish query with the owner atom (any World, any reserve): `native_owner_finish` (WK.BridgeOwner) plus, in its second case, the atom word of the logged ready reference whenever the stored owner's KEM handle is `selected` and the raw Finish bytes read on the concrete wire carry the ciphertext `ciphertextArray prepared.challenge`. -/
theorem native_finish_atom {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (owner : Nat) (raw : Pqxdh.Bytes)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.finish owner raw))).run x)) :
    RankUp x.1.1.entry.beacons y.2.1.1.entry.beacons ∧
      ((y.2.1.2 = x.1.2 ∧ y.1 = none) ∨
        (OwnerStarted x.1.1.entry.beacons owner ∧ OwnerFinal y.2.1.1.entry.beacons owner ∧
          ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
            y.2.1.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: x.1.2 ∧
            ∀ current, x.1.1.entry.beacons[owner]? = some current → current.kemHandle = selected →
              ∀ value, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some value →
                value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray prepared.challenge →
                  ready.reference.word = .atom)) := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  exact step_finish_atom setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared owner raw x.1 _ (support_simulate_subset _ _ bare)

end Template

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_auth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_auth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_finish_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_finish_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_finish_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_finish_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_finish_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_finish_atom
