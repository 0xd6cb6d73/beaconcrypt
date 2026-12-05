-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeAccept
/-! The Beacon root-reference driver of the decorated known client (A-FA-17 step V3, item R5, driver level).

* Generic driver fact (`beacon_drive_good`): for any interpreter of the root-reference driver, if every word returned by a decapsulation of the response ciphertext `authenticated.packet.public.kem_cipher_text` satisfies `Good`, then every completed Beacon reference of the driver run of `RootReferenceEntry.beacon authenticated` has a `Good` word. The Beacon agreement issues exactly one KEM operation, the decapsulation of the response ciphertext, and the reference word of a completed Beacon is the word returned by that decapsulation (every other step keeps the frame word). Taking `Good w := w = v` for the reply word `v` gives the equality form.
* World decapsulation (`beacon_decap_atom`): the World Beacon agreement answers a decapsulation of `ciphertextArray challenge` under an owner whose KEM handle is `selected` only with the atom word (or with `None`). The early provider routes every decapsulation to the ordinary pool in phase `some challenge`, whose selected-handle exact-ciphertext answer is the atom; a missing pool key answers `None`. No pool premise is needed.
* World driver (`beacon_drive_atom`): both together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
local notation "wordAdvance" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance
local notation "wordContinue" => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith

/-! ## Frame invariant of the Beacon driver (bare support) -/

/-- A Beacon agreement input whose response carries the KEM ciphertext `ciphertext`. -/
private def BeaconCt (ciphertext : Array Std.U8 1088#usize) : agreement.AgreementInput → Prop
  | .Beacon _ _ response _ => response.kem_cipher_text = ciphertext
  | .Server _ _ _ _ => False

/-- Phases after the KEM operation: no KEM operation is reachable from them. -/
private def PostDh : agreement.AgreementEffect → Prop
  | .Dh _ | .RootKdf _ | .Rejected _ | .ServerComplete _ | .BeaconComplete _ => True
  | _ => False

/-- Beacon driver frames: before decapsulation the input is a Beacon input with response ciphertext `ciphertext`; after it the frame word is `Good`. -/
private def BInv (Good : Word → Prop) (ciphertext : Array Std.U8 1088#usize) (frame : Frame) : Prop :=
  match frame.skeleton with
  | .ConvertPublic pending => BeaconCt ciphertext pending.state.input
  | .ConvertSecret pending => BeaconCt ciphertext pending.state.input
  | .Decapsulate pending => BeaconCt ciphertext pending.state.input
  | .Dh _ | .RootKdf _ => Good frame.word
  | .Rejected _ | .ServerComplete _ | .BeaconComplete _ => True
  | _ => False

private theorem postDh_binv (Good : Word → Prop) (ciphertext : Array Std.U8 1088#usize) (effect : agreement.AgreementEffect)
    (word : Word) (post : PostDh effect) (good : Good word) : BInv Good ciphertext ⟨effect, word⟩ := by
  cases effect <;> first | exact good | trivial

private theorem post_bind {A : Type} (work : RustM A) (next : A → RustM agreement.AgreementEffect)
    (final : agreement.AgreementEffect)
    (each : ∀ value effect, next value = .ok effect → PostDh effect)
    (finished : (work >>= next) = .ok final) : PostDh final := by
  cases work with
  | ok value => exact each value final finished
  | fail error => cases finished
  | div => cases finished

private theorem finish_post (state : agreement.AgreementState) (final : agreement.AgreementEffect)
    (finished : agreement.finish_dh state = .ok final) : PostDh final := by
  simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok] at finished
  cases input : state.input
  all_goals simp only [input, session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
    pqxdh.beacon_abort_init, bind_tc_ok] at finished
  all_goals apply post_bind _ _ final ?_ finished
  all_goals rintro (value | value) effect same <;> cases same <;> trivial

private theorem dh_post (pending : agreement.DhPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (resumed : pending.resume reply = .ok effect) : PostDh effect := by
  cases reply with
  | none =>
    simp only [agreement.DhPending.resume, KeyAgreement.rejection_refines] at resumed
    cases resumed
    trivial
  | some value =>
    cases position : pending.position
    all_goals simp only [agreement.DhPending.resume, position, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
    all_goals first
      | exact finish_post _ effect resumed
      | cases resumed; trivial

private theorem root_post (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (effect : agreement.AgreementEffect)
    (resumed : pending.resume reply = .ok effect) : PostDh effect := by
  cases reply with
  | none =>
    rw [KeyAgreement.root_failure_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed <;> trivial
  | some value =>
    rw [KeyAgreement.root_success_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed <;> trivial

/-- One query-then-resume step: the next frame keeps the word, and its phase satisfies every property of all resumptions. -/
private theorem single_post {Q : Type} (post : agreement.AgreementEffect → Prop) (request : RustM Q)
    (query : Q → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (resume : (selected : Q) → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (query selected) →
      RustM agreement.AgreementEffect)
    (word : Word) (final : Frame)
    (each : ∀ selected reply effect, resume selected reply = .ok effect → post effect)
    (supported : .ok final ∈ support (wordContinue request (fun selected => do
      let reply ← (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (query selected) :
        OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec _)
      pure (wordAdvance word (resume selected reply))))) :
    post final.skeleton ∧ final.word = word := by
  cases request with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  | ok selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, mem_support_bind_iff] at supported
    obtain ⟨reply, _queried, returned⟩ := supported
    have same := ((mem_support_pure_iff _ _).mp returned).symm
    cases result : resume selected reply with
    | ok effect =>
      rw [result] at same
      cases same
      exact ⟨each selected reply effect result, rfl⟩
    | fail error => rw [result] at same; cases same
    | div => rw [result] at same; cases same

private theorem binv_of (Good : Word → Prop) (ciphertext : Array Std.U8 1088#usize) (word : Word) (final : Frame)
    (held : BInv Good ciphertext ⟨final.skeleton, word⟩ ∧ final.word = word) : BInv Good ciphertext final := by
  rcases final with ⟨skeleton, finalWord⟩
  obtain ⟨inv, same⟩ := held
  cases same
  exact inv

/-- Every agreement step other than the decapsulation keeps the Beacon frame invariant (bare support). -/
private theorem step_binv (Good : Word → Prop) (ciphertext : Array Std.U8 1088#usize) (initial final : Frame)
    (prior : BInv Good ciphertext initial) (notDecap : ∀ pending, initial.skeleton ≠ .Decapsulate pending)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)) :
    BInv Good ciphertext final := by
  rcases initial with ⟨skeleton, word⟩
  cases skeleton with
  | Dh original =>
    let pending : agreement.DhPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, original.position⟩
    exact binv_of Good ciphertext word final (single_post (fun effect => BInv Good ciphertext ⟨effect, word⟩)
      pending.request (fun request => (.dh request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => postDh_binv Good ciphertext effect word (dh_post pending reply effect same) prior) supported)
  | RootKdf original =>
    let pending := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
    exact binv_of Good ciphertext word final (single_post (fun effect => BInv Good ciphertext ⟨effect, word⟩)
      pending.request (fun request => (.root request, word)) (fun _ => pending.resume) word final
      (fun _ reply effect same => postDh_binv Good ciphertext effect word (root_post pending reply effect same) prior) supported)
  | ConvertPublic original =>
    let pending : agreement.PublicConversionPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    refine binv_of Good ciphertext word final (single_post (fun effect => BInv Good ciphertext ⟨effect, word⟩)
      pending.public_key (fun request => (.convertPublic request, word)) (fun _ => pending.resume) word final ?_ supported)
    intro _ reply effect same
    cases reply with
    | none =>
      simp only [pending, agreement.PublicConversionPending.resume, KeyAgreement.rejection_refines] at same
      cases same
      trivial
    | some value =>
      simp only [pending, agreement.PublicConversionPending.resume] at same
      cases same
      exact prior
  | ConvertSecret original =>
    let pending : agreement.SecretConversionPending :=
      ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    refine binv_of Good ciphertext word final (single_post (fun effect => BInv Good ciphertext ⟨effect, word⟩)
      pending.secret_role (fun request => (.convertSecret request, word)) (fun _ => pending.resume) word final ?_ supported)
    intro _ reply effect same
    cases reply with
    | false =>
      simp only [pending, agreement.SecretConversionPending.resume, Bool.false_eq_true, ite_false,
        KeyAgreement.rejection_refines] at same
      cases same
      trivial
    | true =>
      simp only [BInv] at prior
      cases input : original.state.input with
      | Server control status registration binding =>
        rw [input] at prior
        exact False.elim prior
      | Beacon control binding response application =>
        simp only [pending, agreement.SecretConversionPending.resume, ite_true,
          RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input] at same
        cases same
        rw [input] at prior
        exact prior
  | Decapsulate pending => exact absurd rfl (notDecap pending)
  | GenerateEphemeral _ | Encapsulate _ => exact False.elim prior
  | Rejected _ | ServerComplete _ | BeaconComplete _ =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-! ## The driver under an arbitrary interpreter -/

section Generic
variable {S κ : Type} {spec : OracleSpec κ}
variable (impl : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (StateT S (OracleComp spec)))

private theorem old_compose {α : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old α) :
    simulateQ impl (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift work) =
      simulateQ (fun query => impl (.inr query)) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift,
    simulateQ_spec_query]

/-- The decapsulation step: a returned word satisfies `Good` whenever every decapsulation reply word of the response ciphertext does. -/
private theorem decap_binv (Good : Word → Prop) (ciphertext : Array Std.U8 1088#usize)
    (decap : ∀ word s z, z ∈ support ((impl (.inr (.decapsulate (.Some ciphertext), word))).run s) →
      ∀ next, z.1 = .Some next → Good next)
    (pending : agreement.DecapsulationPending) (word : Word) (prior : BeaconCt ciphertext pending.state.input) (s : S) :
    ∀ z ∈ support ((simulateQ (fun query => impl (.inr query))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Decapsulate pending, word⟩)).run s),
      ∀ next, z.1 = .ok next → BInv Good ciphertext next := by
  intro z hz next same
  cases input : pending.state.input with
  | Server control status registration binding =>
    rw [input] at prior
    exact False.elim prior
  | Beacon control binding response application =>
    rw [input] at prior
    simp only [BeaconCt] at prior
    subst prior
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
      agreement.DecapsulationPending.ciphertext, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem,
      input, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨reply, mid⟩, hr, hz⟩ := hz
    have replies := decap word s _ hr
    split at hz
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      simp only [agreement.DecapsulationPending.resume, KeyAgreement.rejection_refines,
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance] at same
      cases same
      trivial
    · rename_i value chosen
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      simp only [agreement.DecapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok,
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance] at same
      cases same
      exact replies value chosen

private theorem drive_binv (Good : Word → Prop) (ciphertext : Array Std.U8 1088#usize)
    (decap : ∀ word s z, z ∈ support ((impl (.inr (.decapsulate (.Some ciphertext), word))).run s) →
      ∀ next, z.1 = .Some next → Good next) :
    ∀ (fuel : Nat) (frame : Frame) (s : S), BInv Good ciphertext frame →
      ∀ y ∈ support ((simulateQ impl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run s),
        ∀ final ready, y.1 = .ok (.completed final (.beacon ready)) → Good ready.reference.word := by
  intro fuel
  induction fuel with
  | zero =>
    intro frame s _ y hy final ready same
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    cases same
  | succ fuel ih =>
    intro frame s prior y hy final ready same
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
        simulateQ_map, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift, StateT.run_map,
        support_map] at hy
      obtain ⟨middle, hmiddle, rfl⟩ := hy
      obtain ⟨actual, -, rfl⟩ := hmiddle
      simp only [RustM.ok.injEq, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed.injEq]
        at same
      obtain ⟨-, found⟩ := same
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReference.resume at found
      split at found
      · split at found
        · cases found
        · cases found
          exact prior
      · split at found <;> cases found
    case Decapsulate pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff, old_compose] at hy
      obtain ⟨⟨reply, middle⟩, called, rest⟩ := hy
      cases reply with
      | ok next =>
        exact ih next middle (decap_binv impl Good ciphertext decap pending word prior s _ called next rfl) y rest final
          ready same
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        cases same
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        cases same
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff, old_compose] at hy
      obtain ⟨⟨reply, middle⟩, called, rest⟩ := hy
      have bare := bare_of_run _ _ _ _ called
      cases reply with
      | ok next =>
        exact ih next middle (step_binv Good ciphertext _ next prior (fun _ same' => by cases same') bare) y rest final
          ready same
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        cases same
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        cases same

open PqxdhRefinement in
private theorem begin_shape (authenticated : registration.AuthenticatedResponse) :
    (∃ reason, agreement.begin_beacon_agreement authenticated = .ok (.Rejected reason)) ∨
    ∃ state : agreement.AgreementState, agreement.begin_beacon_agreement authenticated = .ok (.ConvertPublic ⟨{state with input := .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application}⟩) := by
  by_cases identifier : authenticated.control.expected_server_binding.identity_key_id = authenticated.binding.server_pin.binding.identity_key_id
  · by_cases key : absBytes authenticated.control.expected_server_binding.identity_public_key = absBytes authenticated.binding.server_pin.binding.identity_public_key
    · have coherent : authenticated.control.expected_server_binding = authenticated.binding.server_pin.binding := by
        have arrays : authenticated.control.expected_server_binding.identity_public_key = authenticated.binding.server_pin.binding.identity_public_key :=
          Subtype.ext ((absBytes_inj_iff _ _).mp key)
        cases left : authenticated.control.expected_server_binding
        cases right : authenticated.binding.server_pin.binding
        simp only [left, right] at identifier arrays ⊢
        cases arrays
        cases identifier
        rfl
      rw [KeyAgreement.beacon_entry_refines authenticated coherent]
      let initial : agreement.AgreementState :=
        { input := .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application
          remote_identity := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
          ephemeral_public_key := RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
          kem_ciphertext := Array.repeat 1088#usize 0#u8
          dh1 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          dh2 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          dh3 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          dh4 := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
          kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ }
      exact Or.inr ⟨initial, rfl⟩
    · apply Or.inl
      refine ⟨.Some ⟨authenticated.control.expected_server_binding.identity_key_id⟩, ?_⟩
      simp [agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
        pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
        session.ServerAuthenticationPin.impl.binding, core.Array.Insts.CoreCmpPartialEqArray.ne,
        array_eq_abs, pqxdh.beacon_abort_init, identifier, key]
  · have different : authenticated.control.expected_server_binding.identity_key_id.val ≠ authenticated.binding.server_pin.binding.identity_key_id.val :=
      fun same => identifier (UScalar.eq_of_val_eq same)
    apply Or.inl
    refine ⟨.Some ⟨authenticated.control.expected_server_binding.identity_key_id⟩, ?_⟩
    simp [agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
      pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
      session.ServerAuthenticationPin.impl.binding, pqxdh.beacon_abort_init, different]

/-- The Beacon root-reference driver under any interpreter: the word of every completed Beacon reference satisfies every property `Good` that all decapsulation replies of the response ciphertext satisfy. (The Beacon agreement issues one KEM operation, this decapsulation; the completed reference carries its reply word.) -/
theorem beacon_drive_good (Good : Word → Prop) (authenticated : registration.AuthenticatedResponse)
    (decap : ∀ word s z, z ∈ support ((impl (.inr (.decapsulate (.Some authenticated.packet.public.kem_cipher_text),
      word))).run s) → ∀ next, z.1 = .Some next → Good next) (s : S) :
    ∀ y ∈ support ((simulateQ impl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run s),
      ∀ final ready, y.1 = .ok (.completed final (.beacon ready)) → Good ready.reference.word := by
  intro y hy final ready same
  rcases begin_shape authenticated with ⟨reason, rejected⟩ | ⟨state, started⟩
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, rejected] at hy
    exact drive_binv impl Good authenticated.packet.public.kem_cipher_text decap 9
      ⟨.Rejected reason, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ s trivial y hy final ready same
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, started] at hy
    exact drive_binv impl Good authenticated.packet.public.kem_cipher_text decap 9
      ⟨.ConvertPublic ⟨{state with input := .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application}⟩,
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ s
      (show authenticated.packet.public.kem_cipher_text = authenticated.packet.public.kem_cipher_text from rfl) y hy final ready same

end Generic

/-! ## The World Beacon agreement -/

section World
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P ι : Type} {base : OracleSpec ι}

/-- The World Beacon decapsulation of `ciphertextArray challenge` under an owner whose KEM handle is `selected` answers only with the atom word. -/
theorem beacon_decap_atom (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (handle : owner.kemHandle = selected) (word : Word)
    (t : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (z)
    (hz : z ∈ support ((agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime
      (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray challenge)), word)).run t)) :
    ∀ next, z.1 = .Some next → next = .atom := by
  intro next same
  change z ∈ support ((simulateQ (kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle)
      (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray challenge)), word))).run
        { t with world := { t.world with requests := t.world.requests ++ RegistrationWorldAgreement.recorded _ } }) at hz
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_map,
    simulateQ_spec_query, StateT.run_map, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [kernelBeacon, liftLocal, StateT.run] at hr
  have inner := count_coins_support _ r hr
  rw [support_map] at inner
  obtain ⟨e, he, rfl⟩ := inner
  rcases ht : t.provider with ⟨pool, phase⟩
  simp only [ht] at he
  have pooled : ∃ q ∈ support ((RegistrationNativeSecretWordKemProvider.pool setup.baseImpl setup.kem selected pairs
      (some challenge) (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext
        (PqxdhAcceptedRegistration.ciphertextArray challenge)))).run pool), e.1 = q.1 := by
    cases phase <;>
      simp only [RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
        support_map] at he <;>
      obtain ⟨q, hq, rfl⟩ := he <;> exact ⟨q, hq, rfl⟩
  obtain ⟨q, hq, answer⟩ := pooled
  rw [(PqxdhPhase2InputBytes.ciphertext_roundtrip (PqxdhAcceptedRegistration.ciphertextArray challenge) challenge).2, handle] at hq
  simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run] at hq
  change RegistrationAgreementRoot.nativeOption e.1 = .Some next at same
  rw [answer] at same
  revert hq
  cases pool.keys[selected]? with
  | none =>
    intro hq
    simp only [pure_bind, mem_support_pure_iff] at hq
    subst hq
    cases same
  | some pair =>
    intro hq
    simp only [and_self, ite_true, pure_bind, mem_support_pure_iff] at hq
    subst hq
    cases same
    rfl

/-- The World Beacon driver: a completed Beacon reference whose response ciphertext is `ciphertextArray challenge`, under an owner whose KEM handle is `selected`, has the atom word. -/
theorem beacon_drive_atom (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (handle : owner.kemHandle = selected)
    (target : authenticated.packet.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray challenge)
    (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((simulateQ (handler source hmac (liftOld (agreementBeacon setup selected pairs publicKey challenge exposed
      owner oneTime))) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run s),
      ∀ final ready, y.1 = .ok (.completed final (.beacon ready)) → ready.reference.word = .atom := by
  refine beacon_drive_good _ (fun word => word = .atom) authenticated ?_ s
  intro word s' z hz next same
  rw [target] at hz
  simp only [handler, liftOld, StateT.run, support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact beacon_decap_atom setup selected pairs publicKey challenge exposed owner oneTime handle word _ r hr next same

end World

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_drive_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_drive_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_decap_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_decap_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_drive_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_drive_atom
