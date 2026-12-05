-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgePeerAtom
import BeaconcryptCore.Computational.RegistrationEd25519Receipts
/-! World authentication yields the publicly verified key tuple (A-FA-17 step V3, item (p2)).

The World Init authentication leaf `WorldInterpreter.authEnv` runs the extracted controller under callbacks whose Ed25519 and ML-DSA answers are the actual verification results; only the transcript hash is an environment effect. On every reached accepting result, the three attached Ed25519 receipts hold (`world_receipts`), so the public source acceptance of the packet's raw candidate returns exactly the authenticated tuple (`authenticates_keys`). This is the bare-support counterpart of `RegistrationEd25519Receipts.accepted_source`, whose private steps are re-proved here for the World callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open BeaconcryptCore.Refinement.RegistrationAuthentication
open BeaconcryptCore.Refinement.RegistrationInbound
open BeaconcryptCore.Refinement.RegistrationAuthenticationFlow
open RegistrationAuthenticationExecutor
open RegistrationEd25519Receipts (Receipt signedBytes opened_receipt)

variable {n : Nat}

private theorem tail_bytes (identity : Array Std.U8 33#usize) (key : Array Std.U8 32#usize)
    (actual : key.val = (List.range 32).map (fun index => identity.val[index + 1]!)) :
    absBytes key = (absBytes identity).drop 1 := by
  apply List.ext_getElem
  · simp
  · intro index left right
    simp only [absBytes, actual, List.getElem_map, List.getElem_range, List.getElem_drop]
    have inside : index + 1 < identity.val.length := by
      have bound := identity.property
      simp only [List.length_drop, absBytes_length] at right
      simp only [Std.UScalar.ofNatCore_val_eq] at right bound
      omega
    simp only [getElem!_pos identity.val (index + 1) inside, Nat.add_comm 1 index]

private def KeyMetadata (packet : registration.InitPacket) : registration.InitAuthentication → Prop
  | .HashRequested before => before.fields = ownedFields packet
  | .Ed25519VerificationRequested before => before.state.fields = ownedFields packet ∧
      absBytes before.public_key = (absBytes packet.identity_key).drop 1
  | _ => True

private theorem key_step (packet : registration.InitPacket) {before after : registration.InitAuthentication}
    {event : Event} (edge : Step before event after) (prior : KeyMetadata packet before) : KeyMetadata packet after := by
  cases edge with
  | hash before reply after run =>
      cases reply with
      | none => exact (RustM.ok.inj run) ▸ True.intro
      | some digest =>
          obtain ⟨result, resumed, outcome⟩ := init_hash_resume_refines before digest
          have facts : initHashOutcome before digest after := (RustM.ok.inj (resumed.symm.trans run)) ▸ outcome
          cases after
          all_goals simp only [initHashOutcome] at facts
          case Rejected => trivial
          case Ed25519VerificationRequested next =>
            obtain ⟨_tag, fieldsSame, _pin, _digest, _stage, key⟩ := facts
            refine ⟨fieldsSame.trans prior, ?_⟩
            have exactTail := tail_bytes before.fields.identity_key next.public_key key
            simpa only [show before.fields = ownedFields packet from prior, ownedFields] using exactTail
  | ed25519 before opened after run =>
      obtain ⟨result, resumed, progress⟩ := init_ed_resume_refines before opened
      have facts : edProgress before opened after := (RustM.ok.inj (resumed.symm.trans run)) ▸ progress
      cases after
      all_goals simp only [edProgress] at facts
      case Rejected => trivial
      case Accepted => trivial
      case Ed25519VerificationRequested next =>
        obtain ⟨_bytes, _reply, _suffix, stateSame, keySame, _transition⟩ := facts
        exact ⟨by simpa only [stateSame] using prior.1, by simpa only [keySame] using prior.2⟩

private theorem world_step_receipt (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (packet : registration.InitPacket) (initial final : registration.InitAuthentication) (event : Event)
    (prior : KeyMetadata packet initial)
    (supported : .ok (some (event, final)) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks (n := n) crypto verify)
        (step initial))) :
    Step initial event final ∧ Receipt crypto packet event := by
  have native : Step initial event final := step_sound initial event final (support_simulate_subset _ _ supported)
  refine ⟨native, ?_⟩
  cases native with
  | hash => trivial
  | ed25519 pending reply final resumed =>
      cases reply with
      | none => trivial
      | some opened =>
          obtain ⟨request, requested, key, signed, _length⟩ := init_ed_request_exact pending
          obtain ⟨next, actualResume, _progress⟩ :=
            init_ed_resume_refines pending (RegistrationAuthenticationShared.verifyEd25519 crypto request)
          simp only [step, continueWith, requested, simulateQ_bind, simulateQ_spec_query,
            RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks, pure_bind, simulateQ_pure,
            actualResume, edge, mem_support_pure_iff, RustM.ok.injEq, Option.some.injEq, Prod.mk.injEq,
            Event.ed25519.injEq] at supported
          have actualReply : RegistrationAuthenticationShared.verifyEd25519 crypto request = .Some opened := by
            tauto
          have actualVerify := opened_receipt crypto request opened actualReply
          change crypto.verify ((absBytes packet.identity_key).drop 1) (signedBytes packet pending.stage) =
            some (TranscriptAuthParts.absSlice opened)
          rw [key, prior.2] at actualVerify
          have bytes : TranscriptAuthParts.absSlice request.signed = signedBytes packet pending.stage := by
            simp only [TranscriptAuthParts.absSlice, signed, edSignedBytes, signedBytes, prior.1, ownedFields, absBytes]
            cases pending.stage <;> rfl
          simpa only [bytes] using actualVerify

private theorem world_trace_receipts (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (packet : registration.InitPacket) (fuel : Nat) :
    ∀ (state : registration.InitAuthentication) (events : List Event) (final : registration.InitAuthentication),
      KeyMetadata packet state →
      .ok (events, final) ∈ support (simulateQ
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks (n := n) crypto verify)
        (execute fuel state)) →
      ∀ event ∈ events, Receipt crypto packet event := by
  induction fuel with
  | zero =>
    intro state events final _ supported event member
    simp only [execute, simulateQ_pure, mem_support_pure_iff, RustM.ok.injEq, Prod.mk.injEq] at supported
    rw [supported.1] at member
    cases member
  | succ fuel ih =>
    intro state events final prior supported event member
    simp only [execute, simulateQ_bind, mem_support_bind_iff] at supported
    obtain ⟨result, stepped, rest⟩ := supported
    cases result with
    | fail error => simp [continueWith] at rest
    | div => simp [continueWith] at rest
    | ok next =>
      cases next with
      | none =>
        simp only [continueWith, simulateQ_pure, mem_support_pure_iff, RustM.ok.injEq, Prod.mk.injEq] at rest
        rw [rest.1] at member
        cases member
      | some pair =>
        rcases pair with ⟨first, after⟩
        obtain ⟨edge, receipt⟩ := world_step_receipt crypto verify packet state after first prior stepped
        simp only [continueWith, simulateQ_bind, mem_support_bind_iff] at rest
        obtain ⟨tail, inner, finished⟩ := rest
        cases tail with
        | fail error => simp at finished
        | div => simp at finished
        | ok value =>
          simp only [simulateQ_pure, mem_support_pure_iff, RustM.ok.injEq, Prod.mk.injEq] at finished
          rw [finished.1] at member
          rcases List.mem_cons.mp member with same | later
          · rw [same]
            exact receipt
          · exact ih after value.1 value.2 (key_step packet edge prior) inner event later

private theorem parsed_head (packet : registration.InitPacket) (verified : pqxdh.VerifiedInitKex)
    (parsed : RegistrationCredentialBridge.parsedPacket packet = some (PqxdhHeadlineBridges.typedVerified verified)) :
    PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) =
      some (PqxdhHeadlineBridges.typedVerified verified).1 := by
  open PqxdhHeadlineBridges PqxdhEd25519EufCma in
    simp only [RegistrationCredentialBridge.parsedPacket, parsedBytes,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at parsed
  obtain ⟨identity, identityParsed, prekey, _pre, oneTime, _one, pq, _pq, tupleSame⟩ := parsed
  have same : identity = (PqxdhHeadlineBridges.typedVerified verified).1 := congrArg Prod.fst tupleSame
  simpa only [same] using identityParsed

private theorem parsed_identity (packet : registration.InitPacket) (verified : pqxdh.VerifiedInitKex)
    (parsed : RegistrationCredentialBridge.parsedPacket packet = some (PqxdhHeadlineBridges.typedVerified verified)) :
    (absBytes packet.identity_key).drop 1 = absBytes verified.beacon_identity_public_key := by
  have identityParsed := parsed_head packet verified parsed
  have encoded := (PqxdhEd25519EufCma.parseIdentity_eq_some_iff _ _).mp identityParsed
  rw [encoded]
  rfl

attribute [local irreducible] execute registration.begin_init_authentication

/-- A packet authenticated by the World authentication leaf has its raw candidate accepted by the public source verification with exactly the authenticated tuple. -/
theorem authenticates_keys (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit)
    (auth : Authenticates (n := n) crypto verify packet authenticated) :
    PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate packet) =
      some (PqxdhHeadlineBridges.typedVerified authenticated.registration) := by
  obtain ⟨pin, result, sampled, events, rfl⟩ := auth
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv_unfold] at sampled
  have execution := begin_sound pin packet events (.Accepted authenticated) (support_simulate_subset _ _ sampled)
  obtain ⟨digest, pq, pre, oneTime, eventList, pqSuffix, preSuffix, oneTimeSuffix⟩ :=
    accepted_requires_classical_checks pin packet events authenticated execution
  have parsed := RegistrationCredentialBridge.accepted_parsed pin packet events authenticated execution
  obtain ⟨next, started, fields, -, -⟩ := begin_init_exact pin packet
  unfold begin at sampled
  rw [started] at sampled
  have receipts := world_trace_receipts crypto verify packet 5 (.HashRequested next) events (.Accepted authenticated)
    fields sampled
  have pqReceipt := receipts (.ed25519 .PqKey (.Some pq)) (by rw [eventList]; simp)
  have preReceipt := receipts (.ed25519 .PreKey (.Some pre)) (by rw [eventList]; simp)
  have oneTimeReceipt := receipts (.ed25519 .OneTimeKey (.Some oneTime)) (by rw [eventList]; simp)
  have suffixes : crypto.verify ((absBytes packet.identity_key).drop 1) (absBytes packet.pq_key) =
        some ((absBytes packet.pq_key).drop 64) ∧
      crypto.verify ((absBytes packet.identity_key).drop 1) (absBytes packet.pre_key) =
        some ((absBytes packet.pre_key).drop 64) ∧
      crypto.verify ((absBytes packet.identity_key).drop 1) (absBytes packet.one_time_key) =
        some ((absBytes packet.one_time_key).drop 64) := by
    simpa only [Receipt, signedBytes, TranscriptAuthParts.absSlice, absBytes, pqSuffix, preSuffix,
      oneTimeSuffix, List.map_drop] using And.intro pqReceipt (And.intro preReceipt oneTimeReceipt)
  rw [parsed_identity packet authenticated.registration parsed] at suffixes
  obtain ⟨pqVerify, preVerify, oneVerify⟩ := suffixes
  have identityParsed := parsed_head packet authenticated.registration parsed
  have pqV : crypto.verify (PqxdhHeadlineBridges.typedVerified authenticated.registration).1.toList (absBytes packet.pq_key) =
      some ((absBytes packet.pq_key).drop 64) := pqVerify
  have preV : crypto.verify (PqxdhHeadlineBridges.typedVerified authenticated.registration).1.toList (absBytes packet.pre_key) =
      some ((absBytes packet.pre_key).drop 64) := preVerify
  have oneV : crypto.verify (PqxdhHeadlineBridges.typedVerified authenticated.registration).1.toList
      (absBytes packet.one_time_key) = some ((absBytes packet.one_time_key).drop 64) := oneVerify
  have same : PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate packet) =
      RegistrationCredentialBridge.parsedPacket packet := by
    simp only [PqxdhDeploymentTranscript.acceptedKeys, PqxdhJointPhase1Reports.sourceAccept, RegistrationRootInput.candidate,
      RegistrationCredentialBridge.parsedPacket, PqxdhHeadlineBridges.parsedBytes,
      identityParsed, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pqV, preV, oneV]
  exact same.trans parsed

/-- The key match of `peer_atom` from the public verification of the Accept bytes: if the raw Init's candidate on the canonical concrete ledger codec verifies to a tuple whose PQ key is `publicKey`, then every World-authenticated parse of it carries `publicKey`. -/
theorem keyed_of_accepted (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (raw : Pqxdh.Bytes)
    (accepted : PqxdhEd25519EufCma.Phase1Candidate)
    (keys : PqxdhEd25519EufCma.Ed25519PublicKey × PqxdhEd25519EufCma.Phase1KeyTuple)
    (candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonWire) raw = some accepted)
    (verified : PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys)
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (matching : keys.2.pqKey = publicKey) :
    ∀ packet authenticated, RegistrationNativeWire.readInit canonWire raw = some packet →
      Authenticates (n := n) crypto verify packet authenticated →
      RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey := by
  intro packet authenticated found auth
  rw [candidate_readback raw packet found, Option.some.injEq] at candidate
  subst candidate
  rw [authenticates_keys crypto verify packet authenticated auth, Option.some.injEq] at verified
  subst verified
  exact matching

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.authenticates_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.authenticates_keys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyed_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyed_of_accepted
