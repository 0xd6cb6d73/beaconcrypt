-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowSend
/-! Per-low-query commutation of the route-A' World client: the view equations of the native record commands.

Each native record command of the World client (ordinary and raw Server and Beacon traffic) is lowered by the Codex first program to one quiet low query of the archival entry family, whose root-free body is the owner lookup and the ordinary guarded World with the terminal platform gate. `record_view` turns the analysis-projected agreement of such a body with the World client, together with the body's input congruence, into the view equation of the low query; `codex_record_input` supplies the archival input congruence from that of the body. The four native record commands then agree with the common native step under the views (`serverSend_commute`, `beaconSend_commute`, `serverRaw_commute`, `beaconRaw_commute`): for Beacon traffic the owner index of the World client and the stored World owner of the archival table coincide by `OwnersAligned`, and an owner missing from the table is absent from the World as well; raw traffic needs the representability premise of the native scope (`RegistrationNativePlatformPublicAdapterLedgerScope.Allowed`), because an oversized raw byte string is refused locally by the Codex lowering. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env EnvM Placed OwnersAligned withWorld worldOf zoom)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World EntryCache maskJ maskE maskW JointA jointA
  jointRunA codexRun jointRun joint Step Input)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

section Record
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- A quiet archival callback whose root-free body is input-congruent for the analysis projection is input-congruent under the lazy entry table. -/
theorem codex_record_input (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (body : State n mlSource KemSK P → ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P))
    (hbody : ∀ e, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal setup checks representation created
      selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer query rootFree).run e = body e)
    (bodyInput : ∀ e, (fun r => (r.1, maskE r.2)) <$> body (maskE e) = (fun r => (r.1, maskE r.2)) <$> body e) :
    Input (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created selected
      prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper exposed query) := by
  intro x
  rw [codex_quiet_run (rootFree := rootFree), codex_quiet_run (rootFree := rootFree), hbody, hbody]
  calc _ = (fun r => (r.1, (r.2, x.2))) <$> ((fun r => (r.1, maskE r.2)) <$> body (maskE x.1)) := by
        simp only [Functor.map_map]
        rfl
    _ = (fun r => (r.1, (r.2, x.2))) <$> ((fun r => (r.1, maskE r.2)) <$> body x.1) := by rw [bodyInput]
    _ = _ := by
        simp only [Functor.map_map]
        rfl

/-- A record low query whose root-free archival body is input-congruent and agrees with a World-client computation that changes only the platform coordinate agrees with the common view-level step under the views, from every joint state with covered current fields and the fixed construction record and startup client. -/
theorem record_view (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (body : State n mlSource KemSK P → ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P))
    (hbody : ∀ e, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal setup checks representation created
      selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer query rootFree).run e = body e)
    (bodyInput : ∀ e, (fun r => (r.1, maskE r.2)) <$> body (maskE e) = (fun r => (r.1, maskE r.2)) <$> body e)
    (outcome : ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (P × World n)))
    (s : JointA n mlSource KemSK P) (fixed : s.1.created = created) (started : s.1.start = start) (covered : Covered s.1)
    (commute : Prod.map id (maskJ ∘ jointA) <$>
        ((fun r => (r.1, ({ s.1 with entry := { s.1.entry with platform := r.2.1 } }, r.2.2))) <$> outcome) =
      (fun r => (r.1, maskJ (r.2, OracleSpec.QueryCache.ofFn s.1.entry.entries))) <$> body (withWorld s.1.entry s.2)) :
    Prod.map id (viewJ created start) <$>
        ((fun r => (r.1, ({ s.1 with entry := { s.1.entry with platform := r.2.1 } }, r.2.2))) <$> outcome) =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start query).run (viewJ created start s) := by
  refine bypass_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared wire route reserveFrame query outcome s fixed started covered ?_
    (codex_record_input setup checks representation created writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper selected prepared wire route reserveFrame _ query rootFree body hbody bodyInput)
  rw [commute, codex_quiet_run (rootFree := rootFree), hbody, Functor.map_map]
  rfl

local notation "worldOf'" => worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route

/-- A native Server send of the World client agrees with the common native step under the views (memo section 7 `send_commute`, ordinary Server traffic). -/
theorem serverSend_commute (keyId : U64) (bytes : Pqxdh.Bytes) (s : JointA n mlSource KemSK P) (fixed : s.1.created = created)
    (started : s.1.start = start) (covered : Covered s.1) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inr (.serverSend keyId bytes))).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.serverSend keyId bytes))).run
        (viewJ created start s) := by
  obtain ⟨a, w⟩ := s
  rw [(jointLow_serverSend setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
    erased helper selectedAccept selected prepared wire route reserveFrame keyId bytes a w).trans
    (gated_shape setup wire route reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId)))))) a w)]
  have input := gated_input (mlSource := mlSource) (KemSK := KemSK) reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId))))))
    (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inl (.inl (bytes, keyId))))) w)
  have commute := gated_commute setup wire route reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId)))))) a w
  rw [gated_shape setup wire route reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId)))))) a w] at commute
  by_cases fits : bytes.length ≤ Usize.max
  · have native : (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.serverSend keyId bytes))).run
        (viewJ created start (a, w)) =
        (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept start
          (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits))))).run
          (viewJ created start (a, w)) := by
      simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
    rw [native]
    refine record_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame
      (.inl (.inr (.serverSend keyId (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits)))) trivial
      (gatedCodex reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId))))))) (fun e => ?_) input _ (a, w) fixed started covered
      commute
    show (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
        (.inl (.inl (TranscriptAuthParts.absSlice (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits),
          keyId))))).run e = _
    rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
    exact record_server_run setup wire route reserveFrame keyId bytes e
  · have native : (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.serverSend keyId bytes))).run
        (viewJ created start (a, w)) =
        (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept start (.inr (.serverSend keyId bytes fits))).run
          (viewJ created start (a, w)) := by
      simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits, simulateQ_spec_query]
    rw [native]
    exact record_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame (.inr (.serverSend keyId bytes fits)) trivial
      (gatedCodex reserveFrame (worldOf' (.inr (.inr (.inl (.inl (bytes, keyId)))))))
      (fun e => record_server_run setup wire route reserveFrame keyId bytes e) input _ (a, w) fixed started covered commute

/-- The archival root-free body of a Beacon record send: the owner lookup in the Beacon table, then the gated archival form of the World send to the stored World owner. -/
noncomputable def beaconBody (owner : Nat) (bytes : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    ProbComp (Option RawCtxSourceSend.Encrypted × State n mlSource KemSK P) :=
  match e.beacons[owner]? with
  | none => pure (none, { e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal e.world })
  | some selected => gatedCodex reserveFrame (worldOf' (.inr (.inr (.inr (selected.worldOwner, .inl bytes))))) e

omit primitive in
/-- The archival Beacon send body is input-congruent for the analysis projection. -/
theorem beaconBody_input (owner : Nat) (bytes : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    (fun r => (r.1, maskE r.2)) <$> beaconBody setup wire route reserveFrame owner bytes (maskE e) =
      (fun r => (r.1, maskE r.2)) <$> beaconBody setup wire route reserveFrame owner bytes e := by
  have same : (maskE e).beacons[owner]? = e.beacons[owner]? := rfl
  unfold beaconBody
  rw [same]
  cases e.beacons[owner]? with
  | none =>
      simp only [map_pure, maskE, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_mask,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_idem]
  | some selected =>
      exact gated_input reserveFrame _ (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
        (.inr (.inr (.inr (selected.worldOwner, .inl bytes)))) w) e

omit primitive in
/-- Under aligned owners, the World-client Beacon send agrees with the archival Beacon send body under the analysis projection; a missing owner is absent from the World. -/
theorem beacon_commute (owner : Nat) (bytes : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n)
    (aligned : OwnersAligned a.entry w) :
    Prod.map id (maskJ ∘ jointA) <$> (((worldOf' (.inr (.inr (.inr (owner, .inl bytes)))) :
        StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted)).run w) >>= fun r =>
      (fun g => (g.1.1, (g.1.2, g.2))) <$> (simulateQ worldOf' (simulateQ PqxdhRecordLiftInterface.coinLift
        ((RegistrationNativePlatformOrdinaryGate.gate (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run a))).run r.2) =
      (fun r => (r.1, maskJ (r.2, OracleSpec.QueryCache.ofFn a.entry.entries))) <$>
        beaconBody setup wire route reserveFrame owner bytes (withWorld a.entry w) := by
  have same : (withWorld a.entry w).beacons[owner]? = a.entry.beacons[owner]? := rfl
  unfold beaconBody
  rw [same]
  cases found : a.entry.beacons[owner]? with
  | none =>
      have absent : w.owners[owner]? = none := by
        rw [List.getElem?_eq_none_iff] at found ⊢
        exact aligned.1 ▸ found
      rw [world_absent_send setup route (RegistrationNativeWire.ledgerCodec wire) owner bytes w absent]
      simp only [pure_bind, RegistrationNativePlatformOrdinaryGate.gate, StateT.run_pure, simulateQ_pure, map_pure]
      show pure (none, maskJ (joint (a.entry, w))) = pure (none, maskJ ({ withWorld a.entry w with
        world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal (withWorld a.entry w).world },
        OracleSpec.QueryCache.ofFn a.entry.entries))
      rw [show maskJ (joint (a.entry, w)) = (maskE (withWorld a.entry w), OracleSpec.QueryCache.ofFn a.entry.entries) from rfl,
        show maskJ ({ withWorld a.entry w with
          world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal (withWorld a.entry w).world },
          OracleSpec.QueryCache.ofFn a.entry.entries) = (maskE { withWorld a.entry w with
          world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal (withWorld a.entry w).world },
          OracleSpec.QueryCache.ofFn a.entry.entries) from rfl,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_quiet]
  | some selected =>
      have indexed : selected.worldOwner = owner := aligned.2 owner selected found
      subst indexed
      exact gated_commute setup wire route reserveFrame (worldOf' (.inr (.inr (.inr (selected.worldOwner, .inl bytes))))) a w

/-- A native Beacon send of the World client agrees with the common native step under the views when the Beacon owner table is aligned with the World owners (memo section 7 `send_commute`, ordinary Beacon traffic). -/
theorem beaconSend_commute (owner : Nat) (bytes : Pqxdh.Bytes) (s : JointA n mlSource KemSK P) (fixed : s.1.created = created)
    (started : s.1.start = start) (covered : Covered s.1) (aligned : OwnersAligned s.1.entry s.2) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inr (.beaconSend owner bytes))).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.beaconSend owner bytes))).run
        (viewJ created start s) := by
  obtain ⟨a, w⟩ := s
  rw [(jointLow_beaconSend setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
    erased helper selectedAccept selected prepared wire route reserveFrame owner bytes a w).trans
    (gated_shape setup wire route reserveFrame (worldOf' (.inr (.inr (.inr (owner, .inl bytes))))) a w)]
  have commute := (congrArg (fun distribution => Prod.map id (maskJ ∘ jointA) <$> distribution)
    (gated_shape setup wire route reserveFrame (worldOf' (.inr (.inr (.inr (owner, .inl bytes))))) a w)).symm.trans
    (beacon_commute setup wire route reserveFrame owner bytes a w aligned)
  have input := beaconBody_input setup wire route reserveFrame (n := n) (mlSource := mlSource) (KemSK := KemSK) owner bytes
  by_cases fits : bytes.length ≤ Usize.max
  · have native : (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.beaconSend owner bytes))).run
        (viewJ created start (a, w)) =
        (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept start
          (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits))))).run
          (viewJ created start (a, w)) := by
      simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
    rw [native]
    refine record_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame
      (.inl (.inr (.beaconSend owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits)))) trivial
      (beaconBody setup wire route reserveFrame owner bytes) (fun e => ?_) input _ (a, w) fixed started covered commute
    show (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
        (.inr (owner, .inl (TranscriptAuthParts.absSlice
          (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits)))))).run e = _
    rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
    exact record_beacon_run setup wire route reserveFrame owner bytes e
  · have native : (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.beaconSend owner bytes))).run
        (viewJ created start (a, w)) =
        (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept start (.inr (.beaconSend owner bytes fits))).run
          (viewJ created start (a, w)) := by
      simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits, simulateQ_spec_query]
    rw [native]
    exact record_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame (.inr (.beaconSend owner bytes fits)) trivial
      (beaconBody setup wire route reserveFrame owner bytes)
      (fun e => record_beacon_run setup wire route reserveFrame owner bytes e) input _ (a, w) fixed started covered commute

omit primitive in
/-- A raw World-client receive changes no coordinate of the environment, in particular not its platform. -/
theorem raw_shape {R : Type} (receive : StateT (World n) ProbComp R) (a : EA n mlSource KemSK P) (w : World n) :
    (fun r => (r.1, (a, r.2))) <$> receive.run w =
      (fun r => (r.1, ({ a with entry := { a.entry with platform := r.2.1 } }, r.2.2))) <$>
        ((fun r => (r.1, (a.entry.platform, r.2))) <$> receive.run w) := by
  rw [Functor.map_map]

/-- A native raw Server receive of the World client with representable raw bytes agrees with the common native step under the views (memo section 7 `send_commute`, raw Server traffic). -/
theorem serverRaw_commute (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max) (s : JointA n mlSource KemSK P)
    (fixed : s.1.created = created) (started : s.1.start = start) (covered : Covered s.1) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inr (.serverRaw raw))).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.serverRaw raw))).run
        (viewJ created start s) := by
  obtain ⟨a, w⟩ := s
  rw [(jointLow_serverRaw setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
    erased helper selectedAccept selected prepared wire route reserveFrame raw a w).trans
    (raw_shape (worldOf' (.inr (.inr (.inl (.inr raw))))) a w)]
  have commute := (congrArg (fun distribution => Prod.map id (maskJ ∘ jointA) <$> distribution)
    (raw_shape (worldOf' (.inr (.inr (.inl (.inr raw))))) a w)).symm.trans
    (raw_commute (mlSource := mlSource) (KemSK := KemSK) (worldOf' (.inr (.inr (.inl (.inr raw))))) a w)
  have input := raw_input (mlSource := mlSource) (KemSK := KemSK) (P := P) (worldOf' (.inr (.inr (.inl (.inr raw)))))
    (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route (.inr (.inr (.inl (.inr raw)))) w)
  have native : (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
      failure allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.serverRaw raw))).run
      (viewJ created start (a, w)) =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start
        (.inl (.inr (.serverRaw (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits))))).run
        (viewJ created start (a, w)) := by
    simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
  rw [native]
  refine record_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared wire route reserveFrame
    (.inl (.inr (.serverRaw (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits)))) trivial
    (rawCodex (worldOf' (.inr (.inr (.inl (.inr raw)))))) (fun e => ?_) input _ (a, w) fixed started covered commute
  show (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
      (.inl (.inr (TranscriptAuthParts.absSlice (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits)))))).run e = _
  rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
  exact record_serverRaw_run setup wire route reserveFrame raw e

/-- The archival root-free body of a raw Beacon receive: the owner lookup in the Beacon table, then the raw archival form of the World receive at the stored World owner. -/
noncomputable def beaconRawBody (owner : Nat) (raw : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    ProbComp (core.option.Option RawCtxWholeOwner.Decrypted × State n mlSource KemSK P) :=
  match e.beacons[owner]? with
  | none => pure (.None, { e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal e.world })
  | some selected => rawCodex (worldOf' (.inr (.inr (.inr (selected.worldOwner, .inr raw))))) e

omit primitive in
/-- The archival raw Beacon body is input-congruent for the analysis projection. -/
theorem beaconRawBody_input (owner : Nat) (raw : Pqxdh.Bytes) (e : State n mlSource KemSK P) :
    (fun r => (r.1, maskE r.2)) <$> beaconRawBody setup wire route owner raw (maskE e) =
      (fun r => (r.1, maskE r.2)) <$> beaconRawBody setup wire route owner raw e := by
  have same : (maskE e).beacons[owner]? = e.beacons[owner]? := rfl
  unfold beaconRawBody
  rw [same]
  cases e.beacons[owner]? with
  | none =>
      simp only [map_pure, maskE, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_mask,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_idem]
  | some selected =>
      exact raw_input _ (fun w => worldImpl_input (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
        (.inr (.inr (.inr (selected.worldOwner, .inr raw)))) w) e

omit primitive in
/-- Under aligned owners, the World-client raw Beacon receive agrees with the archival raw Beacon body under the analysis projection; a missing owner is absent from the World. -/
theorem beaconRaw_commute' (owner : Nat) (raw : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n)
    (aligned : OwnersAligned a.entry w) :
    Prod.map id (maskJ ∘ jointA) <$> ((fun r => (r.1, (a, r.2))) <$>
      (worldOf' (.inr (.inr (.inr (owner, .inr raw)))) :
        StateT (World n) ProbComp (core.option.Option RawCtxWholeOwner.Decrypted)).run w) =
      (fun r => (r.1, maskJ (r.2, OracleSpec.QueryCache.ofFn a.entry.entries))) <$>
        beaconRawBody setup wire route owner raw (withWorld a.entry w) := by
  have same : (withWorld a.entry w).beacons[owner]? = a.entry.beacons[owner]? := rfl
  unfold beaconRawBody
  rw [same]
  cases found : a.entry.beacons[owner]? with
  | none =>
      have absent : w.owners[owner]? = none := by
        rw [List.getElem?_eq_none_iff] at found ⊢
        exact aligned.1 ▸ found
      rw [world_absent_raw setup route (RegistrationNativeWire.ledgerCodec wire) owner raw w absent]
      simp only [map_pure]
      rw [show (Prod.map id (maskJ ∘ jointA) ((.None : core.option.Option RawCtxWholeOwner.Decrypted), (a, w))) =
          ((.None : core.option.Option RawCtxWholeOwner.Decrypted), (maskE (withWorld a.entry w), OracleSpec.QueryCache.ofFn a.entry.entries)) from rfl,
        show maskJ ({ withWorld a.entry w with
          world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal (withWorld a.entry w).world },
          OracleSpec.QueryCache.ofFn a.entry.entries) = (maskE { withWorld a.entry w with
          world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal (withWorld a.entry w).world },
          OracleSpec.QueryCache.ofFn a.entry.entries) from rfl,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_quiet]
  | some selected =>
      have indexed : selected.worldOwner = owner := aligned.2 owner selected found
      subst indexed
      exact raw_commute (mlSource := mlSource) (KemSK := KemSK) (worldOf' (.inr (.inr (.inr (selected.worldOwner, .inr raw))))) a w

/-- A native raw Beacon receive of the World client with representable raw bytes agrees with the common native step under the views when the Beacon owner table is aligned with the World owners (memo section 7 `send_commute`, raw Beacon traffic). -/
theorem beaconRaw_commute (owner : Nat) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max) (s : JointA n mlSource KemSK P)
    (fixed : s.1.created = created) (started : s.1.start = start) (covered : Covered s.1) (aligned : OwnersAligned s.1.entry s.2) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inr (.beaconRaw owner raw))).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.beaconRaw owner raw))).run
        (viewJ created start s) := by
  obtain ⟨a, w⟩ := s
  rw [(jointLow_beaconRaw setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
    erased helper selectedAccept selected prepared wire route reserveFrame owner raw a w).trans
    (raw_shape (worldOf' (.inr (.inr (.inr (owner, .inr raw))))) a w)]
  have commute := (congrArg (fun distribution => Prod.map id (maskJ ∘ jointA) <$> distribution)
    (raw_shape (worldOf' (.inr (.inr (.inr (owner, .inr raw))))) a w)).symm.trans
    (beaconRaw_commute' setup wire route owner raw a w aligned)
  have input := beaconRawBody_input setup wire route (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) owner raw
  have native : (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
      failure allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.beaconRaw owner raw))).run
      (viewJ created start (a, w)) =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start
        (.inl (.inr (.beaconRaw owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits))))).run
        (viewJ created start (a, w)) := by
    simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
  rw [native]
  refine record_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared wire route reserveFrame
    (.inl (.inr (.beaconRaw owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits)))) trivial
    (beaconRawBody setup wire route owner raw) (fun e => ?_) input _ (a, w) fixed started covered commute
  show (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore setup wire route reserveFrame
      (.inr (owner, .inr (TranscriptAuthParts.absSlice (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits)))))).run e = _
  rw [RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes]
  exact record_beaconRaw_run setup wire route reserveFrame owner raw e

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_record_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codex_record_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverSend_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverSend_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconBody

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconBody_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconBody_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beacon_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beacon_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconSend_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconSend_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverRaw_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverRaw_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRawBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRawBody

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRawBody_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRawBody_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRaw_commute'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRaw_commute'

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRaw_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconRaw_commute
