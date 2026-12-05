-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowEnv
/-! Per-low-query commutation of the route-A' World client: native queries that bypass the environment (coins and the public hash).

Coins, the public hash and the record sends of the World client go straight to the shared World and leave the environment archive alone, while the Codex side runs them as annotated low callbacks whose template captures the classical fields before and after. `bypass_view` is the generic step: if a bypass query changes at most the platform coordinate of the environment, agrees with the archival callback under the analysis projection, and the archival callback is input-congruent, then it agrees with the common view-level step under the views from every joint state whose current classical fields are already covered by its archive (`Covered`): the captured fields are then already disclosed, so the Codex archive discloses nothing new. For coins and the public hash the World client's query is exactly the World-external quiet callback of the same low query (`family_coin_run`, `family_hash_run`), so `LaterDisclosureWorldNeutralServer.coin_query_step` and `hash_query_step` supply the agreement (`coin_commute`, `hash_commute`). -/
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

/-- Captures that are already disclosed add nothing to a re-read disclosed archive. -/
theorem disclose_covered (archive : Archive) (start : Reveal) (first second : Archive)
    (firstCovered : disclose first ⊆ disclose archive ∪ start) (secondCovered : disclose second ⊆ disclose archive ∪ start) :
    disclose ((disclose archive ∪ start).toList ++ first ++ second) ∪ start = disclose archive ∪ start := by
  rw [disclose_reread]
  ext entry
  have inFirst : entry ∈ first → entry ∈ archive ∨ entry ∈ start := fun found => by
    simpa only [disclose, Finset.mem_union, List.mem_toFinset] using firstCovered (List.mem_toFinset.mpr found)
  have inSecond : entry ∈ second → entry ∈ archive ∨ entry ∈ start := fun found => by
    simpa only [disclose, Finset.mem_union, List.mem_toFinset] using secondCovered (List.mem_toFinset.mpr found)
  simp only [disclose, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
  tauto

/-- The captured fields of an entry state are a prefix of its current fields. -/
theorem fields_current (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (e : State n mlSource KemSK P) : disclose (fields created (native zeroRoots e)) ⊆ disclose (current created e) := by
  intro entry found
  simp only [disclose, current, List.toFinset_append, Finset.mem_union, List.mem_toFinset] at found ⊢
  exact Or.inl found

section Bypass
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

/-- A bypass query that changes at most the platform coordinate of the environment, agrees with the archival callback under the analysis projection and has an input-congruent archival callback agrees with the common view-level step under the views, from every joint state with covered current fields and the fixed construction record and startup client. -/
theorem bypass_view (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (outcome : ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (P × World n)))
    (s : JointA n mlSource KemSK P) (fixed : s.1.created = created) (started : s.1.start = start) (covered : Covered s.1)
    (commute : Prod.map id (maskJ ∘ jointA) <$>
        ((fun r => (r.1, ({ s.1 with entry := { s.1.entry with platform := r.2.1 } }, r.2.2))) <$> outcome) =
      Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks
        representation created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential
        keyView failure allocation reserveRegistration reservePeer erased helper (decide (s.1.entry.parsedAccepts = selectedAccept))
        query)).run (jointA s))
    (input : Input (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created
      selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper (decide (s.1.entry.parsedAccepts = selectedAccept)) query)) :
    Prod.map id (viewJ created start) <$>
        ((fun r => (r.1, ({ s.1 with entry := { s.1.entry with platform := r.2.1 } }, r.2.2))) <$> outcome) =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start query).run (viewJ created start s) := by
  obtain ⟨⟨entry, archive, created', start'⟩, w⟩ := s
  dsimp only at fixed started covered commute input ⊢
  subst fixed started
  rw [implLow_run]
  let post : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (State n mlSource KemSK P × EntryCache) →
      RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × View n mlSource KemSK P := fun r =>
    (r.1, (r.2, disclose ((disclose archive ∪ baseOf created' start').toList ++ fields created' (native zeroRoots entry) ++
      current created' r.2.1) ∪ baseOf created' start'))
  symm
  calc _ = post <$> (Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n)
          setup checks representation created' selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer
          credential keyView failure allocation reserveRegistration reservePeer erased helper
          (decide (entry.parsedAccepts = selectedAccept)) query)).run (maskJ (joint (entry, w)))) := by
        simp only [Functor.map_map]
        rfl
    _ = post <$> (Prod.map id (maskJ ∘ jointA) <$>
          ((fun r => (r.1, ({ entry := { entry with platform := r.2.1 }, archive := archive, created := created', start := start' },
            r.2.2))) <$> outcome)) := by
        rw [input]
        exact congrArg (fun distribution => post <$> distribution) commute.symm
    _ = _ := by
        simp only [Functor.map_map]
        congr 1
        funext r
        show (r.1, (maskJ (joint ({ entry with platform := r.2.1 }, r.2.2)), disclose ((disclose archive ∪ baseOf created' start').toList ++
            fields created' (native zeroRoots entry) ++ current created' entry) ∪ baseOf created' start')) =
          (r.1, (maskJ (joint ({ entry with platform := r.2.1 }, r.2.2)), disclose archive ∪ baseOf created' start'))
        rw [disclose_covered archive _ _ _ ((fields_current created' entry).trans covered) covered]

omit primitive in
/-- A World-external quiet World leaf on the entry state, run against the World, is the World effect itself with the entry state untouched. -/
theorem jointRun_world (query : (EnvEffects n).Domain) (e : State n mlSource KemSK P) (w : World n) :
    (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore query))).run (e, w) =
      (fun r => (r.1, (e, r.2))) <$> (PqxdhRecordLiftWorld.effects query).run w := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
    ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut e result.2)) <$>
      (((EnvEffects n).query query : Env n _) >>= fun reply =>
        pure (reply, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore e)))).run w = _
  rw [simulateQ_map, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_pure, StateT.run_map, bind_pure_comp, Functor.map_map]
  rfl

/-- The World-external family on a low coin is the World coin, with the entry state untouched. -/
theorem family_coin_run (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (coin : unifSpec.Domain) (e : State n mlSource KemSK P) (w : World n) :
    (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation created selected
      prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper hide exposed (.inl (.inl coin)))).run (e, w) =
      (fun r => (r.1, (e, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run w :=
  jointRun_world (.inl coin) e w

/-- The World-external family on a low public hash is the World hash request, with the entry state untouched. -/
theorem family_hash_run (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (bytes : Pqxdh.Bytes) (e : State n mlSource KemSK P) (w : World n) :
    (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation created selected
      prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper hide exposed (.inl (.inr (.hash bytes))))).run (e, w) =
      (fun r => (r.1, (e, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run w :=
  jointRun_world (.inr (.hash bytes)) e w

/-- The common native step on a coin is the common low step on the low coin. -/
theorem implNative_coin (coin : unifSpec.Domain) (x : View n mlSource KemSK P) :
    (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept start (.inl coin)).run x =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start (.inl (.inl coin))).run x := by
  simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]

/-- The common native step on a public hash is the common low step on the low hash. -/
theorem implNative_hash (bytes : Pqxdh.Bytes) (x : View n mlSource KemSK P) :
    (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept start (.inr (.hash bytes))).run x =
      (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept start (.inl (.inr (.hash bytes)))).run x := by
  simp only [implNative, RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]

/-- A native coin of the World client agrees with the common native step under the views (memo section 7 `coin_commute`). -/
theorem coin_commute (coin : unifSpec.Domain) (s : JointA n mlSource KemSK P) (fixed : s.1.created = created)
    (started : s.1.start = start) (covered : Covered s.1) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inl coin)).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inl coin)).run (viewJ created start s) := by
  obtain ⟨a, w⟩ := s
  have step := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.family_step (n := n) setup checks representation created
    selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
    reserveRegistration reservePeer erased helper (decide (a.entry.parsedAccepts = selectedAccept)) (.inl (.inl coin)) id
  have commute := step.commutes (a.entry, w)
  rw [family_coin_run] at commute
  rw [jointLow_coin, implNative_coin]
  have shaped : (fun r => (r.1, (a, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run w =
      (fun r => (r.1, ({ a with entry := { a.entry with platform := r.2.1 } }, r.2.2))) <$>
        ((fun r => (r.1, (a.entry.platform, r.2))) <$> (PqxdhRecordLiftWorld.effects (n := n) (.inl coin)).run w) := by
    rw [Functor.map_map]
  rw [shaped]
  refine bypass_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared wire route reserveFrame (.inl (.inl coin)) _ (a, w) fixed started covered ?_
    step.input
  refine Eq.trans ?_ commute
  simp only [Functor.map_map]
  rfl

/-- A native public hash of the World client agrees with the common native step under the views (memo section 7 `hash_commute`). -/
theorem hash_commute (bytes : Pqxdh.Bytes) (s : JointA n mlSource KemSK P) (fixed : s.1.created = created)
    (started : s.1.start = start) (covered : Covered s.1) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame (.inr (.hash bytes))).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start (.inr (.hash bytes))).run (viewJ created start s) := by
  obtain ⟨a, w⟩ := s
  have step := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.family_step (n := n) setup checks representation created
    selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
    reserveRegistration reservePeer erased helper (decide (a.entry.parsedAccepts = selectedAccept)) (.inl (.inr (.hash bytes))) id
  have commute := step.commutes (a.entry, w)
  rw [family_hash_run] at commute
  rw [jointLow_hash, implNative_hash]
  have shaped : (fun r => (r.1, (a, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run w =
      (fun r => (r.1, ({ a with entry := { a.entry with platform := r.2.1 } }, r.2.2))) <$>
        ((fun r => (r.1, (a.entry.platform, r.2))) <$> (PqxdhRecordLiftWorld.effects (n := n) (.inr (.hash bytes))).run w) := by
    rw [Functor.map_map]
  rw [shaped]
  refine bypass_view setup checks representation created start writer credential keyView failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared wire route reserveFrame (.inl (.inr (.hash bytes))) _ (a, w) fixed started
    covered ?_ step.input
  refine Eq.trans ?_ commute
  simp only [Functor.map_map]
  rfl

end Bypass

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.disclose_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.disclose_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.fields_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.fields_current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bypass_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bypass_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointRun_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointRun_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.family_coin_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.family_coin_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.family_hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.family_hash_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implNative_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implNative_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implNative_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implNative_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coin_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coin_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.hash_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.hash_commute
