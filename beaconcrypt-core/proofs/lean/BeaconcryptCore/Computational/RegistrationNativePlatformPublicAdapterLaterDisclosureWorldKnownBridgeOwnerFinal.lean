-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeOwnerRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgePeerFinal
/-! Owner half of the trace bridge on actual runs (A-FA-17 step V3, R6 for Beacon owner handles).

* `erased_buildOf`: the first successful Build of a session in the erased (ledger) transcript is a successful native Build entry.
* `owner_half` (transcript level): a designated owner handle `.owner index ↦ (session, selected)` whose session's first parsed Accept has the selected ordinal and whose selected owner publishes the challenge key has a most recent `.owner index` install with the atom word. Route: `designate_owner` gives the owner's first successful Finish raw bytes, their response ciphertext and the link to the Build of `session`; `BuildCt` gives that the Build response carries the ciphertext of the token of the ordinal-`selectedAccept` Accept, which is `ciphertextArray challenge` (`AccGood`, keyed by `keyed_of_accepted`); `ownerBridge_find` gives the unique install; `OwnerAtom` gives the atom word.
* `ghost_owner_final`: the owner-handle case of the STEP-V2 §5 target, with the same premises and observer as `ghost_peer_final`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativeEntropyRun (Outcome)

/-- The first successful Build of a session in the erased transcript is a successful native Build entry. -/
theorem erased_buildOf (transcript : List RegistrationNativeInterface.Entry) (session : Nat)
    (response : PqxdhServerRegistrationPublication.Response)
    (found : PqxdhDeploymentTranscript.buildOf (transcript.map RegistrationNativeInterface.Entry.erase) session = some response) :
    ∃ payload, BuildEntry transcript session payload response := by
  obtain ⟨erased, mem, hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp mem
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [RegistrationNativeInterface.Entry.erase] at hit
  · cases command
    case build session' payload =>
      cases reply with
      | none => simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
      | some response' =>
        by_cases same : session' = session
        · subst same
          simp only [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand, ite_true,
            Option.some.injEq] at hit
          subst hit
          exact ⟨payload, inside⟩
        · simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand, same] at hit
    all_goals simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
  · simp [RegistrationNativeInterface.Entry.erase] at hit

variable {n : Nat}

/-- Owner atom from the owner-side clauses: the most-recent install of a designated owner handle is atom. -/
theorem owner_half (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (transcript : List RegistrationNativeInterface.Entry)
    {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type} (e : State n mlSource KemSK P) (log : Log n) (selected : Nat)
    (bridge : OwnerBridge transcript e log)
    (built : BuildCt (n := n) selectedAccept publicKey challenge crypto verify transcript)
    (atom : OwnerAtom selected challenge transcript log) (serverKid : U64) (session : Nat) (raw : Pqxdh.Bytes)
    (scanned : RegistrationNativePublicObservation.firstAccept canonWire session
      (transcript.map RegistrationNativeLedgerHiding.view) = some (selectedAccept, raw))
    (index : Nat)
    (designated : PqxdhDeploymentTranscript.designate crypto (RegistrationNativeWire.ledgerCodec canonWire) serverKid
      (transcript.map RegistrationNativeInterface.Entry.erase) (.owner index) = some (session, selected))
    (aligned : ∀ published pqKey, ((PqxdhDeploymentTranscript.bundleOf (transcript.map RegistrationNativeInterface.Entry.erase)
        selected).bind (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonWire))) = some published →
      PqxdhDeploymentTranscript.publishedPq published = some pqKey → pqKey = publicKey) :
    ∃ install, log.find? (fun install => decide (install.handle = .owner index)) = some install ∧
      install ∈ log ∧ install.key.word = .atom := by
  obtain ⟨same, -, pin, finishRaw, ciphertext, published, pqKey, -, finishFound, ctFound, bundled, publishedKey, -, linked⟩ :=
    PqxdhDeploymentTranscript.designate_owner crypto _ serverKid _ index session selected designated
  subst same
  obtain ⟨response, accepted, keys, buildFound, responseFound, -, acceptFound, verified, keysEq⟩ := linked
  obtain ⟨raw', rawFound, candidate⟩ := Option.bind_eq_some_iff.mp acceptFound
  have sameRaw : raw' = raw := by
    have payloadScan := RegistrationNativePublicObservation.first_payload canonWire session 0
      (transcript.map RegistrationNativeLedgerHiding.view)
    rw [RegistrationNativePublicObservation.acceptOf_public] at payloadScan
    unfold RegistrationNativePublicObservation.firstAccept at scanned
    rw [scanned, rawFound] at payloadScan
    simp only [Option.map_some, Option.some.injEq] at payloadScan
    exact payloadScan.symm
  subst sameRaw
  obtain ⟨acceptIndex, accepting, ordinal⟩ := first_accept_entry transcript session selectedAccept raw' scanned
  obtain ⟨payload, buildEntry⟩ := erased_buildOf transcript session response buildFound
  obtain ⟨key, tokenCt, ⟨packet, read, authenticated, auth, good⟩, carried⟩ :=
    built session payload response buildEntry acceptIndex raw' accepting
  have matching : keys.2.pqKey = publicKey := keysEq.trans (aligned published pqKey bundled publishedKey)
  have keyed := keyed_of_accepted crypto verify raw' accepted keys candidate verified publicKey matching packet authenticated read
    auth
  obtain ⟨-, tokenChallenge⟩ := good ordinal keyed
  have linkedCt : ciphertext = tokenCt := by
    unfold ResponseCt at carried
    rw [responseFound] at carried
    exact Option.some.inj carried
  obtain ⟨value, valueRead, valueCt⟩ := Option.bind_eq_some_iff.mp ctFound
  obtain ⟨finishIndex, finishEntry⟩ := erased_finish transcript _ finishRaw finishFound
  obtain ⟨install, found, member, handle, -⟩ := ownerBridge_find transcript e log bridge finishIndex _ finishRaw finishEntry
  refine ⟨install, found, member, atom install member _ handle finishIndex finishRaw finishEntry rfl value valueRead ?_⟩
  have valueEq : value.public.kem_cipher_text = ciphertext := Option.some.inj valueCt
  rw [valueEq, linkedCt, tokenChallenge]

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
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
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Owner-handle case of the STEP-V2 §5 target on actual runs (premises and observer as `ghost_peer_final`): every admitted test handle that is a Beacon owner handle has a most recent install whose Key is an atom Key received in the final entry state. -/
theorem ghost_owner_final {Reader Response : Type}
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (w₀ : World n)
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool) (winning : Bool)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished)
    (hit : RegistrationNativeLorRecordSecurity.observer setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
      budget filter guess target winning finished.2.1 = true) :
    RegistrationNativeLorCanonical.OnTests setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
      finished.2.1.2.ledger.transcript (fun handle => ∀ index, handle = .owner index →
        ∃ install, finished.2.2.2.find? (fun install => decide (install.handle = handle)) = some install ∧
          install.key.word = .atom ∧ install.key ∈ finished.2.2.1.entry.inFlight) := by
  have bare : some finished ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId target) := by
    have projected : r.1 ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl
        setup codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId target)).run' w₀) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨r, supported, rfl⟩
    rw [← reached]
    exact support_simulateQ_run'_subset _ _ _ projected
  have consistent := (ghost_build_cap configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    bounded target setup.source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
    filter guess winning finished bare hit).1
  have ledger : finished.2.1.2.ledger.transcript = finished.2.1.2.transcript.map RegistrationNativeInterface.Entry.erase :=
    consistent
  obtain ⟨session, ⟨raw, scanned⟩, -, tests⟩ := observer_tests setup.source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
    budget filter guess target winning finished.2.1 hit
  obtain ⟨initial, prepared, -, drawn, -, birth, bridge, built, atom⟩ := ghost_owner_joint configuration bounds first second
    budget previous ensureInit identityIndex serverKeyId codec route target w₀ r supported finished reached
  have anchored := ghost_work_anchored configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    bounded target (some finished) bare finished.1 finished.2.1 finished.2.2 rfl
  refine fun before entry after handle left right split query admitted => ?_
  have designated := tests before entry after handle left right split query admitted
  intro index isOwner
  subst isOwner
  rw [ledger] at designated
  obtain ⟨install, found, member, atomic⟩ := owner_half target.1.val prepared.publicKey prepared.challenge setup.source.crypto
    source.verify finished.2.1.2.transcript finished.2.2.1.entry finished.2.2.2 target.2.val bridge built atom serverKeyId
    session.val raw scanned index designated
    (birth_aligned_target budget.create target.2 prepared drawn finished.2.1.2.transcript finished.2.2.1.entry birth)
  exact ⟨install, found, atomic, (anchored install member).1⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.erased_buildOf' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.erased_buildOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_half

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_owner_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_owner_final
