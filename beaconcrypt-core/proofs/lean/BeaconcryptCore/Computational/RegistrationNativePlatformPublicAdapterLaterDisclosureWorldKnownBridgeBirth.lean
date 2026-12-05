-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeBirthNative
/-! Bundle/birth clause of the Bridge on actual runs (A-FA-17 step V3, item R3).

`BirthInv pairs transcript e`: the Beacon owners of the entry state are aligned with the early KEM pool and the prepared family (`BirthAligned`), and every successful bundle entry `bundle o ↦ some bytes` of the native transcript parses on the canonical concrete wire to a packet whose attached PQ field carries the public half of the prepared pair at index `o`, whenever the prepared family has a pair there. It holds at the start (no owners, empty pool) and is kept by every native query (`birth_core`, `birth_quiet_native`, `birth_secret`).

`ghost_token_birth_bridge` runs it through `ghost_inv_started` jointly with the token invariant `TokenInv` of `WK.BridgeToken`, so both clauses hold for the same drawn KEM data. `birth_aligned_target` derives, with the selected index of the drawn KEM data (`birth_prepare_selected`), exactly the `aligned` premise of `peer_half` (WK.BridgePeerHalf) at `k = target.2` and `publicKey = prepared.publicKey`. -/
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
open RegistrationNativeBeaconFrontend (Owner)

/-! ## The invariant -/

section Inv
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- A successful bundle entry of owner `owner` with reply `bytes`. -/
def BundleEntry (transcript : List RegistrationNativeInterface.Entry) (owner : Nat) (bytes : Pqxdh.Bytes) : Prop :=
  (⟨.inl (.inr (.bundle owner)), some bytes⟩ : RegistrationNativeInterface.Entry) ∈ transcript

/-- The bundle/birth clause of the Bridge. -/
structure BirthInv (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (transcript : List RegistrationNativeInterface.Entry)
    (e : State n mlSource KemSK P) : Prop where
  aligned : BirthAligned pairs e.provider.1.keys e.beacons
  bundles : ∀ owner bytes, BundleEntry transcript owner bytes → ∀ pair, pairs[owner]? = some pair →
    ∃ packet, RegistrationNativeWire.readInit canonWire bytes = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet pair.1

theorem bundleEntry_append (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (owner : Nat) (bytes : Pqxdh.Bytes) :
    BundleEntry (transcript ++ [entry]) owner bytes ↔ BundleEntry transcript owner bytes ∨
      (⟨.inl (.inr (.bundle owner)), some bytes⟩ : RegistrationNativeInterface.Entry) = entry := by
  simp only [BundleEntry, List.mem_append, List.mem_singleton]

theorem entry_bundle_query (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.FullSpec.Range (.inl query))
    (owner : Nat) (bytes : Pqxdh.Bytes)
    (same : (⟨.inl (.inr (.bundle owner)), some bytes⟩ : RegistrationNativeInterface.Entry) = ⟨.inl query, reply⟩) :
    query = .inr (.bundle owner) := by
  cases same
  rfl

theorem birth_start (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (e : State n mlSource KemSK P)
    (owners : e.beacons = []) (keys : e.provider.1.keys = []) : BirthInv pairs [] e := by
  refine ⟨?_, fun _ _ found => by simp [BundleEntry] at found⟩
  rw [keys, owners]
  exact birth_aligned_empty pairs

/-- Appending an entry that is not a successful bundle keeps the invariant if the alignment holds afterwards. -/
theorem birth_frame (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (transcript : List RegistrationNativeInterface.Entry)
    (entry : RegistrationNativeInterface.Entry) (e e' : State n mlSource KemSK P) (held : BirthInv pairs transcript e)
    (notBundle : ∀ owner bytes, (⟨.inl (.inr (.bundle owner)), some bytes⟩ : RegistrationNativeInterface.Entry) ≠ entry)
    (aligned : BirthAligned pairs e'.provider.1.keys e'.beacons) : BirthInv pairs (transcript ++ [entry]) e' := by
  refine ⟨aligned, fun owner bytes found => ?_⟩
  rcases (bundleEntry_append transcript entry owner bytes).mp found with old | same
  · exact held.bundles owner bytes old
  · exact absurd same (notBundle owner bytes)

theorem birth_secret (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (transcript : List RegistrationNativeInterface.Entry)
    (e : State n mlSource KemSK P) (secrecy : PqxdhDeploymentInterface.Secrecy)
    (reply : RegistrationNativeInterface.FullSpec.Range (.inr secrecy)) (held : BirthInv pairs transcript e) :
    BirthInv pairs (transcript ++ [⟨.inr secrecy, reply⟩]) e :=
  birth_frame pairs transcript _ e e held (fun _ _ same => by cases same) held.aligned

end Inv

/-! ## Preservation by native queries -/

section Step
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι P KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι} {n : Nat}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- Every recorded native query of the decorated environment keeps the bundle/birth clause (any World). -/
theorem birth_core {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (e : EA n mlSource KemSK P × Log n) (w : W) (held : BirthInv prepared.pairs transcript e.1.entry) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    BirthInv prepared.pairs (transcript ++ [⟨.inl query, y.1⟩]) y.2.1.1.entry := by
  by_cases isCreate : ∃ edPin mlPin keyId, query = .inr (.create edPin mlPin keyId)
  · obtain ⟨edPin, mlPin, keyId, rfl⟩ := isCreate
    exact birth_frame _ _ _ _ _ held (fun _ _ same => by cases same)
      (birth_native_create setup checks representation reservePackets credential view failure allocation reserveRegistration
        reservePeer erased helper selectedAccept selected prepared _ world edPin mlPin keyId (e, w) y hy held.aligned)
  by_cases isBundle : ∃ owner, query = .inr (.bundle owner)
  · obtain ⟨owner, rfl⟩ := isBundle
    rcases y with ⟨reply, rest⟩
    obtain ⟨kept, published⟩ := birth_native_bundle setup checks representation reservePackets credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world owner (e, w)
      (reply, rest) hy
    refine ⟨birthKeep_aligned _ _ _ kept held.aligned, fun index bytes found pair pairAt => ?_⟩
    rcases (bundleEntry_append _ _ index bytes).mp found with old | same
    · exact held.bundles index bytes old pair pairAt
    · simp only [RegistrationNativeInterface.Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        RegistrationNativeInterface.Command.bundle.injEq] at same
      obtain ⟨rfl, replied⟩ := same
      obtain ⟨stored, packet, storedAt, decoded, key⟩ := published bytes (eq_of_heq replied).symm
      obtain ⟨pair', pairAt', same'⟩ := birth_aligned_owner _ _ _ held.aligned _ stored storedAt
        (List.getElem?_eq_some_iff.mp pairAt).1
      rw [pairAt] at pairAt'
      cases pairAt'
      exact ⟨packet, decoded, same' ▸ key⟩
  have notCreate : ∀ edPin mlPin keyId, query ≠ .inr (.create edPin mlPin keyId) :=
    fun edPin mlPin keyId same => isCreate ⟨edPin, mlPin, keyId, same⟩
  have notBundle : ∀ owner, query ≠ .inr (.bundle owner) := fun owner same => isBundle ⟨owner, same⟩
  refine birth_frame _ _ _ _ _ held (fun owner bytes same => notBundle owner (entry_bundle_query query y.1 owner bytes same)) ?_
  exact birthKeep_aligned _ _ _ (birth_native_keep setup checks representation reservePackets credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query
    notCreate notBundle (e, w) y hy) held.aligned

/-- A coin or send query of the secrecy callbacks (no transcript entry) keeps the bundle/birth clause. -/
theorem birth_quiet_native {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true)
    (transcript : List RegistrationNativeInterface.Entry) (e : EA n mlSource KemSK P × Log n) (w : W)
    (held : BirthInv prepared.pairs transcript e.1.entry) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    BirthInv prepared.pairs transcript y.2.1.1.entry := by
  have notCreate : ∀ edPin mlPin keyId, query ≠ .inr (.create edPin mlPin keyId) := by
    intro edPin mlPin keyId same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  have notBundle : ∀ owner, query ≠ .inr (.bundle owner) := by
    intro owner same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  exact ⟨birthKeep_aligned _ _ _ (birth_native_keep setup checks representation reservePackets credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query
    notCreate notBundle (e, w) y hy) held.aligned, held.bundles⟩

end Step

/-! ## The public bundle of the selected owner -/

/-- A first successful bundle of owner `k` in the erased transcript is a successful bundle entry of the native transcript. -/
theorem birth_bundleOf_entry (transcript : List RegistrationNativeInterface.Entry) (k : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf (transcript.map RegistrationNativeInterface.Entry.erase) k = some raw) :
    BundleEntry transcript k raw := by
  unfold PqxdhDeploymentTranscript.bundleOf at found
  obtain ⟨erased, member, hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨entry, entryMem, rfl⟩ := List.mem_map.mp member
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [RegistrationNativeInterface.Entry.erase] at hit
  · cases command
    case bundle owner =>
      rcases reply with _ | bytes
      · simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
      · simp only [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
        split_ifs at hit with same
        · cases hit
          subst same
          exact entryMem
    all_goals simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at hit
  · simp [RegistrationNativeInterface.Entry.erase] at hit

/-- Under the clause, the published PQ key of the first successful bundle of owner `k` is the public half of the prepared pair at `k`. -/
theorem birth_published {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (transcript : List RegistrationNativeInterface.Entry)
    (e : State n mlSource KemSK P) (held : BirthInv pairs transcript e) (k : Nat)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × KemSK) (pairAt : pairs[k]? = some pair) :
    ∀ published pqKey, ((PqxdhDeploymentTranscript.bundleOf (transcript.map RegistrationNativeInterface.Entry.erase) k).bind
        (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonWire))) = some published →
      PqxdhDeploymentTranscript.publishedPq published = some pqKey → pqKey = pair.1 := by
  intro published pqKey bundled publishedKey
  obtain ⟨raw, found, read⟩ := Option.bind_eq_some_iff.mp bundled
  obtain ⟨packet, decoded, key⟩ := held.bundles k raw (birth_bundleOf_entry transcript k raw found) pair pairAt
  rw [RegistrationNativeKemPublicTarget.candidate_read canonWire raw packet decoded, Option.some.injEq] at read
  subst read
  rw [RegistrationNativeKemPublicTarget.published_key packet pair.1 key, Option.some.injEq] at publishedKey
  exact publishedKey.symm

/-- The prepared family places the selected key at the selected index (restated from `LiveFsRootIndexServerAtom.prepare_selected`). -/
theorem birth_prepare_selected {I KemSK : Type} {base : OracleSpec I} {setup : PqxdhServerAuthExperiment.Setup base KemSK}
    (count : Nat) (selected : Fin (count + 1))
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (hprepared : prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)) :
    selected.val < prepared.pairs.length ∧ (prepared.pairs[selected.val]?).map Prod.fst = some prepared.publicKey := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare at hprepared
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hprepared
  obtain ⟨chosen, -, others, -, pair, -, rfl⟩ := hprepared
  refine ⟨by simp only [List.length_ofFn]; exact selected.isLt, ?_⟩
  simp only [List.getElem?_ofFn, selected.isLt, ↓reduceDIte, Fin.eta, Fin.insertNth_apply_same, Option.map_some]

/-- The `aligned` premise of `peer_half` at the selected owner index and the drawn public key. -/
theorem birth_aligned_target {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {I KemSK P : Type} {base : OracleSpec I}
    {setup : PqxdhServerAuthExperiment.Setup base KemSK} (count : Nat) (selected : Fin (count + 1))
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (hprepared : prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected))
    (transcript : List RegistrationNativeInterface.Entry) (e : State n mlSource KemSK P)
    (held : BirthInv prepared.pairs transcript e) :
    ∀ published pqKey, ((PqxdhDeploymentTranscript.bundleOf (transcript.map RegistrationNativeInterface.Entry.erase)
        selected.val).bind (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonWire))) =
          some published →
      PqxdhDeploymentTranscript.publishedPq published = some pqKey → pqKey = prepared.publicKey := by
  obtain ⟨-, pick⟩ := birth_prepare_selected count selected prepared hprepared
  rw [Option.map_eq_some_iff] at pick
  obtain ⟨pair, pairAt, same⟩ := pick
  intro published pqKey bundled publishedKey
  rw [birth_published prepared.pairs transcript e held selected.val pair pairAt published pqKey bundled publishedKey, same]

/-! ## Whole World runs of the decorated known client -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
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
/-- Token and bundle/birth parts of the Bridge on actual runs, for the same drawn KEM data: on every World-run outcome of the decorated known client, the final transcript, entry state and install log satisfy `TokenInv` at the target's Accept ordinal and `BirthInv` for the drawn prepared family. -/
theorem ghost_token_birth_bridge {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity) (w₀ : World n)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished) :
    ∃ (initial : RegistrationNativeExperiment.Initial n KemSK source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
      initial.state.beacons = [] ∧
      prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) ∧
      TokenInv target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify
        finished.2.1.2.transcript finished.2.2.1.entry finished.2.2.2 ∧
      BirthInv prepared.pairs finished.2.1.2.transcript finished.2.2.1.entry := by
  obtain ⟨initial, prepared, w, -, owners, drawn, token, birth⟩ := ghost_inv_started configuration bounds first second budget
    previous ensureInit identityIndex serverKeyId codec route target
    (fun _ prepared transcript e _ => TokenInv target.1.val prepared.publicKey prepared.challenge setup.source.crypto
      source.verify transcript e.1.entry e.2 ∧ BirthInv prepared.pairs transcript e.1.entry)
    (fun initial prepared w parsed owners _ => ⟨token_start target.1.val prepared.publicKey prepared.challenge
      setup.source.crypto source.verify _ parsed rfl, birth_start prepared.pairs _ owners rfl⟩)
    (fun initial prepared query transcript e w held y hy => ⟨token_core setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held.1 y hy,
      birth_core setup checks configuration.agreement.representation configuration.reservePackets initial.credential
      configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held.2 y hy⟩)
    (fun initial prepared query transcript e w quiet held y hy => ⟨token_quiet setup checks
      configuration.agreement.representation (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      initial.credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query quiet transcript e w held.1 y hy,
      birth_quiet_native setup checks configuration.agreement.representation configuration.reservePackets initial.credential
      configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query quiet transcript e w held.2 y hy⟩)
    (fun _ prepared transcript e _ secrecy reply held => ⟨token_secret target.1.val prepared.publicKey prepared.challenge
      setup.source.crypto source.verify transcript e.1.entry e.2 secrecy reply held.1,
      birth_secret prepared.pairs transcript e.1.entry secrecy reply held.2⟩)
    w₀ r supported finished reached
  exact ⟨initial, prepared, owners, drawn, token, birth⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BundleEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BundleEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundleEntry_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundleEntry_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_bundle_query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_bundle_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_quiet_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_quiet_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundleOf_entry' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundleOf_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_published' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_published

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_prepare_selected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_prepare_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_token_birth_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_token_birth_bridge
