-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeBirthFrame
/-! Template, step and native levels of the bundle/birth alignment (A-FA-17 step V3, item R3).

The leaf frames of `WK.BridgeBirthFrame` are lifted through the decorated template (`ghostTemplate`), the environment step (`ghostStep`) and the gated native query against any World (`nativeJoint`):
* every native query other than Create and Bundle keeps the early pool rows and the ordered owner KEM public keys (`birth_native_keep`);
* a native Create keeps the alignment of the owners with the early pool and the prepared family (`birth_native_create`);
* a native Bundle keeps the frame and, on a successful reply, the reply bytes parse on the canonical concrete wire to a packet whose attached PQ field carries the KEM public key of the owner stored at the requested index (`birth_native_bundle`).
The concrete source writer of the decorated client (`RegistrationNativePlatformConcreteSource.writer`) is used throughout. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)
open RegistrationNativeBeaconFrontend (Owner)

section Template
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
variable {E ι : Type} {base : OracleSpec ι}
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

attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

omit [AdapterSealPrimitive.Operations] in
/-- The World Accept callback with its reply projected keeps the early pool rows and the ordered owner KEM public keys. -/
theorem birth_accept_mapped (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (packet : registration.InitPacket)
    (e : State n mlSource KemSK P) :
    ∀ r ∈ support ((RegistrationNativeRawAdapter.resultOption <$> accept setup.source setup.hmac
      (agreementServer setup checks representation created.seed selected pairs publicKey challenge exposed)
      setup.source.crypto mlSource.verify reserveRegistration packet).run e), BirthKeep e r.2 := by
  intro r hr
  rw [StateT.run_map, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact birth_accept setup checks representation created.seed selected pairs publicKey challenge setup.source setup.hmac
    setup.source.crypto mlSource.verify reserveRegistration exposed packet e z hz

/-- The World Accept family callback keeps the early pool rows and the ordered owner KEM public keys. -/
theorem birth_family_accept (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (hide : State n mlSource KemSK P → Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (raw : Slice U8) (e : State n mlSource KemSK P) :
    ∀ r ∈ support ((family setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper hide exposed (.inl (.inr (.accept raw)))).run e),
      BirthKeep e r.2 := by
  simp only [family]
  split
  · intro r hr
    rw [StateT.run_pure, mem_support_pure_iff] at hr
    subst hr
    exact birthKeep_refl _
  · rename_i packet _
    exact birth_accept_mapped setup checks representation reserveRegistration created selected pairs publicKey challenge exposed
      packet e

/-- Every World family callback other than Accept, Build, Finish, Create and Bundle is a quiet callback and keeps the provider and owners. -/
theorem birth_family_quiet (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (hide : State n mlSource KemSK P → Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (notAccept : ∀ raw, query ≠ .inl (.inr (.accept raw)))
    (notBuild : ∀ session payload, query ≠ .inl (.inr (.build session payload)))
    (notFinish : ∀ owner raw, query ≠ .inl (.inr (.finish owner raw)))
    (notCreate : ∀ edPin mlPin keyId, query ≠ .inl (.inr (.create edPin mlPin keyId)))
    (notBundle : ∀ owner, query ≠ .inl (.inr (.bundle owner))) (e : State n mlSource KemSK P) :
    ∀ r ∈ support ((family setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper hide exposed query).run e), BirthKeep e r.2 := by
  rcases query with (coin | command) | refused
  · exact birth_quiet setup checks representation created selected pairs publicKey challenge writer _ (by trivial)
      (fun _ _ _ same => by cases same) (fun _ same => by cases same) e
  · cases command
    case accept raw => exact absurd rfl (notAccept raw)
    case build session payload => exact absurd rfl (notBuild session payload)
    case finish owner raw => exact absurd rfl (notFinish owner raw)
    case create edPin mlPin keyId => exact absurd rfl (notCreate edPin mlPin keyId)
    case bundle owner => exact absurd rfl (notBundle owner)
    all_goals
      exact birth_quiet setup checks representation created selected pairs publicKey challenge writer _ (by trivial)
        (fun _ _ _ same => by cases same) (fun _ same => by cases same) e
  · cases refused
    all_goals
      exact birth_quiet setup checks representation created selected pairs publicKey challenge writer _ (by trivial)
        (fun _ _ _ same => by cases same) (fun _ same => by cases same) e

/-- The decorated template Build keeps the early provider and the owners. -/
theorem birth_template_build (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.build session payload))))).run s), BirthKeep s.1 y.2.1 := by
  intro y hy
  simp only [ghostTemplate, tap, StateT.run, support_map] at hy
  obtain ⟨r, mem, rfl⟩ := hy
  change r ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
    build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
      (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1) at mem
  rw [StateT.run_map, support_map] at mem
  obtain ⟨q, built, rfl⟩ := mem
  have framed := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame
    (fun request => StateT.lift (adHashEnv request)) pin (reserve reservePeer) present
    (service (slotOf false) setup.source view failure allocation erased helper (RegistrationNativeMldsa.owned mlSource credential)
      writer setup.hmac s.1) session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) s.1.front
  rw [world_build_run] at built
  unfold frontend at built
  rw [← framed, StateT.run_map, Functor.map_map, support_map] at built
  obtain ⟨inner, -, rfl⟩ := built
  exact ⟨rfl, rfl⟩

/-- Every decorated template query other than Create and Bundle keeps the early pool rows and the ordered owner KEM public keys. -/
theorem birth_template_keep (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (notCreate : ∀ edPin mlPin keyId, query ≠ .inl (.inr (.create edPin mlPin keyId)))
    (notBundle : ∀ owner, query ≠ .inl (.inr (.bundle owner))) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inl (ordinal, query))).run s),
      BirthKeep s.1 y.2.1 := by
  intro y hy
  by_cases isFinish : ∃ owner raw, query = .inl (.inr (.finish owner raw))
  · obtain ⟨owner, raw, rfl⟩ := isFinish
    change y ∈ support ((RegistrationNativeRawAdapter.resultOption <$> ghostFinish setup.hmac
      (agreementBeacon setup selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.finish owner raw))))))
      setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
      (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run s) at hy
    rw [StateT.run_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact birth_ghost_finish setup selected pairs publicKey challenge _ _ owner _ s z hz
  by_cases isBuild : ∃ session payload, query = .inl (.inr (.build session payload))
  · obtain ⟨session, payload, rfl⟩ := isBuild
    exact birth_template_build setup checks representation reservePackets credential view failure allocation reserveRegistration
      reservePeer erased helper created selected pairs publicKey challenge selectedAccept ordinal session payload s y hy
  have generic : y ∈ support ((tap (templateService setup checks representation created selected pairs publicKey challenge
      writer credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
      (.inl (ordinal, query))) (fun _ _ log => log)).run s) := by
    rcases query with (coin | command) | refused
    · exact hy
    · cases command
      case build session payload => exact absurd ⟨session, payload, rfl⟩ isBuild
      case finish owner raw => exact absurd ⟨owner, raw, rfl⟩ isFinish
      all_goals exact hy
    · cases refused <;> exact hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s y generic
  by_cases isAccept : ∃ raw, query = .inl (.inr (.accept raw))
  · obtain ⟨raw, rfl⟩ := isAccept
    exact birth_family_accept setup checks representation reservePackets credential view failure allocation reserveRegistration
      reservePeer erased helper created selected pairs publicKey challenge (slotOf false) _ raw s.1 r hr
  · exact birth_family_quiet setup checks representation reservePackets credential view failure allocation reserveRegistration
      reservePeer erased helper created selected pairs publicKey challenge (slotOf false) _ query
      (fun raw same => isAccept ⟨raw, same⟩) (fun session payload same => isBuild ⟨session, payload, same⟩)
      (fun owner raw same => isFinish ⟨owner, raw, same⟩) notCreate notBundle s.1 r hr

/-- The decorated template Create keeps the alignment. -/
theorem birth_template_create (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal : Nat) (edPin mlPin : Slice U8) (keyId : U64)
    (s : State n mlSource KemSK P × Log n) (held : BirthAligned pairs s.1.provider.1.keys s.1.beacons) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.create edPin mlPin keyId))))).run s),
      BirthAligned pairs y.2.1.provider.1.keys y.2.1.beacons := by
  intro y hy
  change y ∈ support ((tap (templateService setup checks representation created selected pairs publicKey challenge
    writer credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
    (.inl (ordinal, .inl (.inr (.create edPin mlPin keyId))))) (fun _ _ log => log)).run s) at hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s y hy
  change r ∈ support ((quiet setup checks representation created selected pairs publicKey challenge writer
    (.inl (.inr (.create edPin mlPin keyId))) trivial).run s.1) at hr
  simp only [quiet, entryZoom_run, support_map] at hr
  obtain ⟨c, called, rfl⟩ := hr
  exact birth_create_core setup checks representation created selected pairs publicKey challenge writer edPin mlPin keyId
    (entryCore s.1) c called held

/-- The decorated template Bundle keeps the frame; a successful reply is the bytes of a packet carrying the stored owner key. -/
theorem birth_template_bundle (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal index : Nat)
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.bundle index))))).run s),
      BirthKeep s.1 y.2.1 ∧ ∀ bytes, y.1 = some bytes → ∃ owner packet, s.1.beacons[index]? = some owner ∧
        RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet ∧
        RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  intro y hy
  change y ∈ support ((tap (templateService setup checks representation created selected pairs publicKey challenge
    writer credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
    (.inl (ordinal, .inl (.inr (.bundle index))))) (fun _ _ log => log)).run s) at hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s y hy
  change r ∈ support ((quiet setup checks representation created selected pairs publicKey challenge writer
    (.inl (.inr (.bundle index))) trivial).run s.1) at hr
  simp only [quiet, entryZoom_run, support_map] at hr
  obtain ⟨c, called, rfl⟩ := hr
  obtain ⟨provider, beacons, published⟩ := birth_bundle_core setup checks representation created selected pairs publicKey
    challenge reservePackets index (entryCore s.1) c called
  exact ⟨⟨congrArg (fun p => p.1.keys) provider, beacons⟩, published⟩

/-- Every decorated environment step other than Create and Bundle keeps the frame. -/
theorem birth_step_keep (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvQuery)
    (notCreate : ∀ edPin mlPin keyId, command.val ≠ .create edPin mlPin keyId)
    (notBundle : ∀ owner, command.val ≠ .bundle owner) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared command).run s)) :
    BirthKeep s.1.entry y.2.1.entry := by
  have annotated : ∀ (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain),
      (∀ edPin mlPin keyId, low ≠ .inl (.inr (.create edPin mlPin keyId))) → (∀ owner, low ≠ .inl (.inr (.bundle owner))) →
      ∀ z ∈ support ((ghostAnnotated setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper selectedAccept selected prepared low).run s),
        BirthKeep s.1.entry z.2.1.entry := by
    intro low nc nb z hz
    obtain ⟨r, hr, -, entry, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared low s z hz
    rw [entry]
    exact birth_template_keep setup checks representation reservePackets credential view failure allocation reserveRegistration
      reservePeer erased helper _ _ _ _ _ _ _ low nc nb _ r hr
  rcases command with ⟨command, environment⟩
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command))).run s) at hy
  cases command with
  | create edPin mlPin keyId => exact absurd rfl (notCreate edPin mlPin keyId)
  | bundle owner => exact absurd rfl (notBundle owner)
  | _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      repeat' split at hy
      all_goals first
        | (simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
           subst hy
           exact birthKeep_refl _)
        | (simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
           exact annotated _ (fun _ _ _ same => by simp at same) (fun _ same => by simp at same) _ hy)

/-- Native-level frame of every decorated query other than Create and Bundle (any World). -/
theorem birth_native_keep {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain)
    (notCreate : ∀ edPin mlPin keyId, query ≠ .inr (.create edPin mlPin keyId))
    (notBundle : ∀ owner, query ≠ .inr (.bundle owner))
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run x)) :
    BirthKeep x.1.1.entry y.2.1.1.entry := by
  have bare := native_bare _ _ world _ x y hy
  by_cases quiet : NonEnv query
  · obtain ⟨platform, same⟩ := native_quiet_state _ reserveFrame query quiet x.1 _ bare
    rw [show y.2.1 = _ from same]
    exact ⟨rfl, rfl⟩
  · rcases query with coin | command
    · exact absurd trivial quiet
    · cases command
      case create edPin mlPin keyId => exact absurd rfl (notCreate edPin mlPin keyId)
      case bundle owner => exact absurd rfl (notBundle owner)
      all_goals first
        | exact absurd trivial quiet
        | (simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
            RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
            StateT.run] at bare
           exact birth_step_keep setup checks representation reservePackets credential view failure allocation
             reserveRegistration reservePeer erased helper selectedAccept selected prepared _
             (fun _ _ _ same => by simp at same) (fun _ same => by simp at same) x.1 _ (support_simulate_subset _ _ bare))

/-- Native-level Create (any World): the alignment of the owners with the early pool and the prepared family is kept. -/
theorem birth_native_create {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (edPin mlPin : Pqxdh.Bytes) (keyId : U64)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.create edPin mlPin keyId))).run x))
    (held : BirthAligned prepared.pairs x.1.1.entry.provider.1.keys x.1.1.entry.beacons) :
    BirthAligned prepared.pairs y.2.1.1.entry.provider.1.keys y.2.1.1.entry.beacons := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  have stepped := support_simulate_subset _ _ bare
  change (y.1, y.2.1) ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.create edPin mlPin keyId)))).run x.1) at stepped
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at stepped
  split_ifs at stepped
  · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
    obtain ⟨r, hr, -, entry, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ x.1 _ stepped
    simp only at entry
    rw [entry]
    exact birth_template_create setup checks representation reservePackets credential view failure allocation
      reserveRegistration reservePeer erased helper _ _ _ _ _ _ _ _ _ _ _ held r hr
  all_goals
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at stepped
    have same : y.2.1 = x.1 := congrArg Prod.snd stepped
    rw [same]
    exact held

/-- Native-level Bundle (any World): the frame is kept; a successful reply parses on the canonical concrete wire to a packet whose attached PQ field carries the KEM public key of the owner stored at the requested index. -/
theorem birth_native_bundle {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (index : Nat)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.bundle index))).run x)) :
    BirthKeep x.1.1.entry y.2.1.1.entry ∧ ∀ bytes, y.1 = some bytes → ∃ owner packet,
      x.1.1.entry.beacons[index]? = some owner ∧ RegistrationNativeWire.readInit canonWire bytes = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  have stepped := support_simulate_subset _ _ bare
  change (y.1, y.2.1) ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.bundle index)))).run x.1) at stepped
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
    RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
  obtain ⟨r, hr, reply, entry, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ x.1 _ stepped
  obtain ⟨kept, published⟩ := birth_template_bundle setup checks representation reservePackets credential view failure
    allocation reserveRegistration reservePeer erased helper _ _ _ _ _ _ _ _ _ r hr
  simp only at reply entry
  refine ⟨by rw [entry]; exact kept, fun bytes same => ?_⟩
  rw [reply] at same
  obtain ⟨owner, packet, found, decoded, key⟩ := published bytes same
  exact ⟨owner, packet, found, decoded, key⟩

end Template

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_accept_mapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_accept_mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_family_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_family_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_family_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_family_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_template_bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_step_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_step_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_native_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_native_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_native_create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_native_create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_native_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_native_bundle
