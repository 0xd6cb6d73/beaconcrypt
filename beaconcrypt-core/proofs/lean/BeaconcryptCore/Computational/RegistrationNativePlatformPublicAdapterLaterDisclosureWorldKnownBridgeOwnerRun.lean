-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeBuildCt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeBirth
/-! Owner-side run clauses of the Bridge (A-FA-17 step V3, items R5 and R6 owner half).

* `BuildCt`: for every successful Build entry and every Accept entry of the same session, some Key and ciphertext satisfy `AccGood` at that Accept's parsed ordinal, and the Build response serialization carries that ciphertext on the canonical concrete wire (`ResponseCt`). Kept by every native query given `TokenInv` before the query (`buildct_core`): a Build publishes the ciphertext of the token it moves (`native_build_ciphertext`), and that token satisfies `TokenInv.tokens`; a later Accept never returns the handle of an earlier Build (`TokenInv.builds`).
* `OwnerAtom selected challenge`: every logged `.owner o` install with a successful Finish entry `finish o raw` has the atom word when `o = selected` and `raw` reads on the concrete wire to a packet carrying `ciphertextArray challenge`. Kept by every native query given `OwnerBridge` and `BirthInv` (stored KEM handle = owner index) before the query (`atom_core`), using `native_finish_atom` (WK.BridgeOwnerAtom).
* `ghost_owner_joint`: `TokenInv`, `BirthInv`, `OwnerBridge`, `BuildCt` and `OwnerAtom` jointly on every World-run outcome of the decorated known client, for one startup record and one drawn `prepared`. -/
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
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativeEntropyRun (Outcome)

/-! ## The clauses -/

section Inv
variable {n : Nat}

/-- Build responses carry the ciphertext of their session's token. -/
def BuildCt (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (transcript : List RegistrationNativeInterface.Entry) : Prop :=
  ∀ session payload response, BuildEntry transcript session payload response → ∀ index raw, AcceptEntry transcript index raw session →
    ∃ (key : Key) (ciphertext : Std.Array Std.U8 1088#usize),
      AccGood (n := n) selectedAccept publicKey challenge crypto verify (parsedCount (transcript.take index)) raw key ciphertext ∧
        ResponseCt response.serialized ciphertext

/-- The owner atom clause. -/
def OwnerAtom (selected : Nat) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (transcript : List RegistrationNativeInterface.Entry) (log : Log n) : Prop :=
  ∀ install ∈ log, ∀ owner, install.handle = .owner owner → ∀ index raw, FinishEntry transcript index owner raw →
    owner = selected → ∀ value, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some value →
      value.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray challenge → install.key.word = .atom

theorem buildct_start (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) :
    BuildCt (n := n) selectedAccept publicKey challenge crypto verify [] := by
  intro session payload response found
  simp [BuildEntry] at found

theorem atom_start (selected : Nat) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) :
    OwnerAtom selected challenge [] ([] : Log n) := fun _ mem => absurd mem List.not_mem_nil

/-- Appending an entry that is neither a successful Accept nor a successful Build keeps `BuildCt`. -/
theorem buildct_frame (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (held : BuildCt (n := n) selectedAccept publicKey challenge crypto verify transcript)
    (noAccept : ∀ raw session, entry ≠ ⟨.inl (.inr (.accept raw)), some session⟩)
    (notBuild : ∀ session payload response, entry ≠ ⟨.inl (.inr (.build session payload)), some response⟩) :
    BuildCt (n := n) selectedAccept publicKey challenge crypto verify (transcript ++ [entry]) := by
  intro session payload response found index raw accepted
  rcases (buildEntry_append _ _ _ _ _).mp found with old | same
  · rcases acceptEntry_append transcript entry index raw session accepted with ⟨below, oldAccept⟩ | ⟨-, same⟩
    · rw [take_append_old transcript entry index (Nat.le_of_lt below)]
      exact held session payload response old index raw oldAccept
    · exact absurd same (noAccept raw session)
  · exact absurd same (notBuild session payload response)

/-- Appending an entry that is not a successful Finish, with no new owner install, keeps `OwnerAtom`. -/
theorem atom_frame (selected : Nat) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry) (log log' : Log n)
    (held : OwnerAtom selected challenge transcript log)
    (notFinish : ∀ owner raw bytes, entry ≠ ⟨.inl (.inr (.finish owner raw)), some bytes⟩) (same : LogOwnerSame log log') :
    OwnerAtom selected challenge (transcript ++ [entry]) log' := by
  intro install mem owner handle index raw found
  rcases finishEntry_append transcript entry index owner raw found with old | ⟨-, bytes, shape⟩
  · exact held install (logOwnerSame_mem log log' same install mem owner handle) owner handle index raw old
  · exact absurd shape (notFinish owner raw bytes)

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

/-- Every recorded native query keeps `BuildCt`, given `TokenInv` before the query (any World). -/
theorem buildct_core {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (e : EA n mlSource KemSK P × Log n) (w : W)
    (token : TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript
      e.1.entry e.2)
    (held : BuildCt (n := n) selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    BuildCt (n := n) selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify
      (transcript ++ [⟨.inl query, y.1⟩]) := by
  by_cases isAccept : ∃ raw, query = .inr (.accept raw)
  · obtain ⟨raw, rfl⟩ := isAccept
    obtain ⟨-, result⟩ := native_accept setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world raw (e, w) y hy
    have fresh : ∀ raw' session, (⟨.inl (.inr (.accept raw)), y.1⟩ : RegistrationNativeInterface.Entry) =
        ⟨.inl (.inr (.accept raw')), some session⟩ → session = e.1.entry.front.sessions.length := by
      intro raw' session same
      simp only [RegistrationNativeInterface.Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        RegistrationNativeInterface.Command.accept.injEq] at same
      obtain ⟨-, replied⟩ := same
      have replied' : y.1 = some session := eq_of_heq replied
      rcases result with ⟨-, reply, -⟩ | ⟨packet, -, post⟩
      · rw [reply] at replied'
        cases replied'
      · exact (post.appended session (by simp only; rw [replied'])).1
    intro session payload response found index raw' accepted
    rcases (buildEntry_append _ _ _ _ _).mp found with old | same
    · rcases acceptEntry_append transcript _ index raw' session accepted with ⟨below, oldAccept⟩ | ⟨-, same⟩
      · rw [take_append_old transcript _ index (Nat.le_of_lt below)]
        exact held session payload response old index raw' oldAccept
      · have bound := token.builds session payload response old
        have length := fresh raw' session same
        omega
    · cases same
  by_cases isBuild : ∃ session payload, query = .inr (.build session payload)
  · obtain ⟨session, payload, rfl⟩ := isBuild
    obtain ⟨-, taken⟩ := native_build_log setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world session payload (e, w) y hy
    intro session' payload' response found index raw accepted
    have oldAccept : AcceptEntry transcript index raw session' ∧ index < transcript.length := by
      rcases acceptEntry_append transcript _ index raw session' accepted with ⟨below, old⟩ | ⟨-, same⟩
      · exact ⟨old, below⟩
      · cases same
    rw [take_append_old transcript _ index (Nat.le_of_lt oldAccept.2)]
    rcases (buildEntry_append _ _ _ _ _).mp found with old | same
    · exact held session' payload' response old index raw oldAccept.1
    · simp only [RegistrationNativeInterface.Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        RegistrationNativeInterface.Command.build.injEq] at same
      obtain ⟨⟨rfl, rfl⟩, replied⟩ := same
      have replied' : y.1 = some response := eq_of_heq replied
      obtain ⟨ready, moved, carried⟩ := native_build_ciphertext setup checks representation reservePackets credential view
        failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world _
        _ (e, w) y hy response replied'
      exact ⟨_, _, token.tokens index raw _ oldAccept.1 ready (take_found _ _ _ moved), carried⟩
  have notAccept : ∀ raw, query ≠ .inr (.accept raw) := fun raw same => isAccept ⟨raw, same⟩
  have notBuild : ∀ session payload, query ≠ .inr (.build session payload) :=
    fun session payload same => isBuild ⟨session, payload, same⟩
  exact buildct_frame selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript _ held
    (fun raw session same => notAccept raw (entry_accept_query query y.1 raw session same))
    (fun session payload response same => notBuild session payload (entry_build_query query y.1 session payload response same))

/-- Every recorded native query keeps `OwnerAtom` at the selected KEM handle and the drawn challenge, given `OwnerBridge` and `BirthInv` before the query (any World). -/
theorem atom_core {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (e : EA n mlSource KemSK P × Log n) (w : W) (bridge : OwnerBridge transcript e.1.entry e.2)
    (birth : BirthInv prepared.pairs transcript e.1.entry)
    (held : OwnerAtom selected prepared.challenge transcript e.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    OwnerAtom selected prepared.challenge (transcript ++ [⟨.inl query, y.1⟩]) y.2.1.2 := by
  by_cases isFinish : ∃ owner raw, query = .inr (.finish owner raw)
  · obtain ⟨owner, raw, rfl⟩ := isFinish
    obtain ⟨-, outcome⟩ := native_finish_atom setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world owner raw (e, w) y hy
    rcases outcome with ⟨log, silent⟩ | ⟨started, -, ready, mid, log, atomic⟩
    · refine atom_frame selected prepared.challenge transcript _ e.2 y.2.1.2 held (fun owner' raw' bytes same => ?_) (.inl log)
      revert same
      rw [silent]
      intro same
      cases same
    · have noInstall : ∀ install ∈ e.2, install.handle ≠ .owner owner :=
        fun install mem handle => ownerStarted_final _ _ started (bridge.installed install mem owner handle)
      rw [log]
      intro install mem owner' handle index raw' found
      rcases finishEntry_append transcript _ index owner' raw' found with old | ⟨-, bytes, shape⟩
      · rcases List.mem_cons.mp mem with rfl | older
        · cases handle
          obtain ⟨install, mem', handle'⟩ := bridge.finished index owner raw' old
          exact absurd handle' (noInstall install mem')
        · exact held install older owner' handle index raw' old
      · simp only [RegistrationNativeInterface.Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
          RegistrationNativeInterface.Command.finish.injEq] at shape
        obtain ⟨⟨rfl, rfl⟩, -⟩ := shape
        rcases List.mem_cons.mp mem with rfl | older
        · intro chosen value read carried
          obtain ⟨current, stored, -⟩ := started
          have handleIndex := birth.aligned.2.2 owner current stored
          exact atomic current stored (handleIndex.trans chosen) value read carried
        · exact absurd handle (noInstall install older)
  · have notFinish : ∀ owner raw, query ≠ .inr (.finish owner raw) := fun owner raw same => isFinish ⟨owner, raw, same⟩
    obtain ⟨-, same⟩ := native_owner_other setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query notFinish
      (e, w) y hy
    exact atom_frame selected prepared.challenge transcript _ e.2 y.2.1.2 held
      (fun owner raw bytes shape => notFinish owner raw (entry_finish_query query y.1 owner raw bytes shape)) same

/-- A coin or send query of the secrecy callbacks (no transcript entry) keeps `OwnerAtom`. -/
theorem atom_quiet {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true)
    (transcript : List RegistrationNativeInterface.Entry) (e : EA n mlSource KemSK P × Log n) (w : W)
    (held : OwnerAtom selected prepared.challenge transcript e.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    OwnerAtom selected prepared.challenge transcript y.2.1.2 := by
  have notFinish : ∀ owner raw, query ≠ .inr (.finish owner raw) := by
    intro owner raw same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  obtain ⟨-, same⟩ := native_owner_other setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query notFinish (e, w) y hy
  intro install mem owner handle index raw found
  exact held install (logOwnerSame_mem _ _ same install mem owner handle) owner handle index raw found

end Step

/-! ## On actual runs -/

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
/-- Token, bundle/birth, owner, Build-ciphertext and owner-atom parts of the Bridge on actual runs, for one startup record and one drawn KEM family. -/
theorem ghost_owner_joint {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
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
      BirthInv prepared.pairs finished.2.1.2.transcript finished.2.2.1.entry ∧
      OwnerBridge finished.2.1.2.transcript finished.2.2.1.entry finished.2.2.2 ∧
      BuildCt (n := n) target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify
        finished.2.1.2.transcript ∧
      OwnerAtom target.2.val prepared.challenge finished.2.1.2.transcript finished.2.2.2 := by
  obtain ⟨initial, prepared, w, -, owners, drawn, token, birth, bridge, built, atom⟩ := ghost_inv_started configuration bounds
    first second budget previous ensureInit identityIndex serverKeyId codec route target
    (fun _ prepared transcript e _ => TokenInv target.1.val prepared.publicKey prepared.challenge setup.source.crypto
      source.verify transcript e.1.entry e.2 ∧ BirthInv prepared.pairs transcript e.1.entry ∧
      OwnerBridge transcript e.1.entry e.2 ∧
      BuildCt (n := n) target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify transcript ∧
      OwnerAtom target.2.val prepared.challenge transcript e.2)
    (fun initial prepared w parsed owners _ => ⟨token_start target.1.val prepared.publicKey prepared.challenge
      setup.source.crypto source.verify _ parsed rfl, birth_start prepared.pairs _ owners rfl, owner_start _,
      buildct_start _ _ _ _ _, atom_start _ _⟩)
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
      configuration.reserveFrame _ query transcript e w held.2.1 y hy,
      owner_core setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held.2.2.1 y hy,
      buildct_core setup checks configuration.agreement.representation configuration.reservePackets initial.credential
      configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held.1 held.2.2.2.1 y hy,
      atom_core setup checks configuration.agreement.representation configuration.reservePackets initial.credential
      configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held.2.2.1 held.2.1 held.2.2.2.2 y hy⟩)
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
      configuration.reserveFrame _ query quiet transcript e w held.2.1 y hy,
      owner_quiet setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query quiet transcript e w held.2.2.1 y hy,
      held.2.2.2.1,
      atom_quiet setup checks configuration.agreement.representation configuration.reservePackets initial.credential
      configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query quiet transcript e w held.2.2.2.2 y hy⟩)
    (fun _ prepared transcript e _ secrecy reply held => ⟨token_secret target.1.val prepared.publicKey prepared.challenge
      setup.source.crypto source.verify transcript e.1.entry e.2 secrecy reply held.1,
      birth_secret prepared.pairs transcript e.1.entry secrecy reply held.2.1,
      owner_secret transcript e.1.entry e.2 secrecy reply held.2.2.1,
      buildct_frame _ _ _ _ _ transcript _ held.2.2.2.1 (fun _ _ same => by cases same) (fun _ _ _ same => by cases same),
      atom_frame _ _ transcript _ e.2 e.2 held.2.2.2.2 (fun _ _ _ same => by cases same) (.inl rfl)⟩)
    w₀ r supported finished reached
  exact ⟨initial, prepared, owners, drawn, token, birth, bridge, built, atom⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BuildCt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BuildCt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildct_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildct_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildct_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildct_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildct_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildct_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atom_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_owner_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_owner_joint
