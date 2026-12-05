-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeStep
/-! The peer part of the Bridge run invariant (A-FA-17 step V3, clause 4 and fact F1 on actual runs).

`PeerBridge transcript log world` relates the native transcript, the install log of the decorated known client and the record World:
- every logged peer install has its key ID installed in the World (`installed`);
- the log has at most one install per peer handle (`unique`);
- every logged peer install comes from a successful Build entry with that key ID (`logged`), and every successful Build entry has a logged peer install (`recorded`);
- at most one successful Build entry per key ID (`single`).
It holds at the start, is preserved by every native query run against the guarded record World (`peer_core`, `peer_quiet`) and by secrecy entries (`peer_secret`). The Build step uses F1 (`native_build_grants`: a published key ID was vacant before and is installed after); every other query only adds owner installs (`native_log_grow`) and only grows the peer table (`native_mono`). On every World-run outcome of `ghostWork` the final transcript, log and some World satisfy it (`ghost_peer_bridge`); in particular the most-recent-entry lookup of `ghostSlots` returns, for the key ID of a successful Build, the unique install written by that Build (`peerBridge_find`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (WorldSpec EnvEffects)
open RegistrationNativeEntropyInterface (Environment)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)

variable {n : Nat}

/-! ## The invariant -/

/-- A successful native Build entry of a session with a payload and a published response. -/
def BuildEntry (transcript : List RegistrationNativeInterface.Entry) (session : Nat) (payload : Option Pqxdh.Bytes)
    (response : PqxdhServerRegistrationPublication.Response) : Prop :=
  (⟨.inl (.inr (.build session payload)), some response⟩ : RegistrationNativeInterface.Entry) ∈ transcript

/-- Peer part of the Bridge run invariant. -/
structure PeerBridge (transcript : List RegistrationNativeInterface.Entry) (log : Log n) (w : World n) : Prop where
  installed : ∀ install ∈ log, ∀ keyId, install.handle = .peer keyId → PeerSet w keyId
  unique : ∀ install ∈ log, ∀ other ∈ log, ∀ keyId, install.handle = .peer keyId → other.handle = .peer keyId →
    install = other
  logged : ∀ install ∈ log, ∀ keyId, install.handle = .peer keyId →
    ∃ session payload response, BuildEntry transcript session payload response ∧ response.keyId = keyId
  recorded : ∀ session payload response, BuildEntry transcript session payload response →
    ∃ install ∈ log, install.handle = .peer response.keyId
  single : ∀ session payload response session' payload' response', BuildEntry transcript session payload response →
    BuildEntry transcript session' payload' response' → response.keyId = response'.keyId →
    session = session' ∧ payload = payload' ∧ response = response'

theorem peer_start (w : World n) : PeerBridge [] ([] : Log n) w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [BuildEntry]

theorem buildEntry_append (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (session : Nat) (payload : Option Pqxdh.Bytes) (response : PqxdhServerRegistrationPublication.Response) :
    BuildEntry (transcript ++ [entry]) session payload response ↔
      BuildEntry transcript session payload response ∨ entry = ⟨.inl (.inr (.build session payload)), some response⟩ := by
  simp only [BuildEntry, List.mem_append, List.mem_singleton]
  constructor
  · rintro (old | new)
    · exact .inl old
    · exact .inr new.symm
  · rintro (old | new)
    · exact .inl old
    · exact .inr new.symm

theorem entry_build_query (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.FullSpec.Range (.inl query))
    (session : Nat) (payload : Option Pqxdh.Bytes) (response : PqxdhServerRegistrationPublication.Response)
    (same : (⟨.inl query, reply⟩ : RegistrationNativeInterface.Entry) = ⟨.inl (.inr (.build session payload)), some response⟩) :
    query = .inr (.build session payload) := by
  cases same
  rfl

/-- Appending an entry that is not a successful Build keeps the invariant if the log only grows by owner installs and the peer table only grows. -/
theorem peer_frame (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (log log' : Log n) (w w' : World n) (held : PeerBridge transcript log w)
    (notBuild : ∀ session payload response, entry ≠ ⟨.inl (.inr (.build session payload)), some response⟩)
    (grown : Grow log log') (mono : PeerMono w w') : PeerBridge (transcript ++ [entry]) log' w' := by
  have old : ∀ install ∈ log', ∀ keyId, install.handle = .peer keyId → install ∈ log := by
    intro install mem keyId peer
    rcases grown.2 install mem with old | ⟨owner, owner_eq⟩
    · exact old
    · rw [peer] at owner_eq
      cases owner_eq
  have onlyOld : ∀ session payload response, BuildEntry (transcript ++ [entry]) session payload response →
      BuildEntry transcript session payload response := by
    intro session payload response mem
    rcases (buildEntry_append transcript entry session payload response).mp mem with old | new
    · exact old
    · exact absurd new (notBuild session payload response)
  refine ⟨fun install mem keyId peer => mono keyId (held.installed install (old install mem keyId peer) keyId peer),
    fun install mem other mem' keyId peer peer' => held.unique install (old install mem keyId peer) other
      (old other mem' keyId peer') keyId peer peer',
    fun install mem keyId peer => ?_, fun session payload response mem => ?_,
    fun session payload response session' payload' response' mem mem' same =>
      held.single session payload response session' payload' response' (onlyOld _ _ _ mem) (onlyOld _ _ _ mem') same⟩
  · obtain ⟨session, payload, response, entry_mem, key⟩ := held.logged install (old install mem keyId peer) keyId peer
    exact ⟨session, payload, response, (buildEntry_append transcript entry session payload response).mpr (.inl entry_mem), key⟩
  · obtain ⟨install, mem, peer⟩ := held.recorded session payload response (onlyOld _ _ _ mem)
    exact ⟨install, grown.1 install mem, peer⟩

/-- Appending a secrecy entry keeps the invariant. -/
theorem peer_secret (transcript : List RegistrationNativeInterface.Entry) (log : Log n) (w : World n)
    (secrecy : PqxdhDeploymentInterface.Secrecy) (reply : RegistrationNativeInterface.FullSpec.Range (.inr secrecy))
    (held : PeerBridge transcript log w) : PeerBridge (transcript ++ [⟨.inr secrecy, reply⟩]) log w :=
  peer_frame transcript _ log log w w held (fun _ _ _ same => by cases same) (grow_refl log) (peerMono_refl w)

/-- The most recent log install of the key ID of a successful Build is the unique install of that peer handle. -/
theorem peerBridge_find (transcript : List RegistrationNativeInterface.Entry) (log : Log n) (w : World n)
    (held : PeerBridge transcript log w) (session : Nat) (payload : Option Pqxdh.Bytes)
    (response : PqxdhServerRegistrationPublication.Response) (entry : BuildEntry transcript session payload response) :
    ∃ install, log.find? (fun install => decide (install.handle = .peer response.keyId)) = some install ∧ install ∈ log ∧
      install.handle = .peer response.keyId ∧ ∀ other ∈ log, other.handle = .peer response.keyId → other = install := by
  obtain ⟨present, mem, peer⟩ := held.recorded session payload response entry
  cases found : log.find? (fun install => decide (install.handle = .peer response.keyId)) with
  | none =>
      rw [List.find?_eq_none] at found
      exact absurd (decide_eq_true peer) (found present mem)
  | some install =>
      have mem' := List.mem_of_find?_eq_some found
      have peer' : install.handle = .peer response.keyId := by
        simpa using List.find?_some found
      exact ⟨install, rfl, mem', peer', fun other mem'' peer'' =>
        held.unique other mem'' install mem' response.keyId peer'' peer'⟩

/-! ## Preservation by native queries -/

section Step
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι P KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- Every native query of the decorated known environment, run against the guarded record World and recorded in the transcript, preserves the peer invariant. -/
theorem peer_core {I KemSK' Reader Response Failure : Type} {base' : OracleSpec I} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (setup' : PqxdhServerAuthExperiment.Setup base' KemSK') (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RegistrationNativeInterface.Spec.Domain)
    (transcript : List RegistrationNativeInterface.Entry) (e : EA n mlSource KemSK P × Log n) (w : World n)
    (held : PeerBridge transcript e.2 w) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup' codec route) query).run (e, w))) :
    PeerBridge (transcript ++ [⟨.inl query, y.1⟩]) y.2.1.2 y.2.2 := by
  have mono := native_mono _ _ setup' codec route query (e, w) y hy
  by_cases isBuild : ∃ session payload, query = .inr (.build session payload)
  · obtain ⟨session, payload, rfl⟩ := isBuild
    obtain ⟨logged, taken⟩ := native_build_log setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared (ghostReserve reserveFrame) _ session
      payload (e, w) y hy
    have granted := native_build_grants setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared (ghostReserve reserveFrame) setup' codec
      route session payload (e, w) y hy
    revert logged taken granted
    rcases y with ⟨reply, state, w'⟩
    intro logged taken granted
    change Option PqxdhServerRegistrationPublication.Response at reply
    cases reply with
    | none =>
        refine peer_frame transcript _ e.2 state.2 w w' held (fun session' payload' response same => ?_) ?_ mono
        · cases same
        · change state.2 = buildNote session e.1.entry none e.2 at logged
          rw [logged, buildNote_none]
          exact grow_refl _
    | some response =>
        obtain ⟨vacant, installed⟩ := granted response.keyId ⟨response, rfl, rfl⟩
        obtain ⟨ready, ready_eq⟩ := taken response rfl
        have log_eq : state.2 = ⟨.peer response.keyId, ready.reference,
            RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true e.1.entry ready.reference⟩ ::
              e.2 := by
          change state.2 = buildNote session e.1.entry (some response) e.2 at logged
          rw [logged]
          simp only [buildNote, ready_eq]
        have fresh : ∀ install ∈ e.2, install.handle ≠ .peer response.keyId := by
          intro install mem peer
          exact vacant (held.installed install mem response.keyId peer)
        have newEntry : BuildEntry (transcript ++ [⟨.inl (.inr (.build session payload)), some response⟩]) session payload
            response := (buildEntry_append _ _ _ _ _).mpr (.inr rfl)
        have cases_entry : ∀ session' payload' response', BuildEntry (transcript ++
            [⟨.inl (.inr (.build session payload)), some response⟩]) session' payload' response' →
            BuildEntry transcript session' payload' response' ∨
              (session' = session ∧ payload' = payload ∧ response' = response) := by
          intro session' payload' response' mem
          rcases (buildEntry_append _ _ _ _ _).mp mem with old | new
          · exact .inl old
          · cases new
            exact .inr ⟨rfl, rfl, rfl⟩
        have oldKey : ∀ session' payload' response', BuildEntry transcript session' payload' response' →
            response'.keyId ≠ response.keyId := by
          intro session' payload' response' mem same
          obtain ⟨install, mem', peer⟩ := held.recorded session' payload' response' mem
          rw [same] at peer
          exact fresh install mem' peer
        refine ⟨fun install mem keyId peer => ?_, fun install mem other mem' keyId peer peer' => ?_,
          fun install mem keyId peer => ?_, fun session' payload' response' mem => ?_,
          fun session₁ payload₁ response₁ session₂ payload₂ response₂ mem₁ mem₂ same => ?_⟩
        · rw [log_eq] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · cases peer
            exact installed
          · exact mono keyId (held.installed install mem keyId peer)
        · rw [log_eq] at mem mem'
          rcases List.mem_cons.mp mem with rfl | mem <;> rcases List.mem_cons.mp mem' with rfl | mem'
          · rfl
          · cases peer
            exact absurd peer' (fresh other mem')
          · cases peer'
            exact absurd peer (fresh install mem)
          · exact held.unique install mem other mem' keyId peer peer'
        · rw [log_eq] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · cases peer
            exact ⟨session, payload, response, newEntry, rfl⟩
          · obtain ⟨session', payload', response', entry, key⟩ := held.logged install mem keyId peer
            exact ⟨session', payload', response', (buildEntry_append _ _ _ _ _).mpr (.inl entry), key⟩
        · rw [log_eq]
          rcases cases_entry session' payload' response' mem with old | ⟨-, -, rfl⟩
          · obtain ⟨install, mem', peer⟩ := held.recorded session' payload' response' old
            exact ⟨install, List.mem_cons_of_mem _ mem', peer⟩
          · exact ⟨_, List.mem_cons_self, rfl⟩
        · rcases cases_entry _ _ _ mem₁ with old₁ | ⟨rfl, rfl, rfl⟩ <;>
            rcases cases_entry _ _ _ mem₂ with old₂ | ⟨rfl, rfl, rfl⟩
          · exact held.single _ _ _ _ _ _ old₁ old₂ same
          · exact absurd same (oldKey _ _ _ old₁)
          · exact absurd same.symm (oldKey _ _ _ old₂)
          · exact ⟨rfl, rfl, rfl⟩
  · have notBuild : ∀ session payload, query ≠ .inr (.build session payload) :=
      fun session payload same => isBuild ⟨session, payload, same⟩
    refine peer_frame transcript _ e.2 y.2.1.2 w y.2.2 held (fun session payload response same => ?_)
      (native_log_grow setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper selectedAccept selected prepared reserveFrame _ query notBuild (e, w) y hy) mono
    exact notBuild session payload (entry_build_query query y.1 session payload response same)

/-- A coin or send query of the secrecy callbacks (no transcript entry) preserves the peer invariant. -/
theorem peer_quiet {I KemSK' Reader Response Failure : Type} {base' : OracleSpec I} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (setup' : PqxdhServerAuthExperiment.Setup base' KemSK') (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true)
    (transcript : List RegistrationNativeInterface.Entry) (e : EA n mlSource KemSK P × Log n) (w : World n)
    (held : PeerBridge transcript e.2 w) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup' codec route) query).run (e, w))) :
    PeerBridge transcript y.2.1.2 y.2.2 := by
  have notBuild : ∀ session payload, query ≠ .inr (.build session payload) := by
    intro session payload same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  have grown := native_log_grow setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared reserveFrame _ query notBuild (e, w) y hy
  have mono := native_mono _ _ setup' codec route query (e, w) y hy
  have framed := peer_frame transcript ⟨.inl query, y.1⟩ e.2 y.2.1.2 w y.2.2 held
    (fun session payload response same => notBuild session payload (entry_build_query query y.1 session payload response same))
    grown mono
  refine ⟨framed.installed, framed.unique, fun install mem keyId peer => ?_, fun session payload response mem => ?_,
    fun session payload response session' payload' response' mem mem' same =>
      held.single session payload response session' payload' response' mem mem' same⟩
  · have old : install ∈ e.2 := by
      rcases grown.2 install mem with old | ⟨owner, owner_eq⟩
      · exact old
      · rw [peer] at owner_eq
        cases owner_eq
    exact held.logged install old keyId peer
  · obtain ⟨install, mem', peer⟩ := held.recorded session payload response mem
    exact ⟨install, grown.1 install mem', peer⟩

end Step

/-! ## Whole World runs of the decorated known client -/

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
/-- Peer Bridge on actual runs (clause 4 and F1): on every World-run outcome of the decorated known client, the final native transcript, the final install log and some record World satisfy `PeerBridge`. -/
theorem ghost_peer_bridge {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity) (w₀ : World n)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished) :
    ∃ w, PeerBridge finished.2.1.2.transcript finished.2.2.2 w := by
  obtain ⟨initial, prepared, w, held⟩ := ghost_inv configuration bounds first second budget previous ensureInit identityIndex
    serverKeyId codec route target (fun _ _ transcript e w => PeerBridge transcript e.2 w)
    (fun _ _ w => peer_start w)
    (fun initial prepared query transcript e w held y hy => peer_core setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame setup codec route query transcript e w held y hy)
    (fun initial prepared query transcript e w quiet held y hy => peer_quiet setup checks
      configuration.agreement.representation (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      initial.credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame setup codec route query quiet transcript e w held y hy)
    (fun _ _ transcript e w secrecy reply held => peer_secret transcript e.2 w secrecy reply held)
    w₀ r supported finished reached
  exact ⟨w, held⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BuildEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BuildEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PeerBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PeerBridge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildEntry_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildEntry_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_build_query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_build_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerBridge_find' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peerBridge_find

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_peer_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_peer_bridge
