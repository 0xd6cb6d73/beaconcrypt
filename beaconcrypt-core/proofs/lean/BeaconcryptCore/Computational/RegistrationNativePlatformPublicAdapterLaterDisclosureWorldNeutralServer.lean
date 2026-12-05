-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteAuth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild
/-! World-neutral normal forms of the Server-side and literal callbacks of the archival route A' (A-FA-16e).

The two callback families of the later-disclosure middle hop, the uniform-entry family `LaterDisclosureEntryCallbacks.family` (Codex side) and its World-external mirror `LaterDisclosureWorldInterpreter.family` (joint side), run the same callback programs under different leaf handlers (contract C-W). This module shows, for the Server-side and literal low callbacks, that these programs touch the entry state only in a World-neutral way.

Accept. The root-reference Current client `ArchivalRootReferenceCurrent.typedAccept` (and its stages `begin`, `afterAuthentication`, `afterPin`, `accept`) reads the entry state through three boundary leaves: `.view` (control state and replay set), `.tick` (the parsed-Accept counter) and `.pin` (the stored Server pin). `sideW` gives each of them its whole-state meaning (a read of the complete entry state, followed for `.tick` by a write), and `sideN` the World-neutral one (the World-erased read and the World-preserving write). `current_neutral` proves that every Current program has `simulateQ sideN` as World-neutral normal form of `simulateQ sideW`, for an arbitrary lawful interpreter in the sense of `Neutralizes`; its normal form contains no boundary state leaf (`Residual`), only World-neutral requests, retention, presence/agreement and the authentication and reservation leaves. `codex_accept_normal` and `world_accept_normal` instantiate this at both families: each Accept callback is, as a stateful computation, its own leaf handler under `embedN` applied to the normal form `acceptN`, i.e. the Accept state accesses of both families read only the World-erased state and write back keeping the record World.

Literal callbacks. The Build, coin, HMAC, hash, record-send and refused oversized low queries are single leaf queries of their family (Build's whole-state access is the root-reference frontend wrapper, World only through leaves, handled by A-FA-16d), so they are their own normal forms (`literal_query_neutral`, `literal_normal`). The Beacon callbacks (create, bundle, finish) are A-FA-16f's.

Commutation. `server_step` collects, for every Server-side query whose two family callbacks are both environment callbacks (accept, build, coin, HMAC, hash), the per-callback obligation `WorldCommuteLocal.Step` of the known World client at the low-query level, from A-FA-16b (`quiet_coin_step`, `quiet_hmac_step`, `quiet_hash_step`), A-FA-16c (`acceptCallback_step`) and A-FA-16d (`build_query_step`), through the raw Init parsing of the low Accept query (`accept_query_step`). The record sends are not environment commands; the World client answers them straight from the World (A-FA-16g `send_commute`), so no family-level step is claimed for them. No cryptographic assumption, probability bound, execution equality or hop hypothesis is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (NSpec embedN withWorld)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (Step pure_step quiet_coin_step quiet_hmac_step
  quiet_hash_step acceptCallback_step)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild (step_map build_query_step)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (View)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Accept: the boundary leaves of the root-reference Current client -/

/-- The leaf spec of the root-reference Current client (`C/RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.lean:39`): retention, presence and agreement leaves next to the boundary requests. -/
abbrev CurrentSpec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec

/-- Current leaves other than the three boundary state reads and updates (`.view`, `.tick`, `.pin`). -/
def Residual : CurrentSpec.Domain → Prop
  | .inl _ => True
  | .inr .view => False
  | .inr .tick => False
  | .inr .pin => False
  | .inr (.authenticate _ _) => True
  | .inr .reserve => True

/-- The Current view of an entry state: control state and replay set of the root-reference frontend. -/
def viewOf (e : State n mlSource KemSK P) : View := ⟨e.front.control, e.front.consumed⟩

/-- The parsed-Accept counter update. -/
def tickOf (e : State n mlSource KemSK P) : State n mlSource KemSK P := { e with parsedAccepts := e.parsedAccepts + 1 }

/-- The stored Server pin of an entry state (the pure dc5 pin). -/
def pinOf (e : State n mlSource KemSK P) : RustM (core.option.Option session.ServerAuthenticationPin) := .ok (.Some e.front.pin)

/-- The whole-state meaning of the Current leaves: the boundary reads read the complete entry state, the counter update reads and overwrites it, every other leaf is kept. -/
def sideW : QueryImpl CurrentSpec (OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) CurrentSpec))
  | .inl query => liftW (Leaf := CurrentSpec) (.inl query)
  | .inr .view => getW >>= fun e => pure (viewOf e)
  | .inr .tick => getW >>= fun e => putW (tickOf e)
  | .inr .pin => getW >>= fun e => pure (pinOf e)
  | .inr (.authenticate pin packet) => liftW (Leaf := CurrentSpec) (.inr (.authenticate pin packet))
  | .inr .reserve => liftW (Leaf := CurrentSpec) (.inr .reserve)

/-- The World-neutral meaning of the Current leaves: the boundary reads use the World-erased read, the counter update the World-erased read and the World-preserving write, every other leaf is kept. -/
def sideN : QueryImpl CurrentSpec (OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) CurrentSpec))
  | .inl query => liftN (Leaf := CurrentSpec) (.inl query)
  | .inr .view => readN >>= fun e => pure (viewOf e)
  | .inr .tick => readN >>= fun e => writeN (tickOf e)
  | .inr .pin => readN >>= fun e => pure (pinOf e)
  | .inr (.authenticate pin packet) => liftN (Leaf := CurrentSpec) (.inr (.authenticate pin packet))
  | .inr .reserve => liftN (Leaf := CurrentSpec) (.inr .reserve)

/-- Every Current leaf has its World-neutral meaning as normal form of its whole-state meaning. -/
theorem side_neutral (query : CurrentSpec.Domain) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual (sideW query) (sideN query) := by
  rcases query with query | query
  · exact neutral_leaf (Leaf := CurrentSpec) (.inl query) trivial
  · cases query with
    | view => exact read_neutral _ (fun _ _ => rfl) _ fun c => neutral_pure (viewOf c)
    | tick => exact modify_neutral tickOf (fun _ _ => rfl)
    | pin => exact read_neutral _ (fun _ _ => rfl) _ fun c => neutral_pure (pinOf c)
    | authenticate pin packet => exact neutral_leaf (Leaf := CurrentSpec) (.inr (.authenticate pin packet)) trivial
    | reserve => exact neutral_leaf (Leaf := CurrentSpec) (.inr .reserve) trivial

/-- Every program of the root-reference Current client is World-neutral: its whole-state reading has the World-neutral reading as normal form. -/
theorem current_neutral {α : Type} (work : OracleComp CurrentSpec α) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual (simulateQ sideW work) (simulateQ sideN work) :=
  neutral_simulate sideW sideN side_neutral work

/-- The whole-state reading of the typed Current Accept (`ArchivalRootReferenceCurrent.typedAccept`, `…ArchivalRootReferenceCurrent.lean:129`). -/
def acceptW (packet : registration.InitPacket) :
    OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) CurrentSpec) (RustM (Option Nat)) :=
  simulateQ sideW (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- The World-neutral normal form of the typed Current Accept. -/
def acceptN (packet : registration.InitPacket) :
    OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) CurrentSpec) (RustM (Option Nat)) :=
  simulateQ sideN (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- The replay check and one-use retention stage (`…ArchivalRootReferenceCurrent.lean:53`) is World-neutral. -/
theorem begin_neutral (authenticated : registration.AuthenticatedInit) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual
      (simulateQ sideW (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated))
      (simulateQ sideN (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)) :=
  current_neutral _

/-- The post-authentication stage (replay check, reservation, retention) is World-neutral. -/
theorem afterAuthentication_neutral (authenticated : registration.AuthenticatedInit) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual
      (simulateQ sideW (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated))
      (simulateQ sideN (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)) :=
  current_neutral _

/-- The post-pin stage (authentication and everything after it) is World-neutral. -/
theorem afterPin_neutral (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual
      (simulateQ sideW (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin))
      (simulateQ sideN (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)) :=
  current_neutral _

/-- The untyped Current Accept (stored-pin read, then the post-pin stage) is World-neutral. -/
theorem accept_neutral (packet : registration.InitPacket) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual
      (simulateQ sideW (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet))
      (simulateQ sideN (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)) :=
  current_neutral _

/-- The typed Current Accept (parsed-Accept counter update, then the Accept) is World-neutral with normal form `acceptN`. -/
theorem typedAccept_neutral (packet : registration.InitPacket) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual (acceptW packet) (acceptN packet) :=
  current_neutral _

/-- On the entry state, a Current leaf handler whose boundary leaves are the whole-state reads and update turns the whole-state reading of a Current program into the program itself. -/
private theorem whole_reading {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (handler : QueryImpl CurrentSpec (StateT (State n mlSource KemSK P) m))
    (side : ∀ query, simulateQ (joinW wholeId handler) (sideW query) = handler query) (work : OracleComp CurrentSpec α) :
    simulateQ (joinW wholeId handler) (simulateQ sideW work) = simulateQ handler work := by
  rw [← QueryImpl.simulateQ_compose]
  have handlers : (joinW wholeId handler ∘ₛ sideW) = handler := by
    funext query
    rw [QueryImpl.apply_compose]
    exact side query
  rw [handlers]

/-- A handler whose boundary leaves are the actual whole-state reads and update of the entry state runs every Current program as its World-neutral normal form under `embedN` of the same handler. -/
theorem current_normal {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (handler : QueryImpl CurrentSpec (StateT (State n mlSource KemSK P) m))
    (view : handler (.inr .view) = fun e => pure (viewOf e, e))
    (tick : handler (.inr .tick) = fun e => pure ((), tickOf e))
    (pin : handler (.inr .pin) = fun e => pure (pinOf e, e)) (work : OracleComp CurrentSpec α) :
    simulateQ handler work = simulateQ (embedN handler) (simulateQ sideN work) := by
  rw [← normal_form (current_neutral work) handler]
  refine (whole_reading handler ?_ work).symm
  intro query
  rcases query with query | query
  · simp only [sideW, liftW, simulateQ_spec_query]
    rfl
  · cases query with
    | view =>
      rw [view]
      simp only [sideW, getW, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
      apply StateT.ext
      intro s
      rw [StateT.run_bind]
      change (pure (s, s) : m _) >>= _ = _
      rw [pure_bind]
      rfl
    | tick =>
      rw [tick]
      simp only [sideW, getW, putW, simulateQ_bind, simulateQ_spec_query]
      apply StateT.ext
      intro s
      rw [StateT.run_bind]
      change (pure (s, s) : m _) >>= _ = _
      rw [pure_bind]
      rfl
    | pin =>
      rw [pin]
      simp only [sideW, getW, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
      apply StateT.ext
      intro s
      rw [StateT.run_bind]
      change (pure (s, s) : m _) >>= _ = _
      rw [pure_bind]
      rfl
    | authenticate pin packet =>
      simp only [sideW, liftW, simulateQ_spec_query]
      rfl
    | reserve =>
      simp only [sideW, liftW, simulateQ_spec_query]
      rfl

section Codex
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}

/-- The entry Accept callback of the Codex family (`EntryCallbacksAccept.accept`, `C/RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.lean:173`) is its own handler under `embedN` applied to the World-neutral normal form `acceptN`. -/
theorem codex_accept_normal (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept source hmac old setup codec route verify
        reserveRegistration packet =
      simulateQ (embedN (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler source hmac old setup
        codec route verify reserveRegistration)) (acceptN packet) :=
  current_normal _ rfl rfl rfl _

end Codex

/-- The World-external Accept callback of the joint family (`WorldInterpreterLeaves.accept`, `C/RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves.lean:146`) is its own handler under `embedN` applied to the World-neutral normal form `acceptN`. -/
theorem world_accept_normal (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (OracleComp (PqxdhRecordLiftInterface.EnvEffects n))))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (packet : registration.InitPacket) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept source hmac old crypto verify reserveRegistration packet =
      simulateQ (embedN (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac old crypto
        verify reserveRegistration)) (acceptN packet) :=
  current_normal _ rfl rfl rfl _

/-! ## Literal low callbacks -/

/-- The low query spec of the public adapter. -/
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec

/-- The whole-state reading of the low Accept query: the raw Init parsing of both families, then the typed Current Accept with the raw reply projection. -/
noncomputable def acceptLowW (raw : Slice U8) :
    OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) CurrentSpec) (LowSpec.Range (.inl (.inr (.accept raw)))) :=
  match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none => pure none
  | some packet => RegistrationNativeRawAdapter.resultOption <$> acceptW packet

/-- The World-neutral normal form of the low Accept query. -/
noncomputable def acceptLowN (raw : Slice U8) :
    OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) CurrentSpec) (LowSpec.Range (.inl (.inr (.accept raw)))) :=
  match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none => pure none
  | some packet => RegistrationNativeRawAdapter.resultOption <$> acceptN packet

/-- The low Accept query is World-neutral through the raw Init parser: a refused parse is pure, a parsed packet runs the World-neutral typed Accept. -/
theorem accept_low_neutral (raw : Slice U8) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Residual (acceptLowW raw) (acceptLowN raw) := by
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
    simp only [acceptLowW, acceptLowN, parsed]
    exact neutral_pure none
  | some packet =>
    simp only [acceptLowW, acceptLowN, parsed]
    exact neutral_map _ (typedAccept_neutral packet)

/-- The Server-side and literal low queries that are a single leaf of their family: Build, coin, public HMAC, hash, the four record sends and the two refused oversized sends (not Accept, whose callback has internal state accesses, and not the Beacon callbacks create, bundle and finish). -/
def Literal : LowSpec.Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr (.create _ _ _)) => False
  | .inl (.inr (.bundle _)) => False
  | .inl (.inr (.accept _)) => False
  | .inl (.inr (.build _ _)) => True
  | .inl (.inr (.finish _ _)) => False
  | .inl (.inr (.hmac _ _)) => True
  | .inl (.inr (.hash _)) => True
  | .inl (.inr (.serverSend _ _)) => True
  | .inl (.inr (.serverRaw _)) => True
  | .inl (.inr (.beaconSend _ _)) => True
  | .inl (.inr (.beaconRaw _ _)) => True
  | .inr (.serverSend _ _ _) => True
  | .inr (.beaconSend _ _ _) => True

/-- A literal low query is its own normal form. -/
theorem literal_query_neutral (query : LowSpec.Domain) (literal : Literal query) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Literal (liftW query) (liftN query) :=
  neutral_leaf query literal

/-- The normal form of a single low query runs, under `embedN` of any low family, as that family's callback. -/
theorem literal_normal {m : Type → Type} [Monad m] [LawfulMonad m]
    (family : QueryImpl LowSpec (StateT (State n mlSource KemSK P) m)) (query : LowSpec.Domain) :
    simulateQ (embedN family) (liftN query) = family query := by
  simp only [liftN, simulateQ_spec_query]
  rfl

/-! ## Commutation of the Server-side environment callbacks -/

/-- The Server-side low queries whose callbacks are environment callbacks of both families: Accept, Build, coin, public HMAC and hash. -/
def ServerQuery : LowSpec.Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr (.accept _)) => True
  | .inl (.inr (.build _ _)) => True
  | .inl (.inr (.hmac _ _)) => True
  | .inl (.inr (.hash _)) => True
  | _ => False

section Family
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "worldFamily" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks
  representation created selected pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer
  erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf (n := n) false)

local notation "codexFamily" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper

/-- The low Accept query (raw Init parsing, typed Accept callback, reply projection) commutes for the known World client. -/
theorem accept_query_step (exposed : Bool) (raw : Slice U8) :
    Step (worldFamily exposed (.inl (.inr (.accept raw)))) (codexFamily exposed (.inl (.inr (.accept raw)))) := by
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family, parsed]
    exact pure_step (fun e => (none, e)) fun _ _ => rfl
  | some packet =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family, parsed]
    exact step_map _ _ _ (acceptCallback_step setup checks representation created selected pairs publicKey challenge exposed wire
      route reserveRegistration packet)

/-- The low coin query commutes for the known World client. -/
theorem coin_query_step (exposed : Bool) (coin : unifSpec.Domain) :
    Step (worldFamily exposed (.inl (.inl coin))) (codexFamily exposed (.inl (.inl coin))) :=
  quiet_coin_step setup checks representation created selected pairs publicKey challenge writer wire route reserveFrame coin

/-- The low public HMAC query commutes for the known World client. -/
theorem hmac_query_step (exposed : Bool) (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    Step (worldFamily exposed (.inl (.inr (.hmac key message)))) (codexFamily exposed (.inl (.inr (.hmac key message)))) :=
  quiet_hmac_step setup checks representation created selected pairs publicKey challenge writer wire route reserveFrame key message

/-- The low hash query commutes for the known World client. -/
theorem hash_query_step (exposed : Bool) (bytes : Pqxdh.Bytes) :
    Step (worldFamily exposed (.inl (.inr (.hash bytes)))) (codexFamily exposed (.inl (.inr (.hash bytes)))) :=
  quiet_hash_step setup checks representation created selected pairs publicKey challenge writer wire route reserveFrame bytes

/-- Every Server-side environment low query (Accept, Build, coin, public HMAC, hash) commutes for the known World client. -/
theorem server_step (exposed : Bool) (query : LowSpec.Domain) (server : ServerQuery query) :
    Step (worldFamily exposed query) (codexFamily exposed query) := by
  rcases query with (coin | query) | query
  · exact coin_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper exposed coin
  · cases query
    case accept raw =>
      exact accept_query_step setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper exposed raw
    case build session payload =>
      exact build_query_step setup checks representation created selected pairs publicKey challenge wire
        route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper exposed session payload
    case hmac key message =>
      exact hmac_query_step setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper exposed key message
    case hash bytes =>
      exact hash_query_step setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper exposed bytes
    all_goals exact False.elim server
  · exact False.elim server

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer

/-! ## Value dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.server_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.acceptCallback_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_coin_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hmac_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hash_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.step_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.codex_accept_normal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_normal, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.side_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.read_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.modify_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_simulate, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_laws, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.wholeId_laws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.world_accept_normal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_normal, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.side_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.read_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.modify_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_simulate, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_laws, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.wholeId_laws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_low_neutral includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.typedAccept_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.neutral_pure]

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.CurrentSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.CurrentSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Residual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.viewOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.viewOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.tickOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.tickOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.pinOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.pinOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.sideW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.sideW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.sideN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.sideN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.side_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.side_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.begin_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.begin_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.afterAuthentication_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.afterAuthentication_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.afterPin_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.afterPin_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.typedAccept_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.typedAccept_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.current_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.codex_accept_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.codex_accept_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.world_accept_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.world_accept_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.LowSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.LowSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptLowW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptLowW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptLowN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.acceptLowN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_low_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_low_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Literal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.Literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_query_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_query_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.ServerQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.ServerQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.coin_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.coin_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.hmac_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.hmac_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.hash_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.hash_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.server_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.server_step
