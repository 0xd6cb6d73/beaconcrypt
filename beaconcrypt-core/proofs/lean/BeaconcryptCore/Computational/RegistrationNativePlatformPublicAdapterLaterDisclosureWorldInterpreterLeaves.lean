-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish
import BeaconcryptCore.Computational.RegistrationWorldAgreementCompiler
/-! World-external leaves of the later-disclosure entry callbacks: Accept and Finish.

The entry callbacks of `LaterDisclosureEntryCallbacks` run on the entry state `EntryCallbacksState.State`, whose Local World still contains the record World `world.world.1`, and they interpret every World request on that coordinate. The archival route A' environment instead keeps that coordinate at a fixed placeholder and reaches the shared record World only through `PqxdhRecordLiftInterface.EnvEffects` queries. This module gives the World-external counterparts of the Accept and Finish leaf handlers, typed `StateT EntryCallbacksState.State (OracleComp (EnvEffects n))`, i.e. over the same state as the entry family:

* every World-free tail computation of the stage modules (Server agreement routing, KEM provider, retention, reservation) is reused verbatim and its ProbComp coins are emitted as EnvEffects coins (`RegistrationWorldCoinCompiler.envCoin`);
* the Accept authentication leaf is `authEnv`, the extracted authentication controller under a copy of `RegistrationWorldAuthentication.callbacks` whose only World leaf, the transcript hash, is the EnvEffects `.hash` query;
* the Beacon frontend programs of Finish (prefix, first-record opening and installation) are already EnvEffects programs after `ArchivalWordWorldOnly.restrict`, and are emitted directly, without the World interpretation and without the native uniform-accounting mask;
* the Beacon-side agreement coins of Finish (World coins in the entry stage) are EnvEffects coins;
* an atom-entry miss draws a uniform 108-byte output through EnvEffects coins and remembers it in the entry table.

The record World coordinate of the entry state is read only through `worldOf`/`localWorld` and written only through `withWorld`/`eraseWorld`. The only place where the hidden/known mode enters is the kernel reference of the World installation requests (`route`, `slotOf`): in hidden mode an installation whose key-schedule entry comes from an atom Message uses the World-hidden slot of that Message instead of the concrete kernel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects Slot KernelRef)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (request key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet restrict)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

/-- Restricted environment computations: coins and World capabilities only (`PqxdhRecordLiftInterface.EnvEffects`, `C/PqxdhRecordLiftInterface.lean:95`). -/
abbrev Env (n : Nat) := OracleComp (EnvEffects n)

/-! ## Record World coordinate -/

/-- The constant placeholder held in the record World coordinate of the environment state (`PqxdhRecordLiftWorld.initial`, `C/PqxdhRecordLiftWorld.lean:46`). -/
def placeholder : PqxdhRecordLiftWorld.State n := PqxdhRecordLiftWorld.initial

/-- The record World coordinate of a Local World (`RegistrationServerRootCompiler.Local`, `C/RegistrationServerRootCompiler.lean:17`). -/
def localWorld (world : RegistrationServerRootCompiler.Local n) : PqxdhRecordLiftWorld.State n := world.world.1

/-- The record World coordinate of an entry state (`EntryCallbacksState.State.world`, `C/RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lean:24`). -/
def worldOf (e : State n mlSource KemSK P) : PqxdhRecordLiftWorld.State n := localWorld e.world

/-- Replace the record World coordinate of an entry state, keeping every other coordinate. -/
def withWorld (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) : State n mlSource KemSK P :=
  { e with world := { e.world with world := (w, e.world.world.2) } }

/-- Put the placeholder into the record World coordinate. -/
def eraseWorld (e : State n mlSource KemSK P) : State n mlSource KemSK P := withWorld e placeholder

/-! ## Coins -/

/-- ProbComp coins as EnvEffects coins (`RegistrationWorldCoinCompiler.envCoin`, `C/RegistrationWorldCoinCompiler.lean:24`). -/
noncomputable def coins {α : Type} (work : ProbComp α) : Env n α :=
  simulateQ RegistrationWorldCoinCompiler.envCoin work

/-- A World-free stateful ProbComp computation with its coins emitted as EnvEffects coins. -/
noncomputable def liftLocal {σ α : Type} (work : StateT σ ProbComp α) : StateT σ (Env n) α := fun before =>
  coins (work.run before)

/-! ## Presence leaf and driver lift -/

/-- Mirror of the executable presence leaf `EntryCallbacksMemo.receive` (`C/RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.lean:32`): refusals keep the state, hits and literals compute locally, and an atom miss draws a uniform 108-byte output through EnvEffects coins and remembers it in the entry table. -/
noncomputable def receive (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (State n mlSource KemSK P) (Env n)) := fun selected before =>
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) then
    match lookup source hmac before.entries (key selected.1 selected.2) with
    | some output => pure (true, remember (key selected.1 selected.2) output before)
    | none => (fun output => (true, remember (key selected.1 selected.2) output before)) <$>
        coins ($ᵗ Output)
  else pure (false, before)

/-- Mirror of the entry driver lift `EntryCallbacksMemo.handler` (`…EntryCallbacksMemo.lean:293`): presence through `receive`, every other driver query through the supplied interpreter. -/
noncomputable def handler (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (State n mlSource KemSK P) (Env n))) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (StateT (State n mlSource KemSK P) (Env n))
  | .inl selected => receive source hmac selected
  | .inr query => other query

/-- Mirror of `EntryCallbacksAccept.liftOld` (`…EntryCallbacksAccept.lean:58`): a tail-level agreement interpreter on the entry state through the tail lens. -/
noncomputable def liftOld (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n))) :
    QueryImpl Old (StateT (State n mlSource KemSK P) (Env n)) := fun query before =>
  (fun result => (result.1, leave tailLens before result.2)) <$> (old query).run (tail before)

/-! ## Accept -/

section Accept
variable {ι : Type} {base : OracleSpec ι}

/-- Mirror of the Server agreement interpreter `EntryCallbacksAccept.agreementTail` (`…EntryCallbacksAccept.lean:86`); it is World-free (request log, role-backend auxiliary, KEM provider), so it is reused verbatim with EnvEffects coins. -/
noncomputable def agreementServer (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)) := fun query =>
  liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation seed
    selected pairs publicKey challenge exposed query)

/-- Mirror of `RegistrationWorldAuthentication.callbacks` (`C/RegistrationWorldAuthentication.lean:29`): the transcript hash is the EnvEffects `.hash` capability, ML-DSA and Ed25519 verification are pure. -/
def authCallbacks (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) :
    QueryImpl RegistrationAuthenticationExecutor.Spec (Env n)
  | .hash request => do
      let digest ← (EnvEffects n).query (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))
      pure (.Some (RegistrationAuthenticationShared.digestArray digest))
  | .mldsa request => pure (RegistrationAuthenticationShared.verifyMldsa verify request)
  | .ed25519 request => pure (RegistrationAuthenticationShared.verifyEd25519 crypto request)

/-- World-external Init authentication: mirror of `RegistrationWorldAuthentication.program` (`C/RegistrationWorldAuthentication.lean:42`) with its only World leaf re-emitted as an EnvEffects query. -/
noncomputable def authEnv (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Env n (RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication)) :=
  simulateQ (authCallbacks crypto verify) (RegistrationAuthenticationExecutor.begin pin packet)

/-- Mirror of the Current side queries `EntryCallbacksAccept.side` (`…EntryCallbacksAccept.lean:129`): frontend view, parsed counter and the pure stored pin on the entry state, authentication through `authEnv` (the World is not touched locally), platform reservation with EnvEffects coins. -/
noncomputable def side (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary (StateT (State n mlSource KemSK P) (Env n))
  | .view => fun before => pure (⟨before.front.control, before.front.consumed⟩, before)
  | .tick => fun before => pure ((), { before with parsedAccepts := before.parsedAccepts + 1 })
  | .pin => fun before => pure (.ok (.Some before.front.pin), before)
  | .authenticate pin packet => fun before => (fun result => (result, before)) <$> authEnv crypto verify pin packet
  | .reserve => fun before => (fun result => (result.1, { before with platform := result.2 })) <$>
      coins (reserveRegistration.run before.platform)

/-- Mirror of `EntryCallbacksAccept.acceptHandler` (`…EntryCallbacksAccept.lean:158`): presence and agreement through the driver lift, retention by the actual replay-aware `EntryCallbacksState.retained`, side queries through `side`. -/
noncomputable def acceptHandler (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec (StateT (State n mlSource KemSK P) (Env n))
  | .inl (.inl query) => handler source hmac (liftOld old) query
  | .inl (.inr ready) => liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready)
  | .inr query => side crypto verify reserveRegistration query

/-- Mirror of the entry Accept callback `EntryCallbacksAccept.accept` (`…EntryCallbacksAccept.lean:173`): the unchanged root-reference Current client `RootReferenceCurrent.typedAccept` under `acceptHandler`. -/
noncomputable def accept (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (packet : registration.InitPacket) : StateT (State n mlSource KemSK P) (Env n) (RustM (Option Nat)) :=
  simulateQ (acceptHandler source hmac old crypto verify reserveRegistration)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

end Accept

/-! ## Kernel site -/

/-- The kernel reference handed to an installation request: a concrete kernel becomes the World-hidden slot when a slot is supplied. -/
def reroute (slot : Option (Slot n)) : KernelRef n → KernelRef n
  | .known kernel => match slot with
    | some chosen => .hidden chosen
    | none => .known kernel
  | .hidden chosen => .hidden chosen

/-- EnvEffects emission with the installation kernel references passed through `reroute`; every other request is emitted unchanged. -/
def route (slot : Option (Slot n)) : QueryImpl (EnvEffects n) (Env n)
  | .inr (.installServer keyId binding kernel) =>
      (EnvEffects n).query (.inr (.installServer keyId binding (reroute slot kernel)))
  | .inr (.installBeacon owner shell kernel) =>
      (EnvEffects n).query (.inr (.installBeacon owner shell (reroute slot kernel)))
  | query => (EnvEffects n).query query

/-- The atom Messages of a list of received keys, in order. -/
def atomMessages (keys : List Key) : List PqxdhCorrelatedExtractFamily.Message :=
  keys.filterMap fun received => match received.word with
    | .atom => some (message received)
    | .literal _ => none

/-- The World-hidden slot of a key-schedule reference: in hidden mode an atom key gets the position of its Message among the distinct atom Messages received so far (`inFlight` in arrival order, first occurrences only via `List.eraseDups`, so a repeated receipt of the same Message uses no further position), if that position is below the World size; literal keys and known mode get none. -/
def slotOf (hidden : Bool) (e : State n mlSource KemSK P) (reference : Key) : Option (Slot n) :=
  match hidden with
  | false => none
  | true => match reference.word with
    | .atom =>
        if bounded : (atomMessages e.inFlight.reverse).eraseDups.idxOf (message reference) < n then
          some ⟨(atomMessages e.inFlight.reverse).eraseDups.idxOf (message reference), bounded⟩
        else none
    | .literal _ => none

/-! ## Finish -/

section Finish
variable {ι : Type} {base : OracleSpec ι}

/-- Mirror of `EntryCallbacksFinish.runFrontend` (`…EntryCallbacksFinish.lean:47`): a World-only Beacon frontend program on the tail, owners from `beacons`, environment journal erased from the Local World, World calls emitted (through `route`) as EnvEffects queries; owners and journal are written back, the record World coordinate is kept. -/
noncomputable def runFrontend {Value : Type} (slot : Option (Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : Quiet work) : StateT (Tail n mlSource KemSK P) (Env n) Value := fun before =>
  (fun result => (result.1.1, { before with
      beacons := result.1.2
      world := RegistrationWorldAgreementCompiler.join result.2 (localWorld before.world) })) <$>
    simulateQ (route slot) (restrict ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world))
      (quiet _ _))

/-- Mirror of `EntryCallbacksFinish.choiceTail` (`…EntryCallbacksFinish.lean:56`). -/
noncomputable def choiceTail (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    StateT (Tail n mlSource KemSK P) (Env n) (Prepared mlSource) :=
  match reply with
  | .fail error => Prepared.finished <$>
      runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.fail error : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .div => Prepared.finished <$>
      runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.div : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Err (.Rejected _)) => Prepared.finished <$>
      runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _)
  | .ok (.Err (.Aborted _)) => Prepared.finished <$>
      runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Ok authenticated) => pure (.authenticated owner oneTime authenticated)

/-- Mirror of `EntryCallbacksFinish.activeTail` (`…EntryCallbacksFinish.lean:72`): InitSent is moved to Aborted, then the mandatory response authentication runs. -/
noncomputable def activeTail (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    StateT (Tail n mlSource KemSK P) (Env n) (Prepared mlSource) := do
  let reply ← runFrontend none
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)
  choiceTail index owner oneTime reply

/-- Mirror of `EntryCallbacksFinish.prepareTail` (`…EntryCallbacksFinish.lean:81`): owner lookup, InitSent phase check and the active prefix. -/
noncomputable def prepareTail (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (Tail n mlSource KemSK P) (Env n) (Prepared mlSource) := do
  let current ← get
  match current.beacons[index]? with
  | none => pure (.finished (.ok none))
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.finished (.fail error))
      | .div => pure (.finished .div)
      | .ok aborted => activeTail setup index owner oneTime pending aborted packet
    | _ => pure (.finished (.ok none))

/-- Mirror of `EntryCallbacksFinish.postTail` (`…EntryCallbacksFinish.lean:199`): the entry-fed first-record opening, settlement and installation continuation, with the installation kernel passed through `route slot`. -/
noncomputable def postTail (slot : Option (Slot n)) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option Output) :
    StateT (Tail n mlSource KemSK P) (Env n) (RustM (Option Pqxdh.Bytes)) :=
  runFrontend slot (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter setup wire index owner ready output)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_quiet setup wire index owner ready output)

/-- Mirror of `EntryCallbacksFinish.kernelBeacon` (`…EntryCallbacksFinish.lean:715`): owner-local classical primitives sample with EnvEffects coins (World coins in the entry stage); the ordinary KEM pool and encapsulation queries use the same early-provider routing (encapsulation through the provider iff `exposed`, otherwise literal encapsulation) with EnvEffects coins; the root primitive is unreachable on driver runs. -/
noncomputable def kernelBeacon (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) (StateT (Tail n mlSource KemSK P) (Env n))
  | .inl (.inl query) => StateT.lift (coins (Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩))
  | .inl (.inr (.inr key)) => if exposed then liftLocal (fun before => (fun result => (result.1, { before with provider := result.2 })) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inr key))).run before.provider)
    else StateT.lift (coins (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)))
  | .inl (.inr query) => liftLocal (fun before => (fun result => (result.1, { before with provider := result.2 })) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr query)).run before.provider)
  | .inr _ => pure .None

/-- Mirror of the Beacon agreement interpreter `EntryCallbacksFinish.agreementTail` (`…EntryCallbacksFinish.lean:734`): the World request log, then the Beacon Word primitive routing `kernelBeacon`. -/
noncomputable def agreementBeacon (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)) := fun query before =>
  (simulateQ (kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run
      { before with world := { before.world with requests :=
        before.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }

/-- The installation slot of a completed Beacon reference (the slot choice `hide` at `ready.reference`); none on every incomplete path. -/
def readySlot (hide : State n mlSource KemSK P → Key → Option (Slot n)) (e : State n mlSource KemSK P) :
    RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) → Option (Slot n)
  | .ok (some ready) => hide e ready.reference
  | _ => none

/-- Mirror of `EntryCallbacksFinish.finishHandler` (`…EntryCallbacksFinish.lean:222`): the prefix on the tail, presence through `receive`, agreement through the supplied tail interpreter, and the post fed by the entry table with the installation slot `hide` chooses for the completed reference. -/
noncomputable def finishHandler (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (State n mlSource KemSK P) (Env n))
  | .inl () => fun before => (fun result => (result.1, leave tailLens before result.2)) <$>
      (prepareTail setup index packet).run (tail before)
  | .inr (owner, oneTime, .inl query) => handler setup.source hmac (liftOld (old owner oneTime)) query
  | .inr (owner, _, .inr ready) => fun before => (fun result => (result.1, leave tailLens before result.2)) <$>
      (postTail (readySlot hide before ready) setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready)).run
        (tail before)

/-- Mirror of the entry Finish callback `EntryCallbacksFinish.finish` (`…EntryCallbacksFinish.lean:238`): the unchanged root-reference Finish client `RootReferenceBeaconFinish.client` under `finishHandler`. -/
noncomputable def finish (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (State n mlSource KemSK P) (Env n) (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (finishHandler hide hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

end Finish

/-! ## Definitional facts -/

theorem worldOf_withWorld (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) : worldOf (withWorld e w) = w := rfl

theorem withWorld_worldOf (e : State n mlSource KemSK P) : withWorld e (worldOf e) = e := rfl

theorem worldOf_eraseWorld (e : State n mlSource KemSK P) : worldOf (eraseWorld e) = placeholder := rfl

/-- Known mode never hides a kernel. -/
theorem slotOf_known (e : State n mlSource KemSK P) (reference : Key) : slotOf false e reference = none := rfl

/-- Without a slot the installation emission is the plain EnvEffects query. -/
theorem reroute_none (kernel : KernelRef n) : reroute none kernel = kernel := by
  cases kernel <;> rfl

theorem authEnv_unfold (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    authEnv (n := n) crypto verify pin packet =
      simulateQ (authCallbacks crypto verify) (RegistrationAuthenticationExecutor.begin pin packet) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.placeholder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.placeholder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.withWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.withWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.eraseWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.eraseWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.atomMessages' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.atomMessages

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldOf_withWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldOf_withWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.withWorld_worldOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.withWorld_worldOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldOf_eraseWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldOf_eraseWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv_unfold
