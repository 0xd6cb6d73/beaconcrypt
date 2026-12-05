-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity
/-! World-external archival interpreter, environment step and World clients (route A', item A'1).

The archival later-disclosure middle hop compares the uniform-entry archival experiment, whose callback family `LaterDisclosureEntryCallbacks.family` keeps the record World inside its state, with a World client in which the registration callbacks are an environment of the gated native entropy program and reach the shared record World only through `PqxdhRecordLiftInterface.EnvEffects`. This module defines that environment and the World clients.

* `family` is the World-external callback family on the entry state `EntryCallbacksState.State`, dispatched exactly like `EntryCallbacks.family` (raw Init parse with refusal, Build application conversion, Finish response parse, reply projections); its Accept, Finish, Build and quiet callbacks are the World-external leaves of `WorldInterpreterLeaves`, `WorldInterpreterBuild` and `WorldInterpreterQuiet`. `templateService` is the ordinal-indexed template service over it with the zero-root Get shadow of `EntryCallbacksBoundary`, exactly as `EntryCallbacks.service`.
* `stackA`, `serviceA` and `buildA` are these on the environment state `LaterDisclosureEnvironment.EA`, acting on its entry coordinate; `annotatedA` is the template annotation `ArchivalIndexedTemplate.annotated` of one low query (Get before, the indexed low query at the parsed-Accept ordinal, Get after, capture of `fields`/`ephemeral` of the zero-root renderings), with the archive kept in `EA.archive`; `stepA` lowers a native environment command to its low query exactly as the Codex first program does (`PublicAdapterLedgerCompile.lower`) and annotates it; `envA` is the environment.
* `startW` is the World-client startup: the startup construction and Server ML-DSA generation coins through `coinLift`, the private Server installation `.inl created`, and the pure stored pin; the returned initial state carries the placeholder record World.
* `workWith hidden … t` is the World client of the skeleton's `MiddleHyp`: startup, the KEM challenge preparation through `coinLift`, then `LaterDisclosureGatedProgram.program` with `envA`, the platform reservation `reserveA`, the Codex first program's ledger codec and Server key identifier, the startup state `startA` and the post continuation `continuationA`. `work` is the hidden variant and `knownWork` the known one.

The record World coordinate of the entry state is held at `placeholder` (`Placed`) and is read only through `worldOf`/`localWorld` and written only through `withWorld`/`eraseWorld`. The hidden and known clients differ only in the kernel reference of World installations whose 108-byte entry belongs to an atom Message (`kernel_site`): `slotOf true` gives that Message's World slot, `slotOf false` none. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec Slot coinLift)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)

/-! ## Environment state -/

/-- The route-A' environment state (`LaterDisclosureEnvironment.EA`, A-FA-15): entry state, archive, construction record, startup client. -/
abbrev EA (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.EA n mlSource KemSK P

/-- Environment computations on a state `S` (`RegistrationNativeEntropyInterface.Environment.step`, `C/RegistrationNativeEntropyInterface.lean:19`). -/
abbrev EnvM (n : Nat) (S : Type) := StateT S (OracleComp (EnvEffects n))

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- The environment state is placed: its record World coordinate is the placeholder. -/
def Placed (a : EA n mlSource KemSK P) : Prop := worldOf a.entry = placeholder

/-- The Beacon owner table of an entry state is aligned with the owner list of a record World: same length, and every owner records its own index as World owner (`RegistrationNativeBeaconFrontend.appendBorn`, `C/RegistrationNativeBeaconFrontend.lean:92`). -/
def OwnersAligned (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) : Prop :=
  e.beacons.length = w.owners.length ∧ ∀ (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource),
    e.beacons[index]? = some owner → owner.worldOwner = index

/-- An entry-state program run on the entry coordinate of the environment state; archive, construction record and startup client are untouched. -/
def zoom {α : Type} (work : StateT (State n mlSource KemSK P) (Env n) α) : EnvM n (EA n mlSource KemSK P) α := fun a =>
  (fun result => (result.1, { a with entry := result.2 })) <$> work.run a.entry

/-! ## World-neutral state requests -/

/-- World-neutral state requests: read the entry state with the record World erased, or write an entry state while keeping the current record World. -/
inductive Neutral (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  | read
  | write (e : State n mlSource KemSK P)

/-- Replies of the World-neutral state requests. -/
abbrev NeutralSpec : OracleSpec (Neutral n mlSource KemSK P)
  | .read => State n mlSource KemSK P
  | .write _ => Unit

/-- World-neutral state requests next to an arbitrary callback leaf spec (the leaf specs of contract C-W). -/
abbrev NSpec {κ : Type} (Leaf : OracleSpec κ) := NeutralSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) + Leaf

/-- Interpretation of the World-neutral requests on an entry state next to a leaf handler: a read returns the World-erased state, a write keeps the current record World. -/
def embedN {κ : Type} {Leaf : OracleSpec κ} {m : Type → Type} [Monad m]
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) m)) :
    QueryImpl (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf) (StateT (State n mlSource KemSK P) m)
  | .inl .read => fun s => pure (eraseWorld s, s)
  | .inl (.write e) => fun s => pure ((), withWorld e (worldOf s))
  | .inr query => leaf query

/-- The World-neutral requests together with the leaf queries satisfying `recordFree` (no Current record send). -/
def NeutralQuery {κ : Type} {Leaf : OracleSpec κ} (recordFree : Leaf.Domain → Prop) :
    (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) Leaf).Domain → Prop
  | .inl _ => True
  | .inr query => recordFree query

/-- Get/put laws of an interpreter of the World-neutral requests on a state `S` with an entry-state lens `lens`, update `update` and normalization `norm`: a read returns the World-erased lens, a write updates the lens keeping its record World, and `lens`/`update` form a lens. -/
structure GetPutLaws {S : Type} {m : Type → Type} [Monad m]
    (impl : QueryImpl (NeutralSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)) (StateT S m))
    (lens : S → State n mlSource KemSK P) (update : S → State n mlSource KemSK P → S) (norm : S → S) : Prop where
  read : ∀ s, (impl .read).run s = pure (eraseWorld (lens s), norm s)
  write : ∀ e s, (impl (.write e)).run s = pure ((), norm (update s (withWorld e (worldOf (lens s)))))
  lens_update : ∀ s e, lens (update s e) = e
  update_lens : ∀ s, update s (lens s) = s

/-! ## World-external family and service -/

section Family
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "quietOf" => quiet setup checks representation created selected pairs publicKey challenge writer

/-- Mirror of `EntryCallbacks.family` (`C/RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.lean:149`): the same raw dispatch, with the World-external Accept (`WorldInterpreterLeaves.accept` with the Server agreement `agreementServer`, the Current ML-DSA verifier and the platform registration reservation), Build (`WorldInterpreterBuild.build` with the slot choice `hide`), Finish (`WorldInterpreterLeaves.finish` with the Beacon agreement `agreementBeacon` at the canonical concrete wire) and quiet callbacks (`WorldInterpreterQuiet.quiet`). The native uniform-accounting mask is World-internal and is not applied. -/
noncomputable def family (hide : State n mlSource KemSK P → Key → Option (Slot n)) (exposed : Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (StateT (State n mlSource KemSK P) (Env n))
  | .inl (.inl coin) => quietOf (.inl (.inl coin)) trivial
  | .inl (.inr (.create edPin mlPin keyId)) => quietOf (.inl (.inr (.create edPin mlPin keyId))) trivial
  | .inl (.inr (.bundle owner)) => quietOf (.inl (.inr (.bundle owner))) trivial
  | .inl (.inr (.accept raw)) =>
      match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none => pure none
      | some packet => RegistrationNativeRawAdapter.resultOption <$>
          accept setup.source setup.hmac
            (agreementServer setup checks representation created.seed selected pairs publicKey challenge exposed)
            setup.source.crypto mlSource.verify reserveRegistration packet
  | .inl (.inr (.build session payload)) =>
      (fun result => RegistrationNativeRawAdapter.responseOption
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
        build hide setup credential view failure allocation erased reservePeer helper writer setup.hmac session
          (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))
  | .inl (.inr (.finish owner raw)) => RegistrationNativeRawAdapter.resultOption <$>
      finish hide setup.hmac (agreementBeacon setup selected pairs publicKey challenge exposed) setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
  | .inl (.inr (.hmac key message)) => quietOf (.inl (.inr (.hmac key message))) trivial
  | .inl (.inr (.hash bytes)) => quietOf (.inl (.inr (.hash bytes))) trivial
  | .inl (.inr (.serverSend keyId plaintext)) => quietOf (.inl (.inr (.serverSend keyId plaintext))) trivial
  | .inl (.inr (.serverRaw raw)) => quietOf (.inl (.inr (.serverRaw raw))) trivial
  | .inl (.inr (.beaconSend owner plaintext)) => quietOf (.inl (.inr (.beaconSend owner plaintext))) trivial
  | .inl (.inr (.beaconRaw owner raw)) => quietOf (.inl (.inr (.beaconRaw owner raw))) trivial
  | .inr (.serverSend keyId bytes oversized) => quietOf (.inr (.serverSend keyId bytes oversized)) trivial
  | .inr (.beaconSend owner bytes oversized) => quietOf (.inr (.beaconSend owner bytes oversized)) trivial

/-- Mirror of `EntryCallbacks.post` (`…EntryCallbacks.lean:177`): post coins and public hash as EnvEffects queries, public HMAC pure. -/
noncomputable def post : QueryImpl RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post
    (StateT (State n mlSource KemSK P) (Env n))
  | .inl coin => quietOf (.inl (.inl coin)) trivial
  | .inr (.hmac key message) => quietOf (.inl (.inr (.hmac key message))) trivial
  | .inr (.hash bytes) => quietOf (.inl (.inr (.hash bytes))) trivial

/-- Mirror of `EntryCallbacks.lowPost` (`…EntryCallbacks.lean:184`): indexed low callbacks in the mode selected by the Accept ordinal (`ArchivalIndexedFamily.exposed`), post queries through `post`. -/
noncomputable def lowPost (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT (State n mlSource KemSK P) (Env n))
  | .inl (ordinal, query) => family setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper hide
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, query))) query
  | .inr query => post setup checks representation created selected pairs publicKey challenge writer query

/-- Mirror of `EntryCallbacks.service` (`…EntryCallbacks.lean:194`): `lowPost` with the template Get answered by the zero-root rendering (`EntryCallbacksBoundary.shadow`). -/
noncomputable def templateService (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (State n mlSource KemSK P) (Env n)) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow
    (lowPost setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
      reserveRegistration reservePeer erased helper hide selectedAccept)

/-- The World-external low callback family on the environment state (route A' `stackA`): `family` at the slot choice `slotOf hidden`, on the entry coordinate. -/
noncomputable def stackA (hidden : Bool) (exposed : Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (EnvM n (EA n mlSource KemSK P)) := fun query =>
  zoom (family setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
    reserveRegistration reservePeer erased helper (slotOf hidden) exposed query)

/-- The World-external Build callback on the environment state (route A' `buildA`): `WorldInterpreterBuild.build` at the slot choice `slotOf hidden`, on the entry coordinate. -/
noncomputable def buildA (hidden : Bool) (handle : Nat) (application : Option (Slice U8)) :
    EnvM n (EA n mlSource KemSK P) (RustM (Option (U64 × alloc.vec.Vec U8))) :=
  zoom (build (slotOf hidden) setup credential view failure allocation erased reservePeer helper writer setup.hmac handle application)

end Family

/-! ## Environment step -/

section Step
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The ordinal-indexed template service on the environment state (route A' `serviceA`): `templateService` at the actual construction record of the state, the prepared KEM challenge data and the slot choice `slotOf hidden`, on the entry coordinate. -/
noncomputable def serviceA (hidden : Bool) (selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (EnvM n (EA n mlSource KemSK P)) := fun query a =>
  zoom (templateService setup checks representation a.created selected prepared.pairs prepared.publicKey prepared.challenge writer credential view
    failure allocation reserveRegistration reservePeer erased helper (slotOf hidden) selectedAccept query) a

/-- Mirror of the template annotation `ArchivalIndexedTemplate.annotated` (`C/RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.lean:25`) for one low query on the environment state: the before-boundary entry state supplies the parsed-Accept ordinal, the indexed low query runs through `serviceA`, and the captured fields of the before and after zero-root renderings and the after ephemeral are appended to `EA.archive`. -/
noncomputable def annotatedA (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (EnvM n (EA n mlSource KemSK P)) := fun query => do
  let before ← (·.entry) <$> get
  let reply ← serviceA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
    helper hidden selected prepared selectedAccept (.inl (before.parsedAccepts, query))
  let after ← (·.entry) <$> get
  modify fun a => { a with archive := a.archive ++ fields a.created (native zeroRoots before) ++
    (fields a.created (native zeroRoots after) ++ ephemeral (native zeroRoots after)) }
  pure reply

/-- The environment step (memo section 2 `stepA`): a native environment command is lowered to its low query exactly as the Codex first program lowers it (`PublicAdapterLedgerCompile.lower`, `C/RegistrationNativePlatformPublicAdapterLedgerCompile.lean:18`; oversized byte strings are refused before any callback) and then annotated by `annotatedA`. -/
noncomputable def stepA (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT (EA n mlSource KemSK P) (OracleComp (EnvEffects n))) := fun command =>
  simulateQ (annotatedA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper hidden selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))

/-- The route-A' environment (memo section 2 `envA`, `RegistrationNativeEntropyInterface.Environment`, `C/RegistrationNativeEntropyInterface.lean:19`). -/
noncomputable def envA (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (startA : ProbComp (Option (PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize) × EA n mlSource KemSK P))) :
    RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P) :=
  ⟨startA, stepA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
    hidden selectedAccept selected prepared⟩

end Step

/-! ## World clients -/

/-- The startup Server frontend state with its record World coordinate replaced by the placeholder. -/
def placeServer (server : RegistrationServerFrontendCompiler.State n) : RegistrationServerFrontendCompiler.State n :=
  { server with world := { server.world with world := (placeholder, server.world.world.2) } }

/-- World-client startup: mirror of `RegistrationNativeExperiment.start` (`C/RegistrationNativeExperiment.lean:155`). The construction and Server ML-DSA generation coins go through `coinLift`; the private Server installation is the World request `.inl created` (the World side of `RegistrationWorldServerFrontend.start`, `C/RegistrationWorldServerFrontend.lean:41`, i.e. `PqxdhRecordLiftWorld.initializeServer`, `C/PqxdhRecordLiftWorld.lean:77`); the pure stored pin and the Server frontend state are computed locally (`RegistrationWorldServerFrontend.start` on the placeholder World) and the returned state carries the placeholder record World. There is no pin fingerprint hash and no Beacon ML-DSA generation (dc5). -/
noncomputable def startW (setup : PqxdhServerAuthExperiment.Setup base KemSK) (mlSource : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) :
    OracleComp (WorldSpec n) (Option (RegistrationNativeExperiment.Initial n KemSK mlSource)) := do
  let construction : ProbComp (Option (PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) × Unit) :=
    (PqxdhLiveServerConstruction.construct setup.joint ensureInit identityIndex serverKeyId none).run ()
  let constructed ← simulateQ coinLift construction
  match constructed.1 with
  | none => pure none
  | some created =>
    let generation : ProbComp (Option (RegistrationNativeMldsa.Credential mlSource)) := RegistrationNativeMldsa.generate mlSource
    let generated ← simulateQ coinLift generation
    match generated with
    | none => pure none
    | some credential =>
      let _ ← ((WorldSpec n).query (.inl created) : OracleComp (WorldSpec n) Unit)
      let startup : ProbComp (RustM (core.option.Option (RegistrationWorldServerFrontend.State n RegistrationServerRoleBackend.State)) ×
          PqxdhRecordLiftWorld.State n) :=
        (RegistrationWorldServerFrontend.start created credential.publicKey RegistrationServerRoleBackend.empty).run placeholder
      let initialized ← simulateQ coinLift startup
      match initialized.1 with
      | .ok (.Some started) => pure (some ⟨created, credential,
          ⟨placeServer (RegistrationServerFrontendCompiler.erase started), [], PqxdhLiveKemBirth.empty, 0⟩⟩)
      | _ => pure none

section Clients
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {R Error Value Out : Type} {source : RegistrationNativeMldsa.Source}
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

/-- The configured environment at a startup record and prepared KEM challenge data, at the configuration's Codex ambient parameters (`LaterDisclosureEntryFactor.family`, the platform writer, helper and allocation of the concrete source). -/
noncomputable def envOf (hidden : Bool) (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    RegistrationNativeEntropyInterface.Environment n (EA n source KemSK P) :=
  envA setup checks configuration.agreement.representation
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
    configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) hidden selectedAccept selected prepared (pure none)

/-- The World client of the skeleton's middle hop (memo section 2 `work`, with the hidden/known mode as a parameter): World-client startup, KEM challenge preparation through `coinLift`, then the post-extended gated native program `LaterDisclosureGatedProgram.program` with `envOf`, the platform reservation `LaterDisclosureEnvironment.reserveA`, the ledger codec and Server key identifier of the Codex first program (`ArchivalRootKemSelection.firstProgram`), the compiled public first phase, the startup state `LaterDisclosureEnvironment.startA` and the post continuation `LaterDisclosureEnvironment.continuationA`. -/
noncomputable def workWith (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome (EA n source KemSK P) (Value × Out)) := do
  let started ← startW (n := n) (KemSK := KemSK) setup source ensureInit identityIndex serverKeyId
  match started with
  | none => pure none
  | some initial =>
    let prepared ← simulateQ coinLift (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
      (envOf configuration hidden initial target.1.val target.2.val prepared)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))

/-- The skeleton's World client: atom-Message kernels World-hidden. -/
noncomputable def work (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome (EA n source KemSK P) (Value × Out)) :=
  workWith configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target

/-- The known World client: every kernel concrete. -/
noncomputable def knownWork (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome (EA n source KemSK P) (Value × Out)) :=
  workWith configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem workWith_unfold (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    workWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target =
      (do
        let started ← startW (n := n) (KemSK := KemSK) setup source ensureInit identityIndex serverKeyId
        match started with
        | none => pure none
        | some initial =>
          let prepared ← simulateQ coinLift
            (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
          RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
            (envOf configuration hidden initial target.1.val target.2.val prepared)
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
            setup.source.crypto
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
            initial.public.serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
            initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))) := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem work_unfold (target : Fin budget.accept × Fin budget.capacity) :
    work (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target =
      workWith configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
theorem knownWork_unfold (target : Fin budget.accept × Fin budget.capacity) :
    knownWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target =
      workWith configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target := rfl

end Clients

/-! ## Unfolding lemmas -/

theorem embedN_read {κ : Type} {Leaf : OracleSpec κ} {m : Type → Type} [Monad m]
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) m)) (s : State n mlSource KemSK P) :
    (embedN leaf (.inl .read)).run s = pure (eraseWorld s, s) := rfl

theorem embedN_write {κ : Type} {Leaf : OracleSpec κ} {m : Type → Type} [Monad m]
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) m)) (e s : State n mlSource KemSK P) :
    (embedN leaf (.inl (.write e))).run s = pure ((), withWorld e (worldOf s)) := rfl

/-- The World-neutral requests of `embedN` satisfy the get/put laws on the entry state. -/
theorem embedN_laws {κ : Type} {Leaf : OracleSpec κ} {m : Type → Type} [Monad m]
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) m)) :
    GetPutLaws (fun query => embedN leaf (.inl query)) id (fun _ e => e) id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The World-neutral requests of `embedN` zoomed onto the environment state satisfy the get/put laws with the entry lens. -/
theorem zoom_laws {κ : Type} {Leaf : OracleSpec κ} (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n))) :
    GetPutLaws (S := EA n mlSource KemSK P) (fun query => zoom (embedN leaf (.inl query))) (·.entry) (fun a e => { a with entry := e }) id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The startup environment state is placed (`LaterDisclosureEnvironment.startA_placed`). -/
theorem startA_placed (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    Placed (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) := rfl

/-- Kernel site: the known World client never hides a kernel, so `stackA false`, `buildA false` and `serviceA false` are `family`, `build` and `service` at the empty slot choice; the hidden client differs from it only through `slotOf true`, which is consumed exactly at the Build completion choice (`WorldInterpreterBuild.choiceOf`) and the Finish installation emission (`WorldInterpreterLeaves.route` via `readySlot`). -/
theorem kernel_site : (slotOf (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) false) = fun _ _ => none := rfl

/-- Without a slot the installation emission is the plain EnvEffects query. -/
theorem route_none (query : (EnvEffects n).Domain) : route none query = (EnvEffects n).query query := by
  rcases query with coin | capability
  · rfl
  · cases capability with
    | installServer keyId binding kernel => cases kernel <;> rfl
    | installBeacon owner shell kernel => cases kernel <;> rfl
    | _ => rfl

section StepLemmas
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

theorem stepA_unfold (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvQuery) :
    stepA (n := n) (mlSource := mlSource) setup checks representation writer credential view failure allocation reserveRegistration
        reservePeer erased helper hidden selectedAccept selected prepared command =
      simulateQ (fun query => do
          let before ← (·.entry) <$> get
          let reply ← serviceA setup checks representation writer credential view failure allocation reserveRegistration reservePeer
            erased helper hidden selected prepared selectedAccept (.inl (before.parsedAccepts, query))
          let after ← (·.entry) <$> get
          modify fun a => { a with archive := a.archive ++ fields a.created (native zeroRoots before) ++
            (fields a.created (native zeroRoots after) ++ ephemeral (native zeroRoots after)) }
          pure reply)
        (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) := rfl

theorem envA_step (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (startA : ProbComp (Option (PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize) × EA n mlSource KemSK P))) :
    (envA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper hidden
      selectedAccept selected prepared startA).step =
      stepA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper hidden
        selectedAccept selected prepared := rfl

end StepLemmas

/-! ## Value guards

The World-external family reaches the record World only through EnvEffects queries: it reaches none of the World interpreters (`PqxdhRecordLiftWorld.effects`, `handler`, `capability`, `primitives`, the Server-completion and World-completion capability interpreters, the World authentication `RegistrationWorldAuthentication.begin`, the entry stages' World leaves `worldTail`, `worldCore` and `authenticate`, the World-internal seal `SourceSeal.sealing`), not the native uniform mask, not the entry oracle, and no root restoration or root-valued memo. -/

#guard_full_output_values family excludes [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.handler, PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.primitives, RegistrationWorldAuthentication.begin, RegistrationNativeKemWorldUniform.mask, RegistrationNativePlatformServerCompletion.capability, RegistrationWorldServerCompletion.capability, RegistrationNativePlatformSourceSeal.sealing, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.worldCore, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native]
#guard_full_output_values family includes [authEnv, accept, finish, build, quiet, adHashEnv, receive, route, choiceOf, RegistrationNativePlatformServerRestrictedService.branch, RegistrationWorldCoinCompiler.envCoin, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, RegistrationNativeWire.readInit, RegistrationNativeWire.readResponse, RegistrationNativeRawAdapter.application]
#guard_full_output_values stackA includes [family, slotOf, zoom]
#guard_full_output_values stepA excludes [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.handler, RegistrationWorldAuthentication.begin, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec]
#guard_full_output_values stepA includes [serviceA, annotatedA, templateService, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow, RegistrationNativePlatformPublicAdapterArchivalKemFields.fields, RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral]
#guard_full_output_values startW excludes [PqxdhRecordLiftWorld.effects, RegistrationNativeServerPinRecompute.nativeHash]
#guard_full_output_values startW includes [PqxdhRecordLiftInterface.coinLift, RegistrationWorldServerFrontend.start, placeholder, placeServer, RegistrationNativeMldsa.generate]
#guard_full_output_values work includes [workWith, startW, envOf, envA, stepA, RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program, RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA, RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA, RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA, RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EnvM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EnvM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.OwnersAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.OwnersAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NeutralSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NeutralSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NeutralQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NeutralQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.GetPutLaws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.GetPutLaws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.lowPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.lowPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.templateService' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.templateService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stackA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stackA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.buildA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.buildA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.serviceA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.serviceA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.placeServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.placeServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.knownWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.knownWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.knownWork_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.knownWork_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startA_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startA_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernel_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernel_site

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA_step
