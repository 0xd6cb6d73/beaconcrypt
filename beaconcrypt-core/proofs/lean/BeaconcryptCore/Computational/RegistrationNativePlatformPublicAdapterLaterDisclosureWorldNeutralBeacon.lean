-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeaconFrame
import BeaconcryptCore.Computational.RegistrationNativeBeaconEnvCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleEnvMetricView
/-! World-neutral normal forms and commutation of the Beacon callbacks, the template reads and the post queries of the archival route A' (A-FA-16f).

The two callback families of the later-disclosure middle hop, the uniform-entry family `LaterDisclosureEntryCallbacks.family` (Codex side) and its World-external mirror `LaterDisclosureWorldInterpreter.family` (World client), run the same callback programs under different leaf handlers (contract C-W). A-FA-16e covered the Server-side and literal callbacks; this module covers the rest.

Beacon creation and Init bundle. Both are quiet callbacks that run a whole Beacon frontend program (`RegistrationNativeBeaconFrontend.create`, `RegistrationNativePlatformGenericBundle.program`) in the Beacon frontend wrapper `coreBlock`. Both programs never read the record-request journal (`create_journal`, `bundle_journal`, from the existing stability lemmas `RegistrationNativeBeaconEnvCreate.create_stable` and `RegistrationNativePlatformBundleEnvMetricView.program`), so `WorldNeutralBeaconFrame.block_step` turns the leaf obligations of A-FA-16b (`trusted_step`, `bundle_step`) into the obligation `WorldCommuteLocal.Step` for the whole wrapper; `create_query_step` and `bundle_query_step` add the raw pin parsing and the reply projection. The World-client wrappers are World-neutral (`create_neutral`, `bundle_neutral`, `create_normal`, `bundle_normal`). The Codex wrapper applies the native uniform-accounting mask to the record World and is therefore related to the World client only up to the analysis view, which the Step obligation absorbs.

Finish. The Finish callback has no whole-state access outside its leaf handlers (the owner lookup and the Beacon frontend runs are leaves of `RootReferenceBeaconFinish.client`, handled by A-FA-16c), so its client is its own normal form (`finish_neutral`, `finish_normal`); its commutation is A-FA-16c's `finishCallback_step`, lifted to the low query by `finish_query_step`.

Environment commands. `env_record_free`: every native environment command is lowered (`PublicAdapterLedgerCompile.lower`) to a program whose low queries are create, bundle, accept, build, finish or public HMAC, so the record-send stubs of the World-client family are never reached from an environment step (A-FA-16 Deviation 6). `env_query_step` gives the Step obligation for each of these low queries; with A-FA-16e's `server_step` (coin and hash) every low query an environment step or a bypass query issues to the family is covered, apart from the record sends that the World answers directly (A-FA-16g).

Template reads and post queries. The archival template reads the entry state only through its Get oracle, answered by the zero-root rendering (`EntryCallbacksBoundary.shadow`). The captured fields, the Server ephemeral and the parsed-Accept counter do not depend on the record World (`fields_world`, `ephemeral_world`, `parsedAccepts_world`, `view_world`), so the whole template program may answer Get from the World-erased state, i.e. through the World-neutral read `.read` of `WorldInterpreter.embedN` (`program_neutral`, `readGet_embed`). The post queries (coin, public HMAC, hash) are single quiet leaves (`post_query_step`).

No probability bound, cryptographic assumption or execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env withWorld eraseWorld embedN NSpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (Step codexLocal codexLocal_run quietPure_step
  trusted_step bundle_step quiet_coin_step quiet_hmac_step quiet_hash_step finishCallback_step)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild (step_map build_query_step)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer (WSpec liftW liftN Neutralizes literal_neutral
  LowSpec accept_query_step hmac_query_step coin_query_step hash_query_step)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Record World independence of the template observations -/

/-- The captured classical owner fields of the zero-root rendering do not depend on the record World coordinate (`ArchivalKemFields.fields` reads only the construction record and the Beacon owners). -/
theorem fields_world (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created (native zeroRoots (withWorld e w)) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created (native zeroRoots e) := rfl

/-- The captured Server ephemeral of the zero-root rendering does not depend on the record World coordinate (`ArchivalCapture.ephemeral` reads only the role-backend auxiliary). -/
theorem ephemeral_world (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (native zeroRoots (withWorld e w)) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (native zeroRoots e) := rfl

/-- The parsed-Accept counter does not depend on the record World coordinate. -/
theorem parsedAccepts_world (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) :
    (withWorld e w).parsedAccepts = e.parsedAccepts := rfl

/-- The whole template observation of the entry state (`EntryCallbacksBoundary.view`: parsed-Accept counter, captured fields and Server ephemeral of the zero-root rendering) does not depend on the record World coordinate. -/
theorem view_world (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (e : State n mlSource KemSK P) (w : PqxdhRecordLiftWorld.State n) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.view created (withWorld e w) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.view created e := rfl

/-! ## Template reads through the World-neutral read -/

/-- The template Get answered from the World-erased entry state (zero-root rendering of `WorldInterpreter.eraseWorld`). -/
def readGet {m : Type → Type} [Monad m] :
    StateT (State n mlSource KemSK P) m (RegistrationNativeKemServerState.State n mlSource) :=
  fun before => pure (native zeroRoots (eraseWorld before), before)

/-- `readGet` is the zero-root rendering of the World-neutral read `.read` of `WorldInterpreter.embedN`, for every leaf handler. -/
theorem readGet_embed {κ : Type} {Leaf : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m]
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) m)) :
    (readGet : StateT (State n mlSource KemSK P) m (RegistrationNativeKemServerState.State n mlSource)) =
      native zeroRoots <$> embedN (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) leaf (.inl .read) := by
  funext before
  change (readGet : StateT (State n mlSource KemSK P) m _).run before =
    (native zeroRoots <$> embedN (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) leaf (.inl .read)).run before
  rw [StateT.run_map]
  show (pure (native zeroRoots (eraseWorld before), before) : m _) = _ <$> (pure (eraseWorld before, before) : m _)
  rw [map_pure]

/-- The whole archival template program (per-query annotations with their two Gets, terminal read, reveal and post queries) under the zero-root Get shadow of any low/post handler is the same program with Get answered from the World-erased entry state: the template reads are World-neutral. -/
theorem program_neutral {m : Type → Type} [Monad m] [LawfulMonad m] {Value : Type}
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (other : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT (State n mlSource KemSK P) m))
    (initial : RegistrationNativeKemServerState.State n mlSource)
    (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (low : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value)
    (after : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Bool) :
    simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow other)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past low after) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.withGet other readGet)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past low after) := by
  refine RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.get_projection created other _ _ ?_ initial past
    low after
  funext before
  change (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered zeroRoots).run before =
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project created <$>
      (readGet : StateT (State n mlSource KemSK P) m _)).run before
  rw [StateT.run_map, StateT.run_map]
  show _ <$> (pure (native zeroRoots before, before) : m _) = _ <$> (pure (native zeroRoots (eraseWorld before), before) : m _)
  rw [map_pure, map_pure]
  rfl

/-! ## Journal stability of the Beacon frontend programs -/

section Programs
variable {ι : Type} {base : OracleSpec ι}

/-- Beacon creation never reads the record-request journal (`RegistrationNativeBeaconEnvCreate.create_stable`). -/
theorem create_journal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (keyId : Std.U64) :
    JournalStable (RegistrationNativeBeaconFrontend.create (n := n) setup mlSource edPin mlPin keyId) := fun owners env =>
  RegistrationNativeBeaconEnvView.run_input _ (RegistrationNativeBeaconEnvCreate.create_stable setup edPin mlPin keyId) owners env

/-- The Init bundle with its literal extracted writer never reads the record-request journal (`RegistrationNativePlatformBundleEnvMetricView.program`). -/
theorem bundle_journal (E : Type) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    JournalStable (RegistrationNativePlatformGenericBundle.program (n := n) E setup mlSource index) := fun owners env =>
  RegistrationNativePlatformBundleEnvMetricView.program E setup index owners env

end Programs

/-! ## Beacon creation and Init bundle -/

/-- The World-client entry zoom commutes with mapping the reply. -/
private theorem joint_zoom_map {α β : Type} (f : α → β)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n mlSource KemSK P) (Env n) α) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (f <$> work) =
      f <$> RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work := by
  funext e
  change (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (f <$> work)).run e =
    (f <$> RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work).run e
  rw [StateT.run_map]
  change (fun r => (r.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut e r.2)) <$>
      (f <$> work).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore e) =
    _ <$> ((fun r => (r.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut e r.2)) <$>
      work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore e))
  rw [StateT.run_map, Functor.map_map, Functor.map_map]

/-- The Codex entry zoom with lifted coins commutes with mapping the reply. -/
private theorem codex_zoom_map {α β : Type} (f : α → β)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n mlSource KemSK P) ProbComp α) :
    codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom (f <$> work)) =
      f <$> codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom work) := by
  funext e
  change (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom (f <$> work))).run e =
    (f <$> codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom work)).run e
  rw [StateT.run_map, codexLocal_run, codexLocal_run, ← OracleComp.liftComp_map]
  congr 1
  change (fun r => (r.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut e r.2)) <$>
      (f <$> work).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore e) =
    _ <$> ((fun r => (r.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut e r.2)) <$>
      work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore e))
  rw [StateT.run_map, Functor.map_map, Functor.map_map]

/-- A wrapper step stays a step after mapping both replies by the same function inside the zoom. -/
private theorem zoom_map_step {α β : Type} (f : α → β)
    (j : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n mlSource KemSK P) (Env n) α)
    (c : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n mlSource KemSK P) ProbComp α)
    (step : Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom j)
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom c))) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (f <$> j))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom (f <$> c))) := by
  rw [joint_zoom_map, codex_zoom_map]
  exact step_map f _ _ step

section Concrete
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- The Beacon creation wrapper of both families satisfies the Step obligation. -/
theorem create_block_step (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : Std.U64) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (n := n) setup checks representation created
            selected pairs publicKey challenge)
          (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreBlock
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.trustedCore setup checks representation created
            selected pairs publicKey challenge)
          (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id))) :=
  block_step _ _ (trusted_step setup checks representation created selected pairs publicKey challenge) _
    (create_journal setup edPin mlPin keyId) id

variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The Init bundle wrapper of both families satisfies the Step obligation. -/
theorem bundle_block_step (index : Nat) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore (n := n) (mlSource := mlSource) setup checks
            representation created selected pairs publicKey challenge writer)
          (RegistrationNativePlatformGenericBundle.program E setup mlSource index)
          (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreBlock
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.bundleCore setup checks representation created
            selected pairs publicKey challenge writer)
          (RegistrationNativePlatformGenericBundle.program E setup mlSource index)
          (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))))) :=
  block_step _ _ (bundle_step setup checks representation created selected pairs publicKey challenge writer) _
    (bundle_journal E setup index) _

/-- The World-client Beacon creation wrapper has the World-neutral normal form `blockN`. -/
theorem create_neutral (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : Std.U64) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (fun _ => True)
      (blockW (RegistrationNativeBeaconFrontend.create (n := n) setup mlSource edPin mlPin keyId) id)
      (blockN (RegistrationNativeBeaconFrontend.create (n := n) setup mlSource edPin mlPin keyId) id) :=
  block_neutral _ _

/-- The World-client Init bundle wrapper has the World-neutral normal form `blockN`. -/
theorem bundle_neutral (index : Nat) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (fun _ => True)
      (blockW (RegistrationNativePlatformGenericBundle.program (n := n) E setup mlSource index)
        (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice)))
      (blockN (RegistrationNativePlatformGenericBundle.program (n := n) E setup mlSource index)
        (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))) :=
  block_neutral _ _

/-- The World-client Beacon creation wrapper is its leaf handler under `embedN` applied to the World-neutral normal form. -/
theorem create_normal (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : Std.U64) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (n := n) setup checks representation created
            selected pairs publicKey challenge)
          (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id) =
      simulateQ (embedN (leafJ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks
        representation created selected pairs publicKey challenge)))
        (blockN (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id) :=
  block_normal _ _ _

/-- The World-client Init bundle wrapper is its leaf handler under `embedN` applied to the World-neutral normal form. -/
theorem bundle_normal (index : Nat) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore (n := n) (mlSource := mlSource) setup checks
            representation created selected pairs publicKey challenge writer)
          (RegistrationNativePlatformGenericBundle.program E setup mlSource index)
          (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))) =
      simulateQ (embedN (leafJ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks
        representation created selected pairs publicKey challenge writer)))
        (blockN (RegistrationNativePlatformGenericBundle.program E setup mlSource index)
          (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))) :=
  block_normal _ _ _

end Concrete

/-! ## Finish: its client is its own normal form -/

section Finish
variable {ι : Type} {base : OracleSpec ι}

/-- The root-reference Finish client has no whole-state request: its owner lookup and Beacon frontend runs are leaves of `RootReferenceBeaconFinish.Spec`, so the client is its own World-neutral normal form. -/
theorem finish_neutral :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (fun _ => True)
      (simulateQ liftW (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (mlSource := mlSource)))
      (simulateQ liftN (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (mlSource := mlSource))) :=
  literal_neutral _ (allQueries_true _)

/-- The World-client Finish callback is its leaf handler under `embedN` applied to its client lifted to the World-neutral request spec. -/
theorem finish_normal (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key →
      Option (PqxdhRecordLiftInterface.Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish hide hmac old setup wire index packet =
      simulateQ (embedN (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler hide hmac old setup wire
        index packet)) (simulateQ liftN RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client) :=
  (literal_program_normal _ _).symm

end Finish

/-! ## Environment commands never reach a record send -/

/-- The low queries an environment command is lowered to: Beacon creation, Init bundle, Accept, Build, Finish and public HMAC. -/
def EnvLow : LowSpec.Domain → Prop
  | .inl (.inr (.create _ _ _)) => True
  | .inl (.inr (.bundle _)) => True
  | .inl (.inr (.accept _)) => True
  | .inl (.inr (.build _ _)) => True
  | .inl (.inr (.finish _ _)) => True
  | .inl (.inr (.hmac _ _)) => True
  | _ => False

/-- The record-send low queries (ordinary and raw Server and Beacon sends, and the refused oversized sends). -/
def RecordLow : LowSpec.Domain → Prop
  | .inl (.inr (.serverSend _ _)) => True
  | .inl (.inr (.serverRaw _)) => True
  | .inl (.inr (.beaconSend _ _)) => True
  | .inl (.inr (.beaconRaw _ _)) => True
  | .inr _ => True
  | _ => False

/-- A single public low query in `EnvLow` satisfies `EnvLow`. -/
private theorem publicQuery_env (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) (env : EnvLow (.inl query)) :
    (RegistrationNativePlatformPublicAdapterLowSpec.publicQuery query :
      OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _).AllQueriesSatisfy EnvLow :=
  (allQueriesSatisfy_query_iff _ _).mpr env

/-- Every native environment command is lowered (`PublicAdapterLedgerCompile.lower`, the lowering of `WorldInterpreter.stepA`) to a program whose low queries are Beacon creation, Init bundle, Accept, Build, Finish or public HMAC; oversized byte strings are refused before any query. -/
theorem env_record_free (command : RegistrationNativeEntropyInterface.EnvQuery) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)).AllQueriesSatisfy EnvLow := by
  rcases command with ⟨command, environment⟩
  cases command with
  | create ed ml keyId =>
    change (if efits : ed.length ≤ Usize.max then
      if mfits : ml.length ≤ Usize.max then RegistrationNativePlatformPublicAdapterLowSpec.publicQuery
        (.inr (.create (RegistrationNativePlatformPublicAdapterSendRepresentability.slice ed efits)
          (RegistrationNativePlatformPublicAdapterSendRepresentability.slice ml mfits) keyId))
      else pure none
    else pure none : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _).AllQueriesSatisfy EnvLow
    split
    · split
      · exact publicQuery_env _ trivial
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | bundle owner => exact publicQuery_env _ trivial
  | accept raw =>
    change (if fits : raw.length ≤ Usize.max then RegistrationNativePlatformPublicAdapterLowSpec.publicQuery
      (.inr (.accept (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits))) else pure none :
        OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _).AllQueriesSatisfy EnvLow
    split
    · exact publicQuery_env _ trivial
    · exact allQueriesSatisfy_pure _ _
  | build handle payload =>
    cases payload with
    | none => exact publicQuery_env _ trivial
    | some bytes =>
      change (if fits : bytes.length ≤ Usize.max then RegistrationNativePlatformPublicAdapterLowSpec.publicQuery
        (.inr (.build handle (some (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits)))) else pure none :
          OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _).AllQueriesSatisfy EnvLow
      split
      · exact publicQuery_env _ trivial
      · exact allQueriesSatisfy_pure _ _
  | finish owner raw =>
    change (if fits : raw.length ≤ Usize.max then RegistrationNativePlatformPublicAdapterLowSpec.publicQuery
      (.inr (.finish owner (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits))) else pure none :
        OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _).AllQueriesSatisfy EnvLow
    split
    · exact publicQuery_env _ trivial
    · exact allQueriesSatisfy_pure _ _
  | hmac key message => exact publicQuery_env _ trivial
  | hash bytes => exact False.elim environment
  | serverSend keyId plaintext => exact False.elim environment
  | serverRaw raw => exact False.elim environment
  | beaconSend owner plaintext => exact False.elim environment
  | beaconRaw owner raw => exact False.elim environment

/-- Environment commands never issue a record-send low query, so the record-send stubs of `WorldInterpreter.family` are never reached from an environment step. -/
theorem env_no_record (command : RegistrationNativeEntropyInterface.EnvQuery) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)).AllQueriesSatisfy fun query => ¬ RecordLow query :=
  (env_record_free command).mono fun query env => by
    rcases query with (coin | query) | refused
    · exact False.elim env
    · cases query <;> first | exact False.elim env | exact fun record => record
    · exact False.elim env

/-! ## Family-level commutation -/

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

local notation "anyFamily" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks
  representation created selected pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer
  erased helper

local notation "codexFamily" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper

/-- The low Beacon creation query (raw pin parsing, creation wrapper, reply projection) commutes for the World client, for every installation slot choice (creation installs no kernel). -/
theorem create_query_step (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (edPin mlPin : Slice U8) (keyId : U64) :
    Step (anyFamily hide exposed (.inl (.inr (.create edPin mlPin keyId)))) (codexFamily exposed (.inl (.inr (.create edPin mlPin keyId)))) := by
  change Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet setup checks representation created selected pairs
        publicKey challenge writer (.inl (.inr (.create edPin mlPin keyId))) trivial))
    (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreQuiet setup checks representation created selected
        pairs publicKey challenge wire route reserveFrame writer (.inl (.inr (.create edPin mlPin keyId))) trivial)))
  cases edParsed : PqxdhDeploymentInterface.parsePin (TranscriptAuthParts.absSlice edPin) with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreQuiet, edParsed]
    exact quietPure_step none
  | some ed =>
    cases mlParsed : RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice mlPin) with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreQuiet, edParsed, mlParsed]
      exact quietPure_step none
    | some ml =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreQuiet, edParsed, mlParsed]
      exact zoom_map_step _ _ _ (create_block_step setup checks representation created selected pairs publicKey challenge ed ml keyId)

/-- The low Init bundle query (bundle wrapper with the platform writer, reply projection) commutes for the World client, for every installation slot choice (the bundle installs no kernel). -/
theorem bundle_query_step (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (owner : Nat) :
    Step (anyFamily hide exposed (.inl (.inr (.bundle owner)))) (codexFamily exposed (.inl (.inr (.bundle owner)))) :=
  zoom_map_step _ _ _ (bundle_block_step setup checks representation created selected pairs publicKey challenge writer owner)

/-- The low Finish query (raw response parsing, typed Finish callback, reply projection) commutes for the known World client. -/
theorem finish_query_step (exposed : Bool) (owner : Nat) (raw : Slice U8) :
    Step (worldFamily exposed (.inl (.inr (.finish owner raw)))) (codexFamily exposed (.inl (.inr (.finish owner raw)))) :=
  step_map _ _ _ (finishCallback_step setup selected pairs publicKey challenge exposed owner _)

/-- Every low query an environment command is lowered to (`EnvLow`: creation, bundle, Accept, Build, Finish, public HMAC) commutes for the known World client. -/
theorem env_query_step (exposed : Bool) (query : LowSpec.Domain) (env : EnvLow query) :
    Step (worldFamily exposed query) (codexFamily exposed query) := by
  rcases query with (coin | query) | refused
  · exact False.elim env
  · cases query
    case create edPin mlPin keyId =>
      exact create_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper _ exposed edPin mlPin keyId
    case bundle owner =>
      exact bundle_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper _ exposed owner
    case accept raw =>
      exact accept_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper exposed raw
    case build session payload =>
      exact build_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper exposed session payload
    case finish owner raw =>
      exact finish_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper exposed owner raw
    case hmac key message =>
      exact hmac_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper exposed key message
    all_goals exact False.elim env
  · exact False.elim env

/-- Every low query of the two families other than a record send commutes for the known World client: coin and hash by A-FA-16e, every environment low query by `env_query_step`. Record sends are not environment commands; the World client answers them straight from the World (A-FA-16g). -/
theorem family_step (exposed : Bool) (query : LowSpec.Domain) (notRecord : ¬ RecordLow query) :
    Step (worldFamily exposed query) (codexFamily exposed query) := by
  rcases query with (coin | query) | refused
  · exact coin_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
      credential view failure allocation reserveRegistration reservePeer erased helper exposed coin
  · cases query
    case hash bytes =>
      exact hash_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        credential view failure allocation reserveRegistration reservePeer erased helper exposed bytes
    case serverSend keyId plaintext => exact False.elim (notRecord trivial)
    case serverRaw raw => exact False.elim (notRecord trivial)
    case beaconSend owner plaintext => exact False.elim (notRecord trivial)
    case beaconRaw owner raw => exact False.elim (notRecord trivial)
    all_goals
      exact env_query_step setup checks representation created selected pairs publicKey challenge wire route reserveFrame
        writer credential view failure allocation reserveRegistration reservePeer erased helper exposed _ trivial
  · exact False.elim (notRecord trivial)

omit primitive in
/-- Every archival post query (coin, public HMAC, public hash) commutes for the World client. -/
theorem post_query_step (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post (n := n) (mlSource := mlSource) setup checks
        representation created selected pairs publicKey challenge writer query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks representation created selected pairs
        publicKey challenge wire route reserveFrame writer query) := by
  rcases query with coin | query
  · exact quiet_coin_step setup checks representation created selected pairs publicKey challenge writer wire route reserveFrame coin
  · cases query with
    | hmac key message =>
      exact quiet_hmac_step setup checks representation created selected pairs publicKey challenge writer wire route reserveFrame key
        message
    | hash bytes =>
      exact quiet_hash_step setup checks representation created selected pairs publicKey challenge writer wire route reserveFrame bytes

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon

/-! ## Value dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_query_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_block_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_journal, BeaconcryptCore.Computational.RegistrationNativeBeaconEnvCreate.create_stable, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.trusted_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietPure_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.step_map]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_query_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_block_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_journal, BeaconcryptCore.Computational.RegistrationNativePlatformBundleEnvMetricView.program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.bundle_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_query_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finishCallback_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.step_map]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_query_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.accept_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.hmac_query_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.family_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.coin_query_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.hash_query_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_query_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_coin_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hmac_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hash_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_normal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_normal, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.read_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.modify_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.literal_neutral]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_normal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_normal, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.program_neutral includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.get_projection, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.program_view, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.disclose]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_normal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.literal_program_normal]

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.fields_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.fields_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.ephemeral_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.ephemeral_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.parsedAccepts_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.parsedAccepts_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.view_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.view_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.readGet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.readGet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.readGet_embed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.readGet_embed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.program_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.program_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_block_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_block_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_block_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_block_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.RecordLow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.RecordLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_no_record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_no_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.create_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.bundle_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.finish_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.family_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.family_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_query_step
