-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinishSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation
import BeaconcryptCore.Computational.RegistrationBeaconChargedNative
import BeaconcryptCore.Computational.RegistrationNativeKemWorldUniform
/-! Executable entry-valued Beacon Finish callback and its exact coupling to a private root-reference memo Finish.

The entry Finish runs the unchanged root-reference Finish client `RootReferenceBeaconFinish.client` on the root-free entry state. Its source prefix is the actual Beacon frontend prefix in the current (dc5) order: owner lookup, the InitSent phase moved to Aborted before the optional packet is inspected, and the mandatory response authentication `RegistrationResponseExecutor.begin` (response digest, pinned Server ML-DSA verification, transcript digest completing the 151-byte AD binding); every malformed, signature and digest failure executes the literal abort and publishes nothing. The prefix and the continuation are World-only frontend programs, run on the tail of the entry state (owner roster `beacons`, environment journal of the Local World, World calls on the record World `world.world.1` with the native uniform-accounting mask). The bounded agreement driver uses the presence leaf `EntryCallbacksMemo.receive` and an arbitrary tail-level Beacon agreement interpreter; `agreementTail` is the concrete one (World request log, owner-local classical primitives with World coins, early-provider KEM routing). The continuation opens the first record from the 108-byte entry read at the completed Beacon reference in the entry table, through the exact World-level factoring `RegistrationBeaconChargedNative.controller` of the actual frontend record (CTX227/AEAD open with the assigned-ID prefix check inside the source program), and then installs; every refused or failed opening aborts. There is no Beacon ML-DSA stage.

`finish_real` shows that, under the real entry service of the root-derivation hybrid started from the entry-table image of the private root cache, the entry Finish is the exact image of the memo-side Finish `memoFinish`: the same prefix and agreement programs, the private memo driver `RootReferenceDriverMemo.handler`, and the literal source continuation `WordBeaconContinuation.afterAgreement` at the root restored from the memo map (the shape of `RootReferenceBeaconClient.post`). The only state premise is the cache-graph coupling; `finish_cold` removes it at the literal cold state. `finish_wellFormed` preserves the entry invariant on every supported memo result, `finish_bound` shows at most one entry value request per Finish, and `finish_frame` is the driver frame law of the concrete Beacon agreement interpreter. Relating `memoFinish` to the Word-level source Finish of `RootReferenceBeaconFinishSource.finish_source` is left to the dispatcher stage. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup WellFormed Coupled)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec image table realImpl
  Lens enter leave OtherFrame newKeys glue)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens liftOld)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P ι : Type} {base : OracleSpec ι}

/-- The actual Beacon frontend monad (owner roster, World environment journal, Trusted World/KEM queries) at the Server role-backend auxiliary of the Local World. -/
abbrev Frontend (n : Nat) (KemSK : Type) (mlSource : RegistrationNativeMldsa.Source) (Value : Type) :=
  RegistrationNativeBeaconFrontend.M n KemSK mlSource RegistrationServerRoleBackend.State Value

/-- World leaf on the tail: the actual record-World effect on `world.world.1`, followed by the uniform-accounting mask applied by the native ambient World leaf. -/
noncomputable def worldTail :
    QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT (Tail n mlSource KemSK P) ProbComp) :=
  fun query before => (fun result => (result.1, { before with world :=
      { before.world with world := (RegistrationNativeKemWorldUniform.mask result.2, before.world.world.2) } })) <$>
    (PqxdhRecordLiftWorld.effects query).run before.world.world.1

/-- Run a World-only Beacon frontend program on the tail: owners from `beacons`, environment journal erased from the Local World, World calls through `worldTail`; owners and journal are written back. This mirrors `WordWorldOnly.frontend`, with the same proof-directed World-only compiler. -/
noncomputable def runFrontend {Value : Type} (work : Frontend n KemSK mlSource Value) (quiet : Quiet work) :
    StateT (Tail n mlSource KemSK P) ProbComp Value := fun before =>
  (fun result => (result.1.1.1, { result.2 with
      beacons := result.1.1.2
      world := RegistrationWorldAgreementCompiler.join result.1.2 result.2.world.world.1 })) <$>
    (simulateQ worldTail (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
      ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world)) (quiet _ _))).run before

/-- Tail form of the source authentication choice: every failed, diverged or post-verification aborted response executes the literal abort and finishes, a pre-verification rejection (c5ed42a8) writes back the stored pending phase and finishes; an authenticated response yields the agreement instruction. -/
noncomputable def choiceTail (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    StateT (Tail n mlSource KemSK P) ProbComp (Prepared mlSource) :=
  match reply with
  | .fail error => Prepared.finished <$>
      runFrontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.fail error : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .div => Prepared.finished <$>
      runFrontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.div : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Err (.Rejected _)) => Prepared.finished <$>
      runFrontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _)
  | .ok (.Err (.Aborted _)) => Prepared.finished <$>
      runFrontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Ok authenticated) => pure (.authenticated owner oneTime authenticated)

/-- Tail form of the active source prefix: InitSent is moved to Aborted, then the mandatory response authentication runs. -/
noncomputable def activeTail (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    StateT (Tail n mlSource KemSK P) ProbComp (Prepared mlSource) := do
  let reply ← runFrontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)
  choiceTail index owner oneTime reply

/-- Tail form of the actual Finish prefix `RootReferenceBeaconPreparation.prepare`: owner lookup, InitSent phase check and the active prefix. -/
noncomputable def prepareTail (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (Tail n mlSource KemSK P) ProbComp (Prepared mlSource) := do
  let current ← get
  match current.beacons[index]? with
  | none => pure (.finished (.ok none))
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.finished (.fail error))
      | .div => pure (.finished .div)
      | .ok aborted => activeTail setup index owner oneTime pending aborted packet
    | _ => pure (.finished (.ok none))

/-- Public completion fields of a root-reference Beacon completion. -/
def descriptor (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    RegistrationBeaconBoundSource.PublicAgreement :=
  ⟨ready.candidate, ready.binding, ready.applicationCiphertext⟩

/-- Output-fed actual Beacon first-record opening: the exact KDF kind charges, then the root-free selected-key program at the supplied 108-byte schedule (`RegistrationBeaconChargedNative.controller`). -/
noncomputable def opening (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : Output) :
    Frontend n KemSK mlSource (RustM RegistrationBeaconRecordExecutor.Result) := do
  let _ ← RegistrationBeaconChargedNative.charge .initialKdf
  let _ ← if RawCtxReceive.ValidFrame agreed.candidate.server_binding.identity_key_id
    (absBytes agreed.binding.associated_data) (RegistrationBeaconBoundSource.frame agreed) then
      RegistrationBeaconChargedNative.charge .ratchetKdf else pure ()
  simulateQ (RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read setup wire))
    (RegistrationBeaconSeed.program setup.source agreed output)

/-- The source post-opening settlement: every failed or refused opening aborts; an opened record installs. -/
noncomputable def settle (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    Frontend n KemSK mlSource (RustM (Option Pqxdh.Bytes)) :=
  match opened with
  | .fail error => RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error)
  | .div => RegistrationNativeBeaconFrontend.abort owner *> pure .div
  | .ok (.Err _) => RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)
  | .ok (.Ok established) => RegistrationNativePlatformBeaconFinish.install index owner established

/-- Entry first-record/open/install continuation fed by an optional entry; a missing entry (unreachable on coupled runs) aborts. -/
noncomputable def entryAfter (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option Output) :
    Frontend n KemSK mlSource (RustM (Option Pqxdh.Bytes)) :=
  match ready, output with
  | .fail error, _ => RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error)
  | .div, _ => RegistrationNativeBeaconFrontend.abort owner *> pure .div
  | .ok (some ready), some output => opening setup wire (descriptor ready) output >>= settle index owner
  | .ok _, _ => RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none)

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem environment_quiet {Value : Type} (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value) :
    (simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) work).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) ih

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem lift_quiet {Value : Type} (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value) :
    Quiet (RegistrationBeaconChargedNative.lift work : Frontend n KemSK mlSource Value) := by
  intro owners environment
  simp only [RegistrationBeaconChargedNative.lift, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
  exact (isQueryBound_map_iff _ _ () _ _).2 (environment_quiet work)

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem read_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    Quiet (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query) :=
  bind_quiet _ _ (updateEnv_quiet _) (fun _ => lift_quiet _)

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem opening_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : Output) :
    Quiet (opening (n := n) (mlSource := mlSource) setup wire agreed output) := by
  have opened : Quiet (simulateQ (RegistrationBeaconChargedSource.primitive
      (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := RegistrationServerRoleBackend.State)
        setup wire)) (RegistrationBeaconSeed.program setup.source agreed output)) := by
    apply simulate_quiet _ _ _ _
    intro query
    rw [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose]
    exact simulate_quiet _ _ (read_quiet setup wire) _
  apply bind_quiet _ _ (updateEnv_quiet _)
  intro first
  dsimp only
  split
  · exact bind_quiet _ _ (updateEnv_quiet _) (fun _ => opened)
  · exact opened

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
private theorem settle_quiet (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    Quiet (settle (n := n) (KemSK := KemSK) index owner opened) := by
  cases opened with
  | fail error | div => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
  | ok result =>
    cases result with
    | Err error => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
    | Ok established => exact install_quiet index owner established

open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts in
/-- The entry first-record continuation uses only World calls on every path. -/
theorem entryAfter_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option Output) :
    Quiet (entryAfter (n := n) (KemSK := KemSK) setup wire index owner ready output) := by
  cases ready with
  | fail error | div => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
  | ok value =>
    cases value with
    | none => cases output <;> exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
    | some ready =>
      cases output with
      | none => exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)
      | some output => exact bind_quiet _ _ (opening_quiet setup wire _ output) (settle_quiet index owner)

/-- Entry Beacon post: the output-fed first-record/open/install continuation on the tail. -/
noncomputable def postTail (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option Output) :
    StateT (Tail n mlSource KemSK P) ProbComp (RustM (Option Pqxdh.Bytes)) :=
  runFrontend (entryAfter setup wire index owner ready output) (entryAfter_quiet setup wire index owner ready output)

/-- Memo-side Beacon post: the literal source continuation after restoring the root from the private memo map. -/
noncomputable def postRootTail (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (roots : Roots)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    StateT (Tail n mlSource KemSK P) ProbComp (RustM (Option Pqxdh.Bytes)) :=
  runFrontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.restore roots ready))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _)

/-- The entry consulted by the Beacon post: the table lookup at a completed Beacon reference. -/
noncomputable def outputOf (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (entries : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.Entries) :
    RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) → Option Output
  | .ok (some ready) => lookup source hmac entries ready.reference
  | _ => none

/-- Executable entry Finish handler: the prefix on the tail, presence leaves through `EntryCallbacksMemo.receive` (via its driver handler), agreement queries through the supplied tail interpreter, and the post fed by the entry table. -/
noncomputable def finishHandler (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .inl () => fun before => (fun result => (result.1, leave tailLens before result.2)) <$>
      OracleComp.liftComp ((prepareTail setup index packet).run (tail before)) EntrySpec
  | .inr (owner, oneTime, .inl query) =>
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler setup.source hmac
        (liftOld (old owner oneTime)) query
  | .inr (owner, _, .inr ready) => fun before => (fun result => (result.1, leave tailLens before result.2)) <$>
      OracleComp.liftComp ((postTail setup wire index owner ready (outputOf setup.source hmac before.entries ready)).run
        (tail before)) EntrySpec

/-- Executable entry Finish: the unchanged root-reference Finish client under the entry handler. -/
noncomputable def finish (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (finishHandler hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

/-- Memo-side Finish handler: the same prefix and agreement interpreter, presence through the private memo driver handler, and the literal source continuation at the root restored from the memo map. -/
noncomputable def memoHandler (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × Tail n mlSource KemSK P) ProbComp)
  | .inl () => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (prepareTail setup index packet).run before.2
  | .inr (owner, oneTime, .inl query) =>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac (old owner oneTime) query
  | .inr (owner, _, .inr ready) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (postRootTail setup wire index owner before.1.roots ready).run before.2

/-- Memo-side Finish: the same client under the memo handler. -/
noncomputable def memoFinish (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × Tail n mlSource KemSK P) ProbComp
      (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (memoHandler hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

/-- Generic run equation of the Finish client for any stateful handler. -/
theorem client_run {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT σ m)) (before : σ) :
    (simulateQ impl RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run before =
      (impl (.inl ())).run before >>= fun first => match first.1 with
        | .finished result => pure (result, first.2)
        | .authenticated owner oneTime authenticated =>
            (simulateQ (fun query => impl (.inr (owner, oneTime, .inl query)))
              (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run first.2 >>=
              fun middle => (impl (.inr (owner, oneTime, .inr
                (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1)))).run middle.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  apply bind_congr
  rintro ⟨prepared, after⟩
  cases prepared with
  | finished result => simp
  | authenticated owner oneTime authenticated =>
    have lifted : (impl ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime) ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift =
          fun query => impl (.inr (owner, oneTime, .inl query)) := by
      funext query
      simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift, simulateQ_spec_query]
    dsimp only
    rw [← QueryImpl.simulateQ_compose]
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client
    rw [simulateQ_bind, ← QueryImpl.simulateQ_compose, lifted, StateT.run_bind]
    apply bind_congr
    intro middle
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift]

private theorem runFrontend_congr {Value : Type} (left right : Frontend n KemSK mlSource Value) (same : left = right)
    (leftQuiet : Quiet left) (rightQuiet : Quiet right) :
    (runFrontend left leftQuiet : StateT (Tail n mlSource KemSK P) ProbComp Value) = runFrontend right rightQuiet := by
  subst same
  rfl

private def erasedCtx : Std.Array U8 227#usize := Std.Array.repeat 227#usize 0#u8

/-- The output-fed entry continuation is the literal source first-record/open/install continuation at the restored root. -/
theorem entryAfter_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (roots : Roots)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option Output)
    (matched : ∀ value, ready = .ok (some value) →
      output = some (fromRoot setup.source (RegistrationBoundSource.rootValue (roots value.reference)))) :
    entryAfter (n := n) setup wire index owner ready output =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.restore roots ready) := by
  cases ready with
  | fail error => rfl
  | div => rfl
  | ok value =>
    cases value with
    | none => cases output <;> rfl
    | some ready =>
      rw [matched ready rfl]
      have atRoot : (⟨ready.candidate, ready.binding, ⟨roots ready.reference⟩, ready.applicationCiphertext⟩ :
          agreement.BeaconAgreement) = RegistrationBeaconBoundSource.atRoot (descriptor ready)
            (RegistrationBoundSource.rootValue (roots ready.reference)) := by
        simp only [RegistrationBeaconBoundSource.atRoot, descriptor, RegistrationBoundSource.root_value_array]
      change opening setup wire (descriptor ready) _ >>= settle index owner =
        simulateQ (RegistrationNativeBeaconFrontend.record setup wire) (RegistrationBeaconRecordExecutor.begin
          ⟨ready.candidate, ready.binding, ⟨roots ready.reference⟩, ready.applicationCiphertext⟩) >>= settle index owner
      rw [atRoot, RegistrationBeaconChargedNative.controller setup wire erasedCtx]
      rfl

/-- The entry Beacon post equals the memo-side post whenever the supplied output is the key schedule of the restored root. -/
theorem post_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (roots : Roots)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option Output)
    (matched : ∀ value, ready = .ok (some value) →
      output = some (fromRoot setup.source (RegistrationBoundSource.rootValue (roots value.reference)))) :
    (postTail setup wire index owner ready output : StateT (Tail n mlSource KemSK P) ProbComp _) =
      postRootTail setup wire index owner roots ready :=
  runFrontend_congr _ _ (entryAfter_source setup wire index owner roots ready output matched) _ _

section Known
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (Known)
variable {S : Type}

private theorem map_apply {T X Y : Type} (change : X → Y) (work : StateT T ProbComp X) (before : T) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

private theorem source_known (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (result : Bool × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run before))
    (present : result.1 = true) :
    Known hmac result.2.cache (RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2)
      (result.2.roots (RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source at supported
  simp only [StateT.run] at supported
  split at supported
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, Function.update_self]
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_known hmac _ before.cache actual called
  · rw [mem_support_pure_iff] at supported
    cases supported
    cases present

private theorem root_known (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (completed : result.1 = .beacon ready) :
    Known hmac result.2.1.cache ready.reference (result.2.1.roots ready.reference) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run, map_apply,
    Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  change RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word actual.1 = .beacon ready at completed
  cases marked : actual.1 with
  | false =>
    rw [marked] at completed
    cases candidate : pending.candidate <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, Bool.false_eq_true, ite_false,
        candidate, reduceCtorEq] at completed
  | true =>
    have witnessed := source_known hmac (pending, word) before.1 actual called marked
    rw [marked] at completed
    cases candidate : pending.candidate <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, ite_true, candidate,
        reduceCtorEq, RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion.beacon.injEq] at completed
    subst ready
    exact witnessed

private def BeaconKnown (hmac : HmacSha512) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (outcome : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome) : Prop :=
  ∀ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome = .ok (some ready) →
    Known hmac memo.cache ready.reference (memo.roots ready.reference)

private theorem drive_known (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    BeaconKnown hmac result.2.1 result.1 := by
  induction fuel generalizing frame before result with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    intro ready completed
    cases completed
  | succ fuel ih =>
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      intro ready completed
      cases kind : actual.1 with
      | rejected aborted =>
        simp only [kind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion] at completed
        cases completed
      | server value =>
        simp only [kind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion] at completed
        cases completed
      | beacon value =>
        simp only [kind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion,
          RustM.ok.injEq, Option.some.injEq] at completed
        subst value
        exact root_known hmac other _ word before actual called ready kind
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, after⟩, _called, rest⟩ := supported
      cases reply with
      | ok next => exact ih next after result rest
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        intro ready completed
        cases completed
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        intro ready completed
        cases completed

private theorem beacon_known (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (authenticated : registration.AuthenticatedResponse)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before)) :
    BeaconKnown hmac result.2.1 result.1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission at supported
  split at supported
  · exact drive_known hmac other _ _ before result supported
  all_goals
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    intro ready completed
    cases completed

end Known

/-! ### Lifted ProbComp work under the entry service -/

private theorem real_lift {β : Type} (source : FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    (simulateQ (realImpl source) (OracleComp.liftComp work EntrySpec)).run state = (fun result => (result, state)) <$> work := by
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (realImpl source) (fun coin => realImpl source (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_coin, bind_map_left]
    exact bind_congr fun reply => ih reply

private noncomputable def cachedImpl (source : FixedHkdfSha512NoSaltSource) :
    QueryImpl EntrySpec (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp) +
    (fun point => StateT.mk fun cache => match cache point with
      | some answer => Pure.pure (answer, cache)
      | none => do
          let answer ← fromRoot source <$> ($ᵗ RootOutput)
          Pure.pure (answer, cache.cacheQuery point answer) :
      QueryImpl (PqxdhCorrelatedExtractFamily.Message →ₒ Output)
        (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp))

private theorem real_step (source : FixedHkdfSha512NoSaltSource) (query : EntrySpec.Domain)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    Prod.map id Prod.fst <$> (realImpl source query).run state = (cachedImpl source query).run state.1 := by
  rcases query with coin | point
  · rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_coin]
    simp [cachedImpl]
  · cases hit : state.1 point with
    | some answer =>
      rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_hit _ _ _ answer hit]
      simp [cachedImpl, hit]
    | none =>
      rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_miss _ _ _ hit]
      simp [cachedImpl, hit]

private theorem real_cached {α : Type} (source : FixedHkdfSha512NoSaltSource) (work : OracleComp EntrySpec α)
    (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) (count : ℕ) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source) work).run (cache, count) =
      (simulateQ (cachedImpl source) work).run cache :=
  map_run_simulateQ_eq_of_query_map_eq (realImpl source) (cachedImpl source) Prod.fst
    (fun query state => real_step source query state) work (cache, count)

private theorem cached_lift {β : Type} (source : FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) :
    (simulateQ (cachedImpl source) (OracleComp.liftComp work EntrySpec)).run cache = (fun result => (result, cache)) <$> work := by
  rw [← real_cached source _ cache 0, real_lift, Functor.map_map]
  rfl

private theorem lifted_cached {β : Type} (source : FixedHkdfSha512NoSaltSource) (work : ProbComp (β × Tail n mlSource KemSK P))
    (before : State n mlSource KemSK P) (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) :
    (simulateQ (cachedImpl source) ((fun result => (result.1, leave tailLens before result.2)) <$>
      OracleComp.liftComp work EntrySpec)).run cache =
      (fun result => ((result.1, leave tailLens before result.2), cache)) <$> work := by
  rw [simulateQ_map, StateT.run_map, cached_lift, Functor.map_map]

private theorem glue_start (source : FixedHkdfSha512NoSaltSource) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (after : Tail n mlSource KemSK P)
    (coupled : Coupled source memo.cache before.entries) :
    glue source tailLens before memo (memo, after) = leave tailLens before after := by
  have entries := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.coupled_iff source memo.cache
    before.entries).mp coupled
  simp only [glue, leave, newKeys, Nat.sub_self, List.take_zero, List.nil_append, entries]

/-- Run equation of the entry post leaf. -/
theorem finishHandler_post (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (before : State n mlSource KemSK P) :
    (finishHandler hmac old setup wire index packet (.inr (owner, oneTime, .inr ready))).run before =
      (fun result => (result.1, leave tailLens before result.2)) <$>
        OracleComp.liftComp ((postTail setup wire index owner ready (outputOf setup.source hmac before.entries ready)).run
          (tail before)) EntrySpec := rfl

/-- Run equation of the memo post leaf. -/
theorem memoHandler_post (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × Tail n mlSource KemSK P) :
    (memoHandler hmac old setup wire index packet (.inr (owner, oneTime, .inr ready))).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (postRootTail setup wire index owner before.1.roots ready).run before.2 := rfl

/-- Main Finish coupling: under the real entry service from a coupled state, the executable entry Finish is the exact image of the private memo Finish with the same prefix, agreement and continuation programs. -/
theorem finish_real (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled setup.source memo.cache before.entries) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl setup.source)
        ((finish hmac old setup wire index packet).run before)).run (table setup.source memo.cache, count) =
      (fun result => ((result.1, glue setup.source tailLens before memo result.2), table setup.source result.2.1.cache)) <$>
        (memoFinish hmac old setup wire index packet).run (memo, tail before) := by
  rw [real_cached, finish, memoFinish, client_run, client_run, simulateQ_bind, StateT.run_bind]
  change (simulateQ (cachedImpl setup.source) ((fun result => (result.1, leave tailLens before result.2)) <$>
      OracleComp.liftComp ((prepareTail setup index packet).run (tail before)) EntrySpec)).run _ >>= _ =
    _ <$> ((fun result => (result.1, (memo, result.2))) <$> (prepareTail setup index packet).run (tail before) >>= _)
  rw [lifted_cached]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  apply bind_congr
  rintro ⟨prepared, after⟩
  cases prepared with
  | finished result =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, Function.comp_apply]
    rw [glue_start setup.source before memo after coupled]
  | authenticated owner oneTime authenticated =>
    dsimp only
    have entryDriver : (fun query => finishHandler hmac old setup wire index packet (.inr (owner, oneTime, .inl query))) =
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler setup.source hmac
          (liftOld (old owner oneTime)) := rfl
    have memoDriver : (fun query => memoHandler hmac old setup wire index packet (.inr (owner, oneTime, .inl query))) =
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac (old owner oneTime) := rfl
    have driver := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_real setup.source hmac
      tailLens (liftOld (old owner oneTime)) (old owner oneTime)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld_frame setup.source (old owner oneTime))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) memo
      (leave tailLens before after) 0 coupled
    have entered : enter tailLens (leave tailLens before after) = after := rfl
    rw [real_cached, entered] at driver
    rw [entryDriver, memoDriver, simulateQ_bind, StateT.run_bind, driver]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    apply bind_congr_of_forall_mem_support
    rintro ⟨outcome, middle⟩ supported
    rw [finishHandler_post, memoHandler_post, lifted_cached]
    have matched : ∀ value, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome =
        .ok (some value) → outputOf setup.source hmac
          (glue setup.source tailLens (leave tailLens before after) memo middle).entries
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome) =
          some (fromRoot setup.source (RegistrationBoundSource.rootValue (middle.1.roots value.reference))) := by
      intro value completed
      rw [completed]
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup_known setup.source hmac
        middle.1.cache _ value.reference _ (fun _ => rfl)
        (beacon_known hmac (old owner oneTime) authenticated (memo, after) (outcome, middle) supported value completed)
    have tailed : tail (glue setup.source tailLens (leave tailLens before after) memo middle) = middle.2 := rfl
    dsimp only
    rw [post_source setup wire index owner middle.1.roots _ _ matched, tailed]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl

private theorem wellFormed_leave (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (after : Tail n mlSource KemSK P)
    (prior : WellFormed source hmac memo before) : WellFormed source hmac memo (leave tailLens before after) := prior

/-- The entry invariant holds on the glued poststate of every supported memo Finish result: the memo history only gains the keys recorded by the single presence leaf, and the prefix and continuation never touch the frontend, entry table or in-flight list. -/
theorem finish_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (before : State n mlSource KemSK P)
    (result : RustM (Option Pqxdh.Bytes) ×
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × Tail n mlSource KemSK P))
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support ((memoFinish hmac old setup wire index packet).run (memo, tail before))) :
    WellFormed source hmac result.2.1 (glue source tailLens before memo result.2) := by
  rw [memoFinish, client_run, mem_support_bind_iff] at supported
  obtain ⟨⟨prepared, ⟨memo', after⟩⟩, prepSupported, rest⟩ := supported
  change _ ∈ support ((fun result => (result.1, (memo, result.2))) <$> (prepareTail setup index packet).run (tail before))
    at prepSupported
  rw [support_map] at prepSupported
  obtain ⟨⟨prepared', after'⟩, _called, same⟩ := prepSupported
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  cases prepared' with
  | finished reply =>
    simp only [mem_support_pure_iff] at rest
    subst result
    rw [glue_start source before memo after' prior.2.1]
    exact wellFormed_leave source hmac memo before after' prior
  | authenticated owner oneTime authenticated =>
    dsimp only at rest
    rw [mem_support_bind_iff] at rest
    obtain ⟨middle, driven, posted⟩ := rest
    rw [memoHandler_post, support_map] at posted
    obtain ⟨final, _called, rfl⟩ := posted
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_wellFormed source hmac tailLens
      (fun _ _ => rfl) (old owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) memo
      (leave tailLens before after') middle (wellFormed_leave source hmac memo before after' prior) driven

private theorem lift_value_quiet {β : Type} (work : ProbComp β) :
    (OracleComp.liftComp work EntrySpec).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0 :=
  IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (isQueryBoundP_false _ 0)

/-- One executable entry Finish issues at most one entry value request: the prefix and the continuation are lifted ProbComp computations, and the single agreement driver reaches at most one presence leaf. -/
theorem finish_bound (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (before : State n mlSource KemSK P) :
    ((finish hmac old setup wire index packet).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 1 := by
  rw [finish, client_run]
  apply isQueryBoundP_bind (n := 0) (m := 1)
  · change ((fun result => (result.1, leave tailLens before result.2)) <$>
      OracleComp.liftComp ((prepareTail setup index packet).run (tail before)) EntrySpec).IsQueryBoundP _ 0
    rw [isQueryBoundP_map_iff]
    exact lift_value_quiet _
  · rintro ⟨prepared, after⟩ _
    cases prepared with
    | finished reply => exact isQueryBoundP_pure _ _ _
    | authenticated owner oneTime authenticated =>
      apply isQueryBoundP_bind (n := 1) (m := 0)
      · exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_bound setup.source hmac
          (liftOld (old owner oneTime))
          (fun query current => by
            change ((fun result => (result.1, leave tailLens current result.2)) <$>
              OracleComp.liftComp (((old owner oneTime) query).run (enter tailLens current)) EntrySpec).IsQueryBoundP _ 0
            rw [isQueryBoundP_map_iff]
            exact lift_value_quiet _)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) 1
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_roots 9 _ _) _
      · intro middle _
        rw [finishHandler_post, isQueryBoundP_map_iff]
        exact lift_value_quiet _

/-- Beacon Word primitive routing on the tail: owner-local classical primitives sample with World uniform coins; ordinary KEM pool and encapsulation queries use the same early provider routing as the entry Accept kernel; the root primitive is unreachable on driver runs. -/
noncomputable def kernelBeacon (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (StateT (Tail n mlSource KemSK P) ProbComp)
  | .inl (.inl query) => simulateQ (fun coin => worldTail (.inl coin))
      (Prod.fst <$> (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)
  | .inl (.inr (.inr key)) => if exposed then fun before => (fun result => (result.1, { before with provider := result.2 })) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inr key))).run before.provider
    else StateT.lift (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | .inl (.inr query) => fun before => (fun result => (result.1, { before with provider := result.2 })) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr query)).run before.provider
  | .inr _ => pure .None

/-- The concrete Beacon agreement interpreter: the World request log, then the actual Beacon Word primitive routing. -/
noncomputable def agreementTail (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp) := fun query before =>
  (simulateQ (kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run
      { before with world := { before.world with requests :=
        before.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }

/-- The entry-state Beacon agreement interpreter, lifted without value requests. -/
noncomputable def agreementOld (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)) :=
  liftOld (agreementTail setup selected pairs publicKey challenge exposed owner oneTime)

/-- The concrete Beacon agreement interpreter satisfies the driver frame law against the same tail-level interpreter. -/
theorem finish_frame (source : FixedHkdfSha512NoSaltSource) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    OtherFrame source (tailLens (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P))
      (agreementOld setup selected pairs publicKey challenge exposed owner oneTime)
      (agreementTail setup selected pairs publicKey challenge exposed owner oneTime) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld_frame source _

/-- From the literal cold entry state (empty entry table and histories) the real entry service starts at the empty table, and the entry Finish is the image of the memo Finish from the cold memo; no coupling premise remains. -/
theorem finish_cold (hmac : HmacSha512)
    (old : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (roots : Roots)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : RegistrationServerRootCompiler.Local n)
    (beacons : RegistrationNativeBeaconFrontend.State mlSource) (parsedAccepts : Nat)
    (platform : P) (provider : RegistrationNativeSecretWordKemProvider.State KemSK) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl setup.source)
        ((finish hmac old setup wire index packet).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold control pin consumed world beacons
            parsedAccepts platform provider))).run (∅, 0) =
      (fun result => ((result.1, glue setup.source tailLens
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold control pin consumed world beacons
            parsedAccepts platform provider)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots) result.2),
          table setup.source result.2.1.cache)) <$>
        (memoFinish hmac old setup wire index packet).run
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots,
            tail (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold control pin consumed world
              beacons parsedAccepts platform provider)) :=
  finish_real hmac old setup wire index packet _ _ 0
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold_wellFormed setup.source hmac roots
      control pin consumed world beacons parsedAccepts platform provider).2.1


/-! ### Source-value dependency guards -/

#guard_full_output_values finish excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.restore,
  RegistrationBeaconRecordExecutor.begin, RegistrationNativeBeaconFrontend.record]
#guard_full_output_values finish includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup,
  RegistrationBeaconSeed.program, RegistrationBeaconChargedNative.read, RegistrationResponseExecutor.begin,
  RegistrationNativePlatformBeaconFinish.install, PqxdhRecordLiftWorld.effects]
#guard_full_output_values finishHandler excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source]
#guard_full_output_values agreementOld excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]
#guard_full_output_values agreementOld includes [RegistrationNativeSecretWordKemEarly.early,
  RegistrationNativeKemBackend.beaconOther, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]
#guard_full_output_values finish_real includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_real,
  RegistrationBeaconChargedNative.controller, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup_known]
#guard_full_output_values finish_wellFormed includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_wellFormed]
#guard_full_output_values finish_bound includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_bound,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.choiceTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.choiceTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.activeTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.activeTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.descriptor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postRootTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postRootTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.post_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.kernelBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.kernelBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_cold
