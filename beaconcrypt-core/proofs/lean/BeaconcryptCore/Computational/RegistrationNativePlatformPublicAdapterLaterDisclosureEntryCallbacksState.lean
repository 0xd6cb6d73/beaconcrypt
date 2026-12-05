-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksOutput
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Entry-valued execution retains the actual frontend, full World, owner, platform and provider state. Atom entries share the original Message coordinate; roots and original root history are supplied only by mathematical source restoration. Actual memo transitions preserve the entry graph and coverage of retained and in-flight references. Whole callback factoring is a separate composition obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState
open PqxdhSecretInputKdf (HmacSha512 RootOutput extract expandRoot)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)

abbrev Entries := PqxdhCorrelatedExtractFamily.Message → Option Output

structure State (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
  world : RegistrationServerRootCompiler.Local n
  beacons : RegistrationNativeBeaconFrontend.State mlSource
  parsedAccepts : Nat
  platform : P
  provider : RegistrationNativeSecretWordKemProvider.State KemSK
  entries : Entries
  inFlight : List Key

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

noncomputable def lookup (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (entries : Entries) (key : Key) : Option Output :=
  match key.word with
  | .literal value => some (fromRoot source (expandRoot hmac (extract hmac (key.head.toList ++ value.toList))))
  | .atom => entries (message key)

def native (roots : Roots) (before : State n mlSource KemSK P) : RegistrationNativeKemServerState.State n mlSource :=
  ⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore roots before.front before.world,
    before.beacons, before.parsedAccepts⟩

def restore (roots : Roots)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (before : State n mlSource KemSK P) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := mlSource) (KemSK := KemSK) (P := P) :=
  ((native roots before, before.platform), (before.provider, history))

def Coupled (source : FixedHkdfSha512NoSaltSource) (cache : RootOracle.QueryCache) (entries : Entries) : Prop :=
  ∀ coordinate, entries coordinate = (cache coordinate).map (fromRoot source)

def WellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) : Prop :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac memo ∧
  Coupled source memo.cache before.entries ∧
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo before.front ∧
  ∀ key, key ∈ before.inFlight → key ∈ memo.used

def remember (key : Key) (output : Output) (before : State n mlSource KemSK P) : State n mlSource KemSK P :=
  { before with
    entries := match key.word with
      | .literal _ => before.entries
      | .atom => Function.update before.entries (message key) (some output)
    inFlight := key :: before.inFlight }

/-- Cache graph coupling and the actual memo receipt give the precise complete entry at any recorded reference. -/
theorem lookup_known (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (cache : RootOracle.QueryCache) (entries : Entries) (key : Key)
    (bytes : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue)
    (coupled : Coupled source cache entries)
    (known : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Known hmac cache key bytes) :
    lookup source hmac entries key = some (fromRoot source (RegistrationBoundSource.rootValue bytes)) := by
  cases kind : key.word
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Known, kind] at known
  case atom =>
    obtain ⟨root, cached, rfl⟩ := known
    simp [lookup, kind, coupled (message key), cached, Option.map_some,
      RegistrationBoundSource.rootValue, PqxdhRootTableInitialization.rootArray_bytes]
  case literal value =>
    subst bytes
    simp [lookup, kind, RegistrationBoundSource.rootValue, PqxdhRootTableInitialization.rootArray_bytes]

/-- Every actual root hit, fresh atom draw or literal computation preserves the exact Message-indexed entry graph. -/
theorem remember_coupled (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (key : Key) (cache : RootOracle.QueryCache) (before : State n mlSource KemSK P)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue × RootOracle.QueryCache)
    (prior : Coupled source cache before.entries)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac key).run cache)) :
    Coupled source result.2
      (remember key (fromRoot source (RegistrationBoundSource.rootValue result.1)) before).entries := by
  cases kind : key.word
  case atom =>
    cases found : cache (message key)
    case none =>
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_miss hmac key kind cache found,
        mem_support_bind_iff] at supported
      simp only [mem_support_pure_iff] at supported
      obtain ⟨value, _sampled, rfl⟩ := supported
      intro coordinate
      by_cases same : coordinate = message key
      all_goals simp [remember, kind, same, OracleSpec.QueryCache.cacheQuery_of_ne, prior coordinate,
        RegistrationBoundSource.rootValue, PqxdhRootTableInitialization.rootArray_bytes]
      all_goals subst coordinate
      all_goals exact ⟨value, OracleSpec.QueryCache.cacheQuery_self cache (message key) value, rfl⟩
    case some root =>
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit hmac key kind cache root found,
        mem_support_pure_iff] at supported
      cases supported
      intro coordinate
      by_cases same : coordinate = message key
      all_goals simp [remember, kind, same, prior coordinate,
        RegistrationBoundSource.rootValue, PqxdhRootTableInitialization.rootArray_bytes]
      all_goals subst coordinate
      all_goals exact ⟨root, found, rfl⟩
  case literal value =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, kind,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    simpa only [remember, kind] using prior

/-- Actual memo extension covers the new in-flight reference and preserves every older live reference. -/
theorem remember_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (key : Key) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue × RootOracle.QueryCache)
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac key).run memo.cache)) :
    WellFormed source hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo key result)
      (remember key (fromRoot source (RegistrationBoundSource.rootValue result.1)) before) := by
  refine ⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated_valid
    hmac key memo result prior.1 supported,
    remember_coupled source hmac key memo.cache before result prior.2.1 supported, ?_, ?_⟩
  all_goals intro previous recorded
  · exact List.mem_cons_of_mem key (prior.2.2.1 previous recorded)
  · exact List.mem_cons.mpr ((List.mem_cons.mp recorded).imp id (prior.2.2.2 previous))

/-- Every reference recorded by the actual memo has its exact complete entry available. -/
theorem reference_available (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (key : Key)
    (prior : WellFormed source hmac memo before) (recorded : key ∈ memo.used) :
    lookup source hmac before.entries key = some (fromRoot source (RegistrationBoundSource.rootValue (memo.roots key))) := by
  exact lookup_known source hmac memo.cache before.entries key (memo.roots key) prior.2.1 (prior.1 key recorded)

/-- Every actual live one-use token is covered; availability is derived from the maintained invariant. -/
theorem live_available (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (prior : WellFormed source hmac memo before) (live : some ready ∈ before.front.sessions) :
    lookup source hmac before.entries ready.reference =
      some (fromRoot source (RegistrationBoundSource.rootValue (memo.roots ready.reference))) := by
  exact reference_available source hmac memo before ready.reference prior (prior.2.2.1 ready live)

/-- Every in-flight reference is covered, including values moved out of the live handle store. -/
theorem inFlight_available (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (key : Key)
    (prior : WellFormed source hmac memo before) (active : key ∈ before.inFlight) :
    lookup source hmac before.entries key = some (fromRoot source (RegistrationBoundSource.rootValue (memo.roots key))) := by
  exact reference_available source hmac memo before key prior (prior.2.2.2 key active)

/-- Unequal symbolic keys with one atom Message coordinate read the same entry; no injectivity is assumed. -/
theorem atom_alias (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (entries : Entries) (left right : Key)
    (leftAtom : left.word = .atom) (rightAtom : right.word = .atom)
    (same : message left = message right) :
    lookup source hmac entries left = lookup source hmac entries right := by
  simp only [lookup, leftAtom, rightAtom, same]

/-- A later actual root lookup cannot rewrite the full native restoration of older live tokens. -/
theorem remember_native (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (key : Key) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue × RootOracle.QueryCache)
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac key).run memo.cache)) :
    native (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo key result).roots
      (remember key (fromRoot source (RegistrationBoundSource.rootValue result.1)) before) =
      native memo.roots before := by
  apply congrArg (fun front => (⟨front, before.beacons, before.parsedAccepts⟩ :
    RegistrationNativeKemServerState.State n mlSource))
  apply RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore memo
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo key result)
    (fun _ : Unit => before.world) before.front prior.2.2.1
  exact fun previous recorded => RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.roots_stable
    hmac memo.roots key previous memo.cache result (prior.1 previous recorded) supported

/-- Entry bookkeeping preserves every restored World, platform, provider and supplied original-history coordinate. -/
theorem remember_restore (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (key : Key) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue × RootOracle.QueryCache)
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac key).run memo.cache)) :
    restore (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo key result).roots history
      (remember key (fromRoot source (RegistrationBoundSource.rootValue result.1)) before) =
      restore memo.roots history before := by
  exact congrArg (fun client => ((client, before.platform), (before.provider, history)))
    (remember_native source hmac key memo before result prior supported)

/-- Literal cold frontend initialization retains every actual non-reference source coordinate. -/
def cold (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : RegistrationServerRootCompiler.Local n)
    (beacons : RegistrationNativeBeaconFrontend.State mlSource) (parsedAccepts : Nat)
    (platform : P) (provider : RegistrationNativeSecretWordKemProvider.State KemSK) : State n mlSource KemSK P :=
  ⟨⟨control, pin, consumed, [], ()⟩, world, beacons, parsedAccepts, platform, provider, (fun _ => none), []⟩

/-- Actual empty entry and reference histories establish the invariant for arbitrary remaining source state. -/
theorem cold_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) (roots : Roots)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : RegistrationServerRootCompiler.Local n)
    (beacons : RegistrationNativeBeaconFrontend.State mlSource) (parsedAccepts : Nat)
    (platform : P) (provider : RegistrationNativeSecretWordKemProvider.State KemSK) :
    WellFormed source hmac (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots)
      (cold control pin consumed world beacons parsedAccepts platform provider) := by
  simp [WellFormed, cold, Coupled,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced]

/-- Consume the original one-use handle and keep its returned reference covered during the following callback. -/
def take (handle : Nat) (before : State n mlSource KemSK P) :
    Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Server × State n mlSource KemSK P :=
  let moved := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front
  (moved.1, { before with
    front := moved.2
    inFlight := match moved.1 with | none => before.inFlight | some ready => ready.reference :: before.inFlight })

/-- Every actual handle result retains full entry coverage, including the reference moved out of the live store. -/
theorem take_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (handle : Nat) (prior : WellFormed source hmac memo before) :
    WellFormed source hmac memo (take handle before).2 := by
  have kept := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take memo handle before.front prior.2.2.1
  refine ⟨prior.1, prior.2.1, kept.1, ?_⟩
  intro key active
  cases moved : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front).1
  all_goals simp only [take, moved, List.mem_cons] at active
  case none => exact prior.2.2.2 key active
  case some ready =>
    exact active.elim (fun same => same.symm ▸ kept.2 ready moved) (prior.2.2.2 key)

/-- Lift the original pure SDK take to the entire source state without dropping other coordinates. -/
def sourceTake (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := mlSource) (KemSK := KemSK) (P := P)) :
    Option peer.ConsumedRegistration × RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := mlSource) (KemSK := KemSK) (P := P) :=
  let moved := RegistrationServerSdkSource.take handle before.1.1.server
  (moved.1, (({ before.1.1 with server := moved.2 }, before.1.2), before.2))

/-- One-use handle consumption is the actual SDK transition on the complete restored source state. -/
theorem take_source (roots : Roots) (handle : Nat) (before : State n mlSource KemSK P)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) :
    Prod.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token roots))
      (restore roots history) (take handle before) = sourceTake handle (restore roots history before) := by
  exact congrArg (fun moved : Option peer.ConsumedRegistration × RegistrationServerFrontendCompiler.State n =>
    (moved.1, (((⟨moved.2, before.beacons, before.parsedAccepts⟩ : RegistrationNativeKemServerState.State n mlSource),
      before.platform), (before.provider, history))))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source roots
      (fun _ : Unit => before.world) handle before.front)

/-- Retain the original root-free token through the actual replay-aware store operation. -/
def retain (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n mlSource KemSK P) : RustM (Option Nat × State n mlSource KemSK P) :=
  match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front with
  | .fail error => .fail error
  | .div => .div
  | .ok (handle, front) => .ok (handle, { before with front := front })

/-- A covered in-flight capability can enter persistent storage on every actual replay/retention result. -/
theorem retain_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (prior : WellFormed source hmac memo before) (active : ready.reference ∈ before.inFlight) :
    match retain ready before with | .ok (_, after) => WellFormed source hmac memo after | _ => True := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front
  all_goals simp only [retain, actual]
  case ok returned =>
    have kept := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain memo ready before.front
      (.ok returned) prior.2.2.1 (prior.2.2.2 ready.reference active) actual
    rcases returned with ⟨handle, front⟩
    exact ⟨prior.1, prior.2.1, kept, prior.2.2.2⟩


/-- Execute actual retention with the original unchanged state on Rust failure or divergence. -/
def retained (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    StateT (State n mlSource KemSK P) ProbComp (RustM (Option Nat)) := fun before =>
  match retain ready before with
  | .fail error => pure (.fail error, before)
  | .div => pure (.div, before)
  | .ok (handle, after) => pure (.ok handle, after)

/-- The actual native SDK retention lifted to the complete original source state. -/
noncomputable def sourceRetained (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (ready : agreement.ServerAgreement) :
    StateT (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := mlSource) (KemSK := KemSK) (P := P)) ProbComp (RustM (Option Nat)) := fun before =>
  (fun result => (result.1, (({ before.1.1 with server := result.2 }, before.1.2), before.2))) <$>
    (RegistrationServerNativeSource.retain created ready).run before.1.1.server

/-- Exact replay-aware native retention preserves all restored frontend, World, owner, platform, provider and history coordinates. -/
theorem retain_source (roots : Roots) (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (before : State n mlSource KemSK P)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) :
    Prod.map id (restore roots history) <$> (retained ready).run before =
      (sourceRetained created (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native roots ready)).run
        (restore roots history before) := by
  have base := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain roots
    (fun _ : Unit => before.world) ready before.front created
  simp only [sourceRetained, StateT.run]
  simp only [restore, native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore]
  simp only [StateT.run] at base
  rw [← base, Functor.map_map]
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front
  all_goals simp [retained, retain, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained,
    actual, restore, native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore]

#guard_full_output_values remember_coupled includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_miss,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit]
#guard_full_output_values remember_wellFormed includes [remember_coupled,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated_valid]
#guard_full_output_values reference_available includes [lookup_known]
#guard_full_output_values remember_native includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.roots_stable]
#guard_full_output_values take_source includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source]
#guard_full_output_values take_wellFormed includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take]
#guard_full_output_values retain_source includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain,
  RegistrationServerNativeSource.retain]
#guard_full_output_values retain_wellFormed includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain]
#guard_full_output_values lookup includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message,
  PqxdhServerAuthKeySchedule.fromRoot]
#guard_full_output_values remember excludes [native, restore, sourceTake, sourceRetained,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]
#guard_full_output_values take excludes [native, restore, sourceTake, sourceRetained,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]
#guard_full_output_values retained excludes [native, restore, sourceTake, sourceRetained,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.Entries' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.Entries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.Coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.Coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.WellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.WellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.reference_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.reference_available

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.live_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.live_available

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.inFlight_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.inFlight_available

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.atom_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.atom_alias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.sourceTake' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.sourceTake

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.sourceRetained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.sourceRetained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain_source
