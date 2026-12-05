-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Original designation and accepted known-log facts convert actual hidden successful-entry trace coverage into physical slot presence. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}


open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)

/-- The only successful native events needed by the slot-presence observer cut. -/
def TraceSuccessful (transcript : List RegistrationNativeInterface.Entry) : Handle → Prop
  | .peer keyId => ∃ session payload response, BuildEntry transcript session payload response ∧ response.keyId = keyId
  | .owner owner => ∃ index raw, FinishEntry transcript index owner raw

/-- Original designation implies an actual successful native entry, using only the actual erased-transcript consistency equality. It does not impose a successful-send condition. -/
theorem designated_trace_success {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (transcript : List RegistrationNativeInterface.Entry) (legacy : List PqxdhDeploymentInterface.Entry)
    (consistent : legacy = transcript.map RegistrationNativeInterface.Entry.erase)
    (handle : Handle) (session owner : Nat)
    (designated : PqxdhDeploymentTranscript.designate crypto codec serverKeyId legacy handle = some (session, owner)) :
    TraceSuccessful transcript handle := by
  cases handle with
  | peer keyId =>
    obtain ⟨response, raw, accepted, keys, linked, _⟩ :=
      PqxdhDeploymentTranscript.designate_peer crypto codec serverKeyId keyId legacy session owner designated
    obtain ⟨same, payload, built⟩ := linkOf_build legacy keyId (session, response) linked
    exact ⟨session, payload, response, erased_build transcript session payload response (consistent ▸ built), same⟩
  | owner index =>
    obtain ⟨_, _, pin, raw, ciphertext, published, pqKey, _, finished, _⟩ :=
      PqxdhDeploymentTranscript.designate_owner crypto codec serverKeyId legacy index session owner designated
    obtain ⟨position, found⟩ := erased_finish transcript index raw (consistent ▸ finished)
    exact ⟨position, raw, found⟩

/-- A successful native witness has actual physical trace presence whenever the SAME accepted known log supplies its unique anchored computed slot. This is a local deterministic rule, not a final caller certificate. -/
theorem trace_presence_of_bridges (transcript : List RegistrationNativeInterface.Entry)
    (entry : State n mlSource KemSK P) (finalState : EA n mlSource KemSK P) (log : Log n)
    (slots : Handle → Option (Slot n)) (handle : Handle)
    (coverage : TraceEntryCoverage transcript log slots)
    (peer : ∃ world, PeerBridge transcript log world) (owner : OwnerBridge transcript entry log)
    (anchored : ∀ install ∈ log, install.slot = slotOf true finalState.entry install.key)
    (successful : TraceSuccessful transcript handle) (present : (ghostSlots finalState log handle).isSome = true) :
    (slots handle).isSome = true := by
  obtain ⟨world, peer⟩ := peer
  apply trace_witness_present finalState log slots handle _ _ anchored present
  · cases handle with
    | peer keyId =>
      obtain ⟨session, payload, response, built, same⟩ := successful
      simpa only [same] using coverage.1 session payload response built
    | owner index =>
      obtain ⟨position, raw, finished⟩ := successful
      exact coverage.2 position index raw finished
  · intro first firstMember second secondMember firstHandle secondHandle
    cases handle with
    | peer keyId => exact peer.unique first firstMember second secondMember keyId firstHandle secondHandle
    | owner index =>
      exact countP_le_one_eq (fun install : Install n => decide (install.handle = .owner index)) log (owner.unique index)
        first second firstMember secondMember (by simpa only [decide_eq_true_eq] using firstHandle)
        (by simpa only [decide_eq_true_eq] using secondHandle)


/-- Canonical LR eligibility gives the original designation of every actually admitted test, including failed sends. The session and Accept ordinal keep their distinct coordinates. -/
theorem lr_designated_scan {Value : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value)
    (target : Fin budget.accept × Fin budget.capacity) (inner : Value × RegistrationNativeLedger.State)
    (eligible : RegistrationNativeLorCanonical.j crypto wire serverKeyId budget filter target inner = true)
    (before entry after handle left right)
    (split : inner.2.ledger.transcript = before ++ entry :: after)
    (query : entry.query = .inr (.test handle left right))
    (admitted : PqxdhRecordLiftIdeal.AdmittedTest crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId before handle left right) :
    ∃ session raw, RegistrationNativePublicObservation.firstAccept wire session
      (inner.2.transcript.map RegistrationNativeLedgerHiding.view) = some (target.1.val, raw) ∧
      PqxdhDeploymentTranscript.designate crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId inner.2.ledger.transcript handle =
        some (session, target.2.val) := by
  have good : RegistrationNativeLorCanonical.GoodAt crypto wire serverKeyId budget filter target inner := of_decide_eq_true eligible
  obtain ⟨session, raw, held, scanned⟩ := good.1
  exact ⟨session.val, raw, scanned, RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some crypto _ serverKeyId budget _
    handle (session, target.2) (held.2.2 before entry after handle left right split query admitted)⟩

/-- The actual APP selector yields the same claimed fresh handle's designation, without any LR/test or guessed-message premise. -/
theorem app_designated_scan {Value : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKeyId : U64) (budget : PqxdhDeploymentInterface.Budget) (claim : Value → Option (Nat × Pqxdh.Bytes))
    (target : RegistrationNativeCanonicalSelector.Target budget) (value : Value) (ledger : RegistrationNativeLedger.State)
    (consistent : RegistrationNativeLedger.Consistent ledger)
    (chosen : RegistrationNativeCanonicalSelector.selected crypto wire serverKeyId budget claim target value ledger = true)
    (index : Nat) (guess : Pqxdh.Bytes) (entry : PqxdhDeploymentSecrecy.FreshEntry)
    (claimed : claim value = some (index, guess)) (fresh : ledger.ledger.fresh[index]? = some entry) :
    ∃ session raw, RegistrationNativePublicObservation.firstAccept wire session
        (ledger.transcript.map RegistrationNativeLedgerHiding.view) = some (target.1.val, raw) ∧
      PqxdhDeploymentTranscript.designate crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId
        ledger.ledger.transcript entry.handle = some (session, target.2.val) := by
  have picked : RegistrationNativeCanonicalSelector.chooseLedger crypto wire serverKeyId budget ((claim value).map Prod.fst)
      ledger = some target := of_decide_eq_true chosen
  rw [RegistrationNativeCanonicalSelector.choose_literal crypto wire serverKeyId budget _ ledger consistent, claimed] at picked
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_eq_some_iff] at picked
  obtain ⟨claimedIndex, sameIndex, claimedEntry, located, selection, designated, first, scanned, final⟩ := picked
  obtain rfl := Option.some.inj sameIndex
  rw [fresh] at located
  obtain rfl := Option.some.inj located
  split at final
  · simp only [Option.some.injEq] at final
    subst final
    exact ⟨selection.1.val, first.2, scanned,
      RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some crypto _ serverKeyId budget _ entry.handle
        selection designated⟩
  · cases final

section Known
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {ι : Type} {base : OracleSpec ι}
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
/-- The accepted known marginal supplies all unique-log and anchoring inputs internally at the actual supported outcome. The physical trace is still that of the hidden source run. -/
theorem known_log_trace_presence {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Fin budget.accept × Fin budget.capacity)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (supported : some finished ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world))
    (slots : Handle → Option (Slot n)) (handle : Handle)
    (coverage : TraceEntryCoverage finished.2.1.2.transcript finished.2.2.2 slots)
    (successful : TraceSuccessful finished.2.1.2.transcript handle)
    (present : (ghostSlots finished.2.2.1 finished.2.2.2 handle).isSome = true) :
    (slots handle).isSome = true := by
  have free := OracleComp.support_simulateQ_run'_subset
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) _ (initialAttempts n).world supported
  have anchors := ghost_work_anchored configuration bounds first second budget previous ensureInit identityIndex serverKeyId bounded target
    (some finished) free finished.1 finished.2.1 finished.2.2 rfl
  rw [StateT.run'_eq, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have peers := ghost_peer_bridge configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route target (initialAttempts n).world actual called finished same
  have owners := ghost_owner_bridge configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route target (initialAttempts n).world actual called finished same
  exact trace_presence_of_bridges finished.2.1.2.transcript finished.2.2.1.entry finished.2.2.1 finished.2.2.2 slots handle
    coverage peers owners (fun install member => (anchors install member).2) successful present

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual hidden traced outcome has an actual accepted known outcome with the SAME public value/ledger and exact log. Successful-history coverage therefore carries to that known-log cut without recovering or choosing a log. -/
theorem hidden_known_trace_cut {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (result)
    (supported : result ∈ support ((simulateQ (tracedWorld setup (CborRawCanonicalBuild.canonical codec) route)
      (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId (slotOf true) target)).run
      ((fun _ => none), (initialAttempts n).world)))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (found : result.1 = some finished) :
    ∃ known, some known ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world) ∧
      known.2.1 = finished.2.1 ∧ known.2.2.2 = finished.2.2.2 ∧
      ghostSlots known.2.2.1 known.2.2.2 = ghostSlots finished.2.2.1 finished.2.2.2 ∧
      TraceEntryCoverage known.2.1.2.transcript known.2.2.2 result.2.1 := by
  have held := ghost_hidden_trace_history configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    (CborRawCanonicalBuild.canonical codec) route (fun _ => none) (initialAttempts n).world rfl target result supported finished found
  have original := traced_world_original_support setup (CborRawCanonicalBuild.canonical codec) route _ (fun _ => none)
    (initialAttempts n).world result supported
  have projected : result.1 ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route)
      (ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId (slotOf true) target)).run'
        (initialAttempts n).world) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨(result.1, result.2.2), original, rfl⟩
  obtain ⟨known, knownSupport, frames⟩ := ghost_hidden_frame_supported configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId (CborRawCanonicalBuild.canonical codec) route target result.1 projected
  rw [found] at frames
  cases known with
  | none => simp only [decoratedFrame, Option.map_none, Option.map_some, reduceCtorEq] at frames
  | some known =>
    have shared := Option.some.inj frames
    have sameInner := congrArg (fun result => result.2.1) shared
    have sameLog := congrArg (fun result => result.2.2.2) shared
    change known.2.1 = finished.2.1 at sameInner
    change known.2.2.2 = finished.2.2.2 at sameLog
    have slotMap := congrArg (fun result => ghostSlots result.2.2.1 result.2.2.2) shared
    change ghostSlots known.2.2.1 known.2.2.2 = ghostSlots finished.2.2.1 finished.2.2.2 at slotMap
    refine ⟨known, knownSupport, sameInner, sameLog, slotMap, ?_⟩
    simpa only [sameInner, sameLog] using held.1


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A supported known outcome is the result of an actual supported known ghost view. This uses exact result-source equality and forward map support, retaining its already actual log. -/
theorem known_ghost_view_support {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (supported : some finished ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world)) :
    ∃ view, view ∈ support (ghostReal setup (CborRawCanonicalBuild.canonical codec) route
      (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)) ∧
      view.result = some (finished.1, finished.2.1, finished.2.2.1) ∧ view.slots = ghostSlots finished.2.2.1 finished.2.2.2 := by
  have observed : some finished ∈ support (RegistrationNativeRecordPackage.View.result <$>
      RegistrationNativeRecordViewCrypto.real setup (CborRawCanonicalBuild.canonical codec) route
        (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)) := by
    rw [RegistrationNativeRecordViewCrypto.real_result_source, RegistrationNativeRecordPackage.actual]
    simpa only [StateT.run'_eq, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl, initialAttempts] using supported
  rw [support_map] at observed
  obtain ⟨real, member, same⟩ := observed
  refine ⟨ghostView real, ?_, ?_, ?_⟩
  · rw [ghostReal, support_map]
    exact ⟨real, member, rfl⟩
  · change eraseOutcome real.result = _
    rw [same]
    rfl
  · simp only [ghostView, same]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual wrapped known run supplies transcript consistency internally. No final caller consistency premise is added. -/
theorem known_finished_consistent {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (supported : some finished ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route)
      (ghostWork (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target)).run' (initialAttempts n).world)) :
    RegistrationNativeLedger.Consistent finished.2.1.2 := by
  have free := OracleComp.support_simulateQ_run'_subset
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) _ (initialAttempts n).world supported
  obtain ⟨initial, wrapped⟩ := ghost_ledger configuration bounds first second budget previous ensureInit identityIndex serverKeyId target finished free
  exact RegistrationNativeLedger.wrap_consistent _ _ _ bounds _ (finished.2.1.1.1, finished.2.1.2) wrapped


local notation "cap" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecB" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
local notation "codecD" => CborRawCanonicalBuild.canonical codecB
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- On every actual hidden traced completion, canonical LR eligibility supplies physical slot presence for EVERY admitted test handle, including failed sends. All source/trace/designation inputs are derived internally; only the original bounded premise remains. -/
theorem hidden_lr_trace_presence
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (target : Fin budget.accept × Fin budget.capacity)
    (result)
    (supported : result ∈ support ((simulateQ (tracedWorld setup codecD routeD)
      (ghostWorkWith (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId (slotOf true) target)).run
      ((fun _ => none), (initialAttempts cap).world)))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA cap source KemSK P × Log cap))
    (found : result.1 = some finished)
    (eligible : RegistrationNativeLorCanonical.j setup.source.crypto canonical serverKeyId budget filter target finished.2.1 = true) :
    RegistrationNativeLorCanonical.OnTests setup.source.crypto canonical serverKeyId finished.2.1.2.ledger.transcript
      (fun handle => (ghostSlots finished.2.2.1 finished.2.2.2 handle).isSome = true ∧
        (result.2.1 handle).isSome = true) := by
  obtain ⟨known, knownSupport, sameInner, _, slotMap, coverage⟩ := hidden_known_trace_cut configuration bounds first second budget previous
    (pure true) identityIndex serverKeyId codecB routeD target result supported finished found
  obtain ⟨view, member, viewResult, slots⟩ := known_ghost_view_support configuration bounds first second budget previous
    (pure true) identityIndex serverKeyId codecB routeD target known knownSupport
  have consistent := known_finished_consistent configuration bounds first second budget previous (pure true) identityIndex serverKeyId
    codecB routeD target known knownSupport
  intro before entry after handle left right split query admitted
  have knownEligible : RegistrationNativeLorCanonical.j setup.source.crypto canonical serverKeyId budget filter target known.2.1 = true := by
    simpa only [sameInner] using eligible
  have knownSplit : known.2.1.2.ledger.transcript = before ++ entry :: after := by simpa only [sameInner] using split
  obtain ⟨session, raw, scanned, designated⟩ := lr_designated_scan setup.source.crypto canonical serverKeyId budget filter target
    known.2.1 knownEligible before entry after handle left right knownSplit query admitted
  have present := RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_designated_present
    configuration bounds first second budget previous identityIndex serverKeyId bounded target view member
    (known.1, known.2.1, known.2.2.1) viewResult session raw handle scanned designated
  rw [slots] at present
  refine ⟨?_, ?_⟩
  · rw [← slotMap]
    exact present
  · exact known_log_trace_presence configuration bounds first second budget previous (pure true) identityIndex serverKeyId
      codecB routeD bounded target known knownSupport result.2.1 handle coverage
      (designated_trace_success setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) serverKeyId known.2.1.2.transcript
        known.2.1.2.ledger.transcript consistent handle session target.2.val designated) present

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- On every actual hidden traced completion, the APP selector's claimed fresh-entry handle has physical slot presence. This needs no LR/test gate or message-equals-guess condition and adds no caller presence certificate. -/
theorem hidden_app_trace_presence
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (target : Fin budget.accept × Fin budget.capacity)
    (result)
    (supported : result ∈ support ((simulateQ (tracedWorld setup codecD routeD)
      (ghostWorkWith (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId (slotOf true) target)).run
      ((fun _ => none), (initialAttempts cap).world)))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA cap source KemSK P × Log cap))
    (found : result.1 = some finished)
    (selected : RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
      finished.2.1.1 finished.2.1.2 = true)
    (index : Nat) (guess : Pqxdh.Bytes) (entry : PqxdhDeploymentSecrecy.FreshEntry)
    (claimed : claim finished.2.1.1 = some (index, guess)) (fresh : finished.2.1.2.ledger.fresh[index]? = some entry) :
    (ghostSlots finished.2.2.1 finished.2.2.2 entry.handle).isSome = true ∧ (result.2.1 entry.handle).isSome = true := by
  obtain ⟨known, knownSupport, sameInner, _, slotMap, coverage⟩ := hidden_known_trace_cut configuration bounds first second budget previous
    (pure true) identityIndex serverKeyId codecB routeD target result supported finished found
  obtain ⟨view, member, viewResult, slots⟩ := known_ghost_view_support configuration bounds first second budget previous
    (pure true) identityIndex serverKeyId codecB routeD target known knownSupport
  have consistent := known_finished_consistent configuration bounds first second budget previous (pure true) identityIndex serverKeyId
    codecB routeD target known knownSupport
  have knownSelected : RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
      known.2.1.1 known.2.1.2 = true := by simpa only [sameInner] using selected
  have knownClaim : claim known.2.1.1 = some (index, guess) := by simpa only [sameInner] using claimed
  have knownFresh : known.2.1.2.ledger.fresh[index]? = some entry := by simpa only [sameInner] using fresh
  obtain ⟨session, raw, _, designated⟩ := app_designated_scan setup.source.crypto canonical serverKeyId budget claim target
    known.2.1.1 known.2.1.2 consistent knownSelected index guess entry knownClaim knownFresh
  have present := RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_app_present
    configuration bounds first second budget previous identityIndex serverKeyId claim bounded target view member
    (known.1, known.2.1, known.2.2.1) viewResult knownSelected index guess entry knownClaim knownFresh
  rw [slots] at present
  refine ⟨?_, ?_⟩
  · rw [← slotMap]
    exact present
  · exact known_log_trace_presence configuration bounds first second budget previous (pure true) identityIndex serverKeyId
      codecB routeD bounded target known knownSupport result.2.1 entry.handle coverage
      (designated_trace_success setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) serverKeyId known.2.1.2.transcript
        known.2.1.2.ledger.transcript consistent entry.handle session target.2.val designated) present

end Known
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceSuccessful' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceSuccessful

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceSuccessful excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.designated_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.designated_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.designated_trace_success includes [BeaconcryptCore.Computational.PqxdhDeploymentTranscript.designate_owner]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_presence_of_bridges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_presence_of_bridges

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_presence_of_bridges includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_present]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lr_designated_scan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lr_designated_scan

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.lr_designated_scan includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_designated_scan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_designated_scan

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_designated_scan includes [BeaconcryptCore.Computational.RegistrationNativeCanonicalSelector.choose_literal]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_log_trace_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_log_trace_presence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_log_trace_presence includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_anchored]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_known_trace_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_known_trace_cut

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_known_trace_cut includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_trace_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_ghost_view_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_ghost_view_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_ghost_view_support includes [BeaconcryptCore.Computational.RegistrationNativeRecordViewCrypto.real_result_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_finished_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_finished_consistent

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_finished_consistent includes [BeaconcryptCore.Computational.RegistrationNativeLedger.wrap_consistent]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_lr_trace_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_lr_trace_presence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_lr_trace_presence includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_designated_present]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_app_trace_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_app_trace_presence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_app_trace_presence includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.ghost_app_present]
