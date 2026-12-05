-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt
import BeaconcryptCore.Computational.RegistrationNativeParsedTarget
/-! Successful public creation, bundle and acceptance receipts identify the exact typed callback on the same actual carrier. Malformed and rejected raw attempts remain in the public transcript but contribute no successful receipt. Successful session handles remain distinct from parsed acceptance ordinals. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation
open BeaconcryptCore.Refinement
open RegistrationNativeRawAdapter (TypedSpec resultOption)
open RegistrationNativePlatformPublicAdapterTypedAudit (Audit)
variable {S : Type}

inductive Receipt where
  | create (owner : Nat)
  | bundle (owner : Nat) (bytes : Pqxdh.Bytes)
  | accept (packet : registration.InitPacket) (session : Nat)

def typedReceipt : (query : TypedSpec.Domain) → TypedSpec.Range query → Option Receipt
  | .inr (.create _ _ _), .ok (some owner) => some (.create owner)
  | .inr (.bundle owner), .ok (some bytes) => some (.bundle owner bytes)
  | .inr (.accept packet), .ok (some session) => some (.accept packet session)
  | _, _ => none

def rawReceipt (wire : RegistrationNativeWire.Wire) :
    (query : RegistrationNativeInterface.Spec.Domain) → RegistrationNativeInterface.Spec.Range query → Option Receipt
  | .inr (.create _ _ _), some owner => some (.create owner)
  | .inr (.bundle owner), some bytes => some (.bundle owner bytes)
  | .inr (.accept bytes), some session => (RegistrationNativeWire.readInit wire bytes).map fun packet => .accept packet session
  | _, _ => none

def typedReceipts (audit : Audit TypedSpec S) : List Receipt :=
  audit.calls.filterMap fun call => typedReceipt call.query call.reply

theorem typed_update (failure : ∀ query, TypedSpec.Range query → S → Prop)
    (query : TypedSpec.Domain) (before after : S) (reply : TypedSpec.Range query) (audit : Audit TypedSpec S) :
    typedReceipts (RegistrationNativePlatformPublicAdapterTypedAudit.update failure query before reply after audit) =
      typedReceipts audit ++ (typedReceipt query reply).toList := by
  simp only [typedReceipts, RegistrationNativePlatformPublicAdapterTypedAudit.update, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  cases typedReceipt query reply <;> rfl

/-- A raw zero-or-one typed callback contributes exactly its public successful receipt, including all failed parser and Rust branches. -/
theorem raw_step (wire : RegistrationNativeWire.Wire)
    (implementation : QueryImpl TypedSpec (StateT S ProbComp))
    (failure : ∀ query, TypedSpec.Range query → S → Prop)
    (query : RegistrationNativeInterface.Spec.Domain) (before : S × Audit TypedSpec S) :
    (fun result => (result, typedReceipts result.2.2)) <$>
      (RegistrationNativeRawAdapter.handler wire
        (RegistrationNativePlatformPublicAdapterTypedAudit.handler implementation failure) query).run before =
    (fun result => (result, typedReceipts before.2 ++ (rawReceipt wire query result.1).toList)) <$>
      (RegistrationNativeRawAdapter.handler wire
        (RegistrationNativePlatformPublicAdapterTypedAudit.handler implementation failure) query).run before := by
  rw [RegistrationNativePlatformPublicAdapterTypedAuditRaw.query]
  cases query with
  | inl coin =>
    simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form,
      RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, Functor.map_map]
    congr 1
    funext result
    simp only [Prod.map, id_eq, typed_update, typedReceipt, rawReceipt]
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      cases edParsed : PqxdhDeploymentInterface.parsePin edPin <;>
        cases mlParsed : RegistrationNativeWire.parseMldsaPin mlPin <;>
        simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, edParsed, mlParsed]
      all_goals first
        | (solve | simp only [map_pure, rawReceipt, Option.toList_none, List.append_nil])
        | (simp only [RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, Functor.map_map]
           congr 1
           funext result
           rcases result with ⟨reply, after⟩
           simp only [Prod.map, id_eq, typed_update]
           cases reply with
           | fail error | div => rfl
           | ok value => cases value <;> rfl)
    | accept bytes =>
      cases parsed : RegistrationNativeWire.readInit wire bytes <;>
        simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, parsed]
      · simp only [map_pure, rawReceipt, Option.toList_none, List.append_nil]
      · simp only [RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, Functor.map_map]
        congr 1
        funext result
        rcases result with ⟨reply, after⟩
        simp only [Prod.map, id_eq, typed_update]
        cases reply with
        | fail error | div => rfl
        | ok value => cases value <;> simp only [typedReceipt, rawReceipt, resultOption, parsed, Option.map]
    | bundle owner =>
      simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form,
        RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, Functor.map_map]
      congr 1
      funext result
      rcases result with ⟨reply, after⟩
      simp only [Prod.map, id_eq, typed_update]
      cases reply with
      | fail error | div => rfl
      | ok value => cases value <;> rfl
    | _ =>
      simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form,
        RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, Functor.map_map]
      congr 1
      funext result
      simp only [Prod.map, id_eq, typed_update, typedReceipt, rawReceipt]

/-- The receipt identity holds on every supported raw result, retaining that exact Rust callback poststate. -/
theorem raw_supported (wire : RegistrationNativeWire.Wire)
    (implementation : QueryImpl TypedSpec (StateT S ProbComp))
    (failure : ∀ query, TypedSpec.Range query → S → Prop)
    (query : RegistrationNativeInterface.Spec.Domain) (before : S × Audit TypedSpec S)
    (result : RegistrationNativeInterface.Spec.Range query × (S × Audit TypedSpec S))
    (supported : result ∈ support
      ((RegistrationNativeRawAdapter.handler wire
        (RegistrationNativePlatformPublicAdapterTypedAudit.handler implementation failure) query).run before)) :
    typedReceipts result.2.2 = typedReceipts before.2 ++ (rawReceipt wire query result.1).toList := by
  have reached : (result, typedReceipts result.2.2) ∈ support
      ((fun result => (result, typedReceipts result.2.2)) <$>
        (RegistrationNativeRawAdapter.handler wire
          (RegistrationNativePlatformPublicAdapterTypedAudit.handler implementation failure) query).run before) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [raw_step, support_map] at reached
  obtain ⟨other, _, same⟩ := reached
  have identical : other = result := congrArg Prod.fst same
  cases identical
  exact (congrArg Prod.snd same).symm

def publicReceipt (wire : RegistrationNativeWire.Wire) :
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry → Option Receipt
  | ⟨.inl (.inr (.create _ _ _)), some owner⟩ => some (.create owner)
  | ⟨.inl (.inr (.bundle owner)), some bytes⟩ => some (.bundle owner bytes)
  | ⟨.inl (.inr (.accept raw)), some session⟩ =>
    (RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice raw)).map fun packet => .accept packet session
  | _ => none

def publicReceipts (wire : RegistrationNativeWire.Wire)
    (entries : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry) : List Receipt :=
  entries.filterMap (publicReceipt wire)

def nativeReply (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterInterface.Spec.Range query →
      RegistrationNativeInterface.Spec.Range (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) := by
  cases query with
  | inl coin => exact id
  | inr command => exact id

theorem ordinary_receipt (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query) :
    publicReceipt wire ⟨.inl query, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query reply⟩ =
      rawReceipt wire (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) (nativeReply query reply) := by
  cases query with
  | inl coin => rfl
  | inr command =>
    cases command <;> first | rfl | (cases reply <;> rfl)

/-- A successful raw acceptance designation preserves the exact decoded packet and successful session handle. -/
theorem accept_entry (wire : RegistrationNativeWire.Wire)
    (entry : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (raw : Pqxdh.Bytes) (session : Nat) (packet : registration.InitPacket)
    (designated : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry entry =
      some ⟨.inl (.inr (.accept raw)), some session⟩)
    (parsed : RegistrationNativeWire.readInit wire raw = some packet) :
    publicReceipt wire entry = some (.accept packet session) := by
  rcases entry with ⟨query, reply⟩
  cases query with
  | inl query =>
    cases query with
    | inl coin => cases designated
    | inr command =>
      cases command <;> cases designated
      simp only [publicReceipt, parsed, Option.map]
  | inr query => cases query; cases designated

/-- The broad public acceptOf selector reaches the typed successful-receipt projection without confusing the session with a raw or parsed attempt index. -/
theorem accepted_mem (wire : RegistrationNativeWire.Wire)
    (entries : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry)
    (raw : Pqxdh.Bytes) (session : Nat) (packet : registration.InitPacket)
    (accepted : PqxdhDeploymentTranscript.acceptOf
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix entries) session = some raw)
    (parsed : RegistrationNativeWire.readInit wire raw = some packet) :
    Receipt.accept packet session ∈ publicReceipts wire entries := by
  have member := PqxdhDeploymentKemTransfer.acceptOf_mem _ session raw accepted
  obtain ⟨entry, present, designated⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨entry, present, accept_entry wire entry raw session packet designated parsed⟩

/-- A projected accepted receipt has the exact packet and returned session of an actual typed audit entry. -/
theorem typed_accepted_mem (audit : Audit TypedSpec S) (packet : registration.InitPacket) (session : Nat)
    (member : Receipt.accept packet session ∈ typedReceipts audit) :
    ∃ before after, (⟨.inr (.accept packet), before, .ok (some session), after⟩ : RegistrationNativeStageTrace.Call TypedSpec S) ∈ audit.calls := by
  obtain ⟨call, present, same⟩ := List.mem_filterMap.mp member
  rcases call with ⟨query, before, reply, after⟩
  cases query with
  | inl coin => cases same
  | inr command =>
    cases command with
    | accept actual =>
      cases reply with
      | fail error | div => cases same
      | ok value => cases value with
        | none => cases same
        | some handle =>
          simp only [typedReceipt, Option.some.injEq, Receipt.accept.injEq] at same
          rcases same with ⟨rfl, rfl⟩
          exact ⟨before, after, present⟩
    | create edPin mlPin keyId | bundle owner =>
      cases reply with
      | fail error | div => cases same
      | ok value => cases value <;> cases same
    | _ => cases same

section Source
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec SourceSpec Spec Entry project)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (Base State baseHandler)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


/-- The actual SDK receipt internally identifies the same successful typed audit entries as the public raw return. -/
theorem public_step (query : OrdinarySpec.Domain) (before : Base (n := n) configuration created credential)
    (result : SourceSpec.Range query × Base (n := n) configuration created credential)
    (supported : result ∈ support ((baseHandler configuration created credential (.inl query)).run before)) :
    typedReceipts result.2.1.2 = typedReceipts before.1.2 ++
      (rawReceipt RegistrationNativeConcreteCodec.wire
        (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) (nativeReply query result.1)).toList := by
  have reached : (result.1, result.2.1) ∈ support
      (Prod.map id (RegistrationNativePlatformExtractedSdkPublic.project
        (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)) <$>
        (baseHandler configuration created credential (.inl query)).run before) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  unfold baseHandler at reached
  rw [RegistrationNativePlatformExtractedSdkPublic.query,
    RegistrationNativePlatformPublicAdapterAuditLowModel.public_query] at reached
  cases query with
  | inl coin =>
    exact raw_supported RegistrationNativeConcreteCodec.wire
      (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
      (RegistrationNativePlatformPublicAdapterAuditModel.failure credential)
      (.inl coin) before.1 (result.1, result.2.1) reached
  | inr command =>
    exact raw_supported RegistrationNativeConcreteCodec.wire
      (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
      (RegistrationNativePlatformPublicAdapterAuditModel.failure credential)
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) before.1 (result.1, result.2.1) reached

open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (ordinary challenge handler)
local notation "wire" => RegistrationNativeConcreteCodec.wire

/-- Equality of successful receipts, retaining all failures in the original public prefix. -/
def Corresponds (before : State (n := n) configuration created credential) : Prop :=
  publicReceipts wire before.2.1.transcript = typedReceipts before.1.1.2

/-- The selected challenge retains its public successful receipts at the exact frozen pre-Build native carrier. -/
def FrozenReceipts (before : State (n := n) configuration created credential) : Prop :=
  match before.2.1.selected with
  | none => True
  | some receipt => ∃ snapshot, before.2.2 = some snapshot ∧
    publicReceipts wire receipt.publicBefore = typedReceipts snapshot.1.2

/-- Every actual ordinary callback appends the same successful receipt on both the public and typed audit sides. -/
theorem ordinary_corresponds (query : OrdinarySpec.Domain)
    (before : State (n := n) configuration created credential)
    (safe : Corresponds configuration created credential before)
    (result : OrdinarySpec.Range query × State (n := n) configuration created credential)
    (supported : result ∈ support ((ordinary configuration created credential query).run before)) :
    Corresponds configuration created credential result.2 := by
  simp only [ordinary, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨sourceResult, reached, rfl⟩ := supported
  have law := public_step configuration created credential query before.1 sourceResult reached
  change publicReceipts wire
    (before.2.1.transcript ++ [⟨.inl query, project query sourceResult.1⟩]) = typedReceipts sourceResult.2.1.2
  rw [law, ← safe]
  simp only [publicReceipts, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  rw [ordinary_receipt]
  cases rawReceipt wire (RegistrationNativePlatformPublicAdapterInterface.nativeCore query)
    (nativeReply query sourceResult.1) <;> rfl

/-- Selected Build adds no designation receipt; refusal and every actual publication outcome preserve earlier successful designation. -/
theorem challenge_corresponds (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State (n := n) configuration created credential)
    (safe : Corresponds configuration created credential before)
    (result : Option PqxdhServerRegistrationPublication.Response × State (n := n) configuration created credential)
    (supported : result ∈ support ((challenge configuration created credential bit session left right).run before)) :
    Corresponds configuration created credential result.2 := by
  unfold challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map, Set.mem_image] at supported
    obtain ⟨sourceResult, reached, rfl⟩ := supported
    have law := public_step configuration created credential
      (.inr (.build session (some (if bit then right else left)))) before.1 sourceResult reached
    change publicReceipts wire
      (before.2.1.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right sourceResult.1]) =
        typedReceipts sourceResult.2.1.2
    rw [law]
    simpa [Corresponds, publicReceipts, publicReceipt,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, rawReceipt, nativeReply] using safe
  · simp only [support_pure, Set.mem_singleton_iff] at supported
    cases supported
    change publicReceipts wire
      (before.2.1.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none]) =
        typedReceipts before.1.1.2
    simpa [Corresponds, publicReceipts, publicReceipt,
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry] using safe

/-- The challenge freezes the successful public/native receipt equality before running the selected payload. -/
theorem challenge_frozen_receipts (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State (n := n) configuration created credential)
    (current : Corresponds configuration created credential before)
    (safe : FrozenReceipts configuration created credential before)
    (result : Option PqxdhServerRegistrationPublication.Response × State (n := n) configuration created credential)
    (supported : result ∈ support ((challenge configuration created credential bit session left right).run before)) :
    FrozenReceipts configuration created credential result.2 := by
  unfold challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map, Set.mem_image] at supported
    obtain ⟨sourceResult, _, rfl⟩ := supported
    exact ⟨before.1, rfl, current⟩
  · simp only [support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact safe

/-- Every adaptive query maintains both the current and the selected pre-Build receipt association internally. -/
theorem query_receipts (bit : Bool) (query : Spec.Domain)
    (before : State (n := n) configuration created credential)
    (safe : Corresponds configuration created credential before ∧ FrozenReceipts configuration created credential before)
    (result : Spec.Range query × State (n := n) configuration created credential)
    (supported : result ∈ support ((handler configuration created credential bit query).run before)) :
    Corresponds configuration created credential result.2 ∧ FrozenReceipts configuration created credential result.2 := by
  cases query with
  | inl query =>
    refine ⟨ordinary_corresponds configuration created credential query before safe.1 result supported, ?_⟩
    simp only [handler, ordinary, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨sourceResult, _, rfl⟩ := supported
    exact safe.2
  | inr query => cases query with
    | build session left right =>
      exact ⟨challenge_corresponds configuration created credential bit session left right before safe.1 result supported,
        challenge_frozen_receipts configuration created credential bit session left right before safe.1 safe.2 result supported⟩

/-- Complete adaptive execution retains the exact successful-session receipt prefix at challenge dispatch. -/
theorem program_receipts (bit : Bool) (work : OracleComp Spec A)
    (before : State (n := n) configuration created credential)
    (safe : Corresponds configuration created credential before ∧ FrozenReceipts configuration created credential before)
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support ((simulateQ (handler configuration created credential bit) work).run before)) :
    Corresponds configuration created credential result.2 ∧ FrozenReceipts configuration created credential result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact safe
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨current, called, continued⟩ := supported
    exact ih current.1 current.2
      (query_receipts configuration created credential bit query before safe current called) continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Initialization supplies the empty successful-receipt invariant from the actual empty audit. -/
theorem initial_receipts (before : Base (n := n) configuration created credential)
    (empty : before.1.2.calls = []) :
    Corresponds configuration created credential (before, {}, none) ∧
      FrozenReceipts configuration created credential (before, {}, none) := by
  constructor
  · change [] = typedReceipts before.1.2
    simp only [typedReceipts, empty, List.filterMap_nil]
  · trivial

/-- Every selected challenge of the initialized source identifies the same pre-Build carrier, successful public receipts and actual native token slot. -/
theorem initialized_designation (bit : Bool) (work : OracleComp Spec A)
    (before : Base (n := n) configuration created credential) (empty : before.1.2.calls = [])
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support
      ((simulateQ (handler configuration created credential bit) work).run (before, {}, none)))
    (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.2.1.selected = some receipt) :
    ∃ snapshot, result.2.2.2 = some snapshot ∧
      publicReceipts wire receipt.publicBefore = typedReceipts snapshot.1.2 ∧
      receipt.before = RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.sourceObjects configuration created credential snapshot ∧
      (receipt.before.tokens receipt.session).map (fun token => token.registration) =
        (snapshot.1.1.1.server.sessions[receipt.session]?).join := by
  have receipts := (program_receipts configuration created credential bit work (before, {}, none)
    (initial_receipts configuration created credential before empty) result supported).2
  rw [FrozenReceipts, selected] at receipts
  obtain ⟨snapshot, kept, association⟩ := receipts
  have frozen := RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.program_frozen configuration created credential
    bit work (before, {}, none)
    (RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.initial_frozen configuration created credential before)
    result supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.Frozen, selected] at frozen
  obtain ⟨other, same, objects⟩ := frozen
  have identical : other = snapshot := Option.some.inj (same.symm.trans kept)
  subst other
  refine ⟨snapshot, kept, association, objects, ?_⟩
  rw [objects]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_registration
    configuration.view configuration.views setup.joint created credential snapshot.1.1 snapshot.2.base receipt.session

/-- Eligible dispatch identifies an actual decoded successful accept callback on the same frozen native carrier; broad identity/PQ publication remains the original public relation. -/
theorem initialized_honest_accept (bit : Bool) (work : OracleComp Spec A)
    (before : Base (n := n) configuration created credential) (empty : before.1.2.calls = [])
    (result : A × State (n := n) configuration created credential)
    (supported : result ∈ support
      ((simulateQ (handler configuration created credential bit) work).run (before, {}, none)))
    (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.2.1.selected = some receipt)
    (eligible : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J setup.source.crypto
      (RegistrationNativeWire.ledgerCodec wire) receipt.target) :
    ∃ snapshot packet prior after,
      result.2.2.2 = some snapshot ∧
      (⟨.inr (.accept packet), prior, .ok (some receipt.session), after⟩ :
        RegistrationNativeStageTrace.Call TypedSpec (RegistrationNativeExperiment.State n KemSK source × P)) ∈ snapshot.1.2.calls ∧
      (receipt.before.tokens receipt.session).map (fun token => token.registration) =
        (snapshot.1.1.1.server.sessions[receipt.session]?).join := by
  obtain ⟨snapshot, kept, association, _, token⟩ :=
    initialized_designation configuration created credential bit work before empty result supported receipt selected
  obtain ⟨_, accepted, _, _, _, acceptance, _, _, _⟩ := eligible
  obtain ⟨raw, found, candidate⟩ := Option.bind_eq_some_iff.mp acceptance
  obtain ⟨packet, parsed⟩ := RegistrationNativeParsedTarget.candidate_parsed wire raw accepted candidate
  have member := accepted_mem wire receipt.publicBefore raw receipt.session packet found parsed
  rw [association] at member
  obtain ⟨prior, after, called⟩ := typed_accepted_mem snapshot.1.2 packet receipt.session member
  exact ⟨snapshot, packet, prior, after, kept, called, token⟩

end Source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.typed_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.typed_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.raw_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.raw_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.raw_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.raw_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.ordinary_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.ordinary_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.public_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.ordinary_corresponds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.ordinary_corresponds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.challenge_corresponds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.challenge_corresponds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.challenge_frozen_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.challenge_frozen_receipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.query_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.query_receipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.program_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.program_receipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.initial_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.initial_receipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.initialized_designation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.initialized_designation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.accept_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.accept_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.accepted_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.accepted_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.typed_accepted_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.typed_accepted_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.initialized_honest_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.initialized_honest_accept
