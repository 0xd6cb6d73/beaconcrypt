-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemClientJournal
import BeaconcryptCore.Computational.RegistrationNativeParsedCounterSource
import BeaconcryptCore.Computational.RegistrationNativeRegistrationTargetAcceptedCall
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
/-! First coordinate of KEM-first target routing on the actual archival native source. The archival KEM-first experiment (`ArchivalIndexedTemplate.annotated`, `ArchivalIndexedFamily.exposed`) selects a Low callback by the native `parsedAccepts` counter read just before the callback, while the public designation names a session by its parsed-accept ordinal `TargetCoordinates.parsedOrdinal`. This module proves, on the corrected single-runtime native source that the archival KEM world simulates (`RegistrationNativePlatformOrdinaryKemClientJournal.actual`, the packed `RegistrationNativePlatformOrdinaryExperiment.handler`), that the counter advances by exactly one at every typed accept (parsed, whether refused or not) and is kept by every other typed callback, including the shared-platform bundle publication, dynamic record writers and all failure branches. With the generic receipt `RegistrationNativeRegistrationTargetAcceptedCall.accepted_call` this gives `selection_parsed`: on every supported full-ledger run started with counter zero, the accept that returned the session whose parsed ordinal is `a` is executed as a successful typed accept from a native state whose counter is exactly `a`. No cryptographic assumption, run equality or probability term is involved. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativeWire (Wire)
open RegistrationNativeSecretWordTargetCall (Call)
open RegistrationNativeSecretWordTargetPath (Path)
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem trusted_frame (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (before : Native)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × Native)
    (reached : result ∈ support ((RegistrationNativeExperiment.trusted setup checks representation created source query).run before)) :
    result.2.parsedAccepts = before.parsedAccepts := by
  cases query with
  | inl query => exact RegistrationNativeParsedCounterSource.server_counter _ before result reached
  | inr query =>
      simp only [RegistrationNativeExperiment.trusted, StateT.run, mem_support_bind_iff,
        mem_support_pure_iff] at reached
      obtain ⟨inner, _supported, equal⟩ := reached
      cases equal
      rfl

private theorem server_frame (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT Platform ProbComp) A)
    (before after : Native) (previous next : Platform) (reply : A)
    (present : ((reply, after), next) ∈ support (((RegistrationNativePlatformExperiment.server work).run before).run previous)) :
    after.parsedAccepts = before.parsedAccepts := by
  simp only [RegistrationNativePlatformExperiment.server, StateT.run, map_apply, support_map] at present
  obtain ⟨inner, _called, same⟩ := present
  exact (congrArg (fun result => result.1.2.parsedAccepts) same).symm

private theorem world_frame (work : RegistrationNativePlatformOrdinaryWorld.M n Platform A)
    (before after : Native) (previous next : Platform) (reply : A)
    (present : ((reply, after), next) ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous)) :
    after.parsedAccepts = before.parsedAccepts := by
  simp only [RegistrationNativePlatformOrdinaryExperiment.world, StateT.run, map_apply, support_map] at present
  obtain ⟨inner, _called, same⟩ := present
  exact (congrArg (fun result => result.1.2.parsedAccepts) same).symm

private theorem record_frame (setup : Setup base KemSK) (wire : Wire)
    (reserve : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before after : Native) (previous next : Platform)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (present : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route query source).run before).run previous)) :
    after.parsedAccepts = before.parsedAccepts := by
  cases query with
  | inl query => exact world_frame _ before after previous next reply present
  | inr query => rcases query with ⟨index, query⟩; cases query with
    | inl plaintext =>
      simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run] at present
      cases found : before.beacons[index]? with
      | none =>
        simp only [found] at present
        cases present
        rfl
      | some owner =>
        simp only [found] at present
        exact world_frame _ before after previous next reply present
    | inr raw =>
      simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run] at present
      cases found : before.beacons[index]? with
      | none =>
        simp only [found] at present
        cases present
        rfl
      | some owner =>
        simp only [found] at present
        exact world_frame _ before after previous next reply present

/-- A query-local counter frame lifts through any adaptive program of the same native/platform interpreter. -/
private theorem program_frame {Q : Type} {spec : OracleSpec Q}
    (handler : QueryImpl spec (RegistrationNativePlatformExperiment.M n KemSK source (StateT Platform ProbComp)))
    (law : ∀ query before after previous next reply, ((reply, after), next) ∈ support (((handler query).run before).run previous) →
      after.parsedAccepts = before.parsedAccepts)
    (work : OracleComp spec A) (before after : Native) (previous next : Platform) (reply : A)
    (supported : ((reply, after), next) ∈ support (((simulateQ handler work).run before).run previous)) :
    after.parsedAccepts = before.parsedAccepts := by
  induction work using OracleComp.inductionOn generalizing before after previous next with
  | pure input =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at supported
    rw [supported.1.2]
  | query_bind query continuation ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨value, middle⟩, platform⟩, called, continued⟩ := supported
    exact (ih value middle after platform next continued).trans (law query before middle previous platform value called)

private theorem bundle_frame (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp)) (index : Nat)
    (before after : Native) (previous next : Platform) (reply : RustM (Option Pqxdh.Bytes))
    (present : ((reply, after), next) ∈ support (((RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformMldsaProgram.coins
      setup checks representation created source writer index).run before).run previous)) :
    after.parsedAccepts = before.parsedAccepts := by
  simp only [RegistrationNativePlatformExperiment.bundle, StateT.run, bind_pure_comp, map_apply, support_map] at present
  obtain ⟨actual, called, equal⟩ := present
  have afterEq := congrArg (fun result => result.1.2.parsedAccepts) equal
  simp only at afterEq
  rw [← afterEq]
  apply program_frame _ _ _ before actual.1.2 previous actual.2 actual.1.1 called
  intro query current reached platform following value supported
  cases query with
  | inl trustedQuery =>
    have native := RegistrationNativePlatformHashReceipt.native_support RegistrationNativePlatformMldsaProgram.coins _ _ platform following supported
    exact trusted_frame setup checks representation created trustedQuery current (value, reached) native
  | inr writerQuery =>
    simp only [RegistrationNativePlatformExperiment.bundleHandler, RegistrationNativePlatformExperiment.writer,
      StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
    obtain ⟨inner, _called, same⟩ := supported
    exact congrArg (fun result => result.1.2.parsedAccepts) same.symm

private theorem accept_same (query : TypedSpec.Domain) :
    RegistrationNativeParsedCounterSource.isAccept query = RegistrationNativeSecretWordTargetCounter.isAccept query := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> rfl

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : Wire)
variable (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
variable (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
variable (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
local notation "ordinary" => RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "typed" => RegistrationNativePlatformOrdinaryKemClientJournal.actual (n := n) setup checks wire route representation created credential
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceSeal.build

private theorem handler_counter (query : TypedSpec.Domain) (before after : Native) (previous next : Platform)
    (reply : TypedSpec.Range query)
    (present : ((reply, after), next) ∈ support (((ordinary query).run before).run previous)) :
    after.parsedAccepts = before.parsedAccepts + (RegistrationNativeSecretWordTargetCounter.isAccept query).toNat := by
  have old (same : ordinary query = RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativeExperiment.handler setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) route representation created source credential query)) :
      after.parsedAccepts = before.parsedAccepts + (RegistrationNativeSecretWordTargetCounter.isAccept query).toNat := by
    rw [same] at present
    have native := RegistrationNativePlatformHashReceipt.native_support RegistrationNativePlatformMldsaProgram.coins _ _ previous next present
    have counted := RegistrationNativeParsedCounterSource.typed_counter setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      route representation created credential query before (reply, after) native
    rw [accept_same] at counted
    exact counted
  cases query with
  | inl coin => exact old rfl
  | inr command => cases command with
    | create edPin mlPin keyId => exact old rfl
    | hmac key bytes => exact old rfl
    | hash bytes => exact old rfl
    | bundle index =>
      exact (bundle_frame setup checks representation created writer index before after previous next reply present).trans (Nat.add_zero _).symm
    | finish index packet =>
      have native := RegistrationNativePlatformHashReceipt.native_support RegistrationNativePlatformMldsaProgram.coins _ _ previous next present
      exact (RegistrationNativeParsedCounterSource.beacon_counter setup checks representation created _ before (reply, after) native).trans
        (Nat.add_zero _).symm
    | accept packet =>
      change ((reply, after), next) ∈ support
        (((RegistrationNativePlatformExperiment.server
          (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks reserveRegistration
            route source.verify representation created packet)).run
          {before with parsedAccepts := before.parsedAccepts + 1}).run previous) at present
      exact server_frame _ {before with parsedAccepts := before.parsedAccepts + 1} after previous next reply present
    | build handle application =>
      change ((reply, after), next) ∈ support ((((fun result : RustM (Option (U64 × alloc.vec.Vec U8)) =>
          (do let optional ← result
              .ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2)) : RustM (Option (U64 × Pqxdh.Bytes)))) <$>
        RegistrationNativePlatformExperiment.server
          (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
            (RegistrationNativeMldsa.owned source credential) helper writer handle application)).run before).run previous) at present
      rw [StateT.run_map, StateT.run_map, support_map] at present
      obtain ⟨⟨⟨raw, current⟩, platform⟩, called, same⟩ := present
      have stateEq : current = after := congrArg (fun result => result.1.2) same
      cases stateEq
      have platformEq : platform = next := congrArg Prod.snd same
      cases platformEq
      exact (server_frame _ before after previous next raw called).trans (Nat.add_zero _).symm
    | serverSend keyId plaintext =>
      exact (record_frame setup wire reserveFrame route (.inl (.inl (plaintext, keyId))) before after previous next reply present).trans (Nat.add_zero _).symm
    | serverRaw raw =>
      exact (record_frame setup wire reserveFrame route (.inl (.inr raw)) before after previous next reply present).trans (Nat.add_zero _).symm
    | beaconSend index plaintext =>
      exact (record_frame setup wire reserveFrame route (.inr (index, .inl plaintext)) before after previous next reply present).trans (Nat.add_zero _).symm
    | beaconRaw index raw =>
      exact (record_frame setup wire reserveFrame route (.inr (index, .inr raw)) before after previous next reply present).trans (Nat.add_zero _).symm

/-- The packed actual archival native callback advances the parsed-accept counter by one exactly at typed accept entry, before authentication, and keeps it on every other callback and every failure path. -/
theorem typed_counter (query : TypedSpec.Domain) (before : Native × Platform)
    (result : TypedSpec.Range query × (Native × Platform)) (supported : result ∈ support ((typed query).run before)) :
    result.2.1.parsedAccepts = before.1.parsedAccepts + (RegistrationNativeSecretWordTargetCounter.isAccept query).toNat := by
  simp only [RegistrationNativePlatformOrdinaryKemClientJournal.actual, RegistrationNativePlatformPackedState.pack, StateT.run,
    support_map] at supported
  obtain ⟨actual, called, equal⟩ := supported
  cases equal
  exact handler_counter setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer query before.1 actual.1.2 before.2 actual.2 actual.1.1 called

private theorem full_path (crypto : Pqxdh.Crypto) (ledger : Wire) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (before : Native × Platform)
    (result : A × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto ledger serverKeyId bounds typed mode work before)) :
    Path (RegistrationNativeFullCompiler.handler crypto ledger serverKeyId bounds typed)
      (RegistrationNativeLedger.empty, before) result.2.1.transcript result.2 := by
  obtain ⟨entries, actual⟩ := RegistrationNativeSecretWordTargetPath.program
    (RegistrationNativeFullCompiler.handler crypto ledger serverKeyId bounds typed)
    (RegistrationNativeInterface.asModeO mode work) (RegistrationNativeLedger.empty, before) result supported
  have recorded := RegistrationNativeSecretWordTargetPath.records _ (fun current => current.1.transcript)
    (fun query current next reached => RegistrationNativeLedgerJournal.handler_records _ crypto
      (RegistrationNativeWire.ledgerCodec ledger) serverKeyId bounds query current next reached) actual
  simp only [RegistrationNativeLedger.empty, List.nil_append] at recorded
  rw [← recorded] at actual
  exact actual

/-- KEM-first selection coordinate on the actual archival native source: on every supported full-ledger run started with counter zero, the accept entry that returned `session` with parsed ordinal `parsed` is a successful typed accept executed from a native state whose `parsedAccepts` counter equals `parsed`, with the complete supported prefix and suffix. This is exactly the pre-callback counter that `ArchivalIndexedTemplate.annotated` attaches and `ArchivalIndexedFamily.exposed` compares with `selectedAccept`. -/
theorem selection_parsed (crypto : Pqxdh.Crypto) (ledger : Wire) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (before : Native × Platform)
    (initial : before.1.parsedAccepts = 0) (result : A × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto ledger serverKeyId bounds typed mode work before))
    (session parsed : Nat) (accepted : RegistrationNativeParsedTargetCanonical.AcceptedAt ledger result.2.1.transcript session parsed) :
    ∃ call : Call (Native × Platform) typed (fun current => current.1.parsedAccepts) ledger parsed result.2.1.transcript session,
      ∃ first last : RegistrationNativeLedger.State × (Native × Platform),
        call.first = first.2 ∧ call.last = last.2 ∧
        Path (RegistrationNativeFullCompiler.handler crypto ledger serverKeyId bounds typed) (RegistrationNativeLedger.empty, before) call.pre first ∧
        (some session, last) ∈ support ((RegistrationNativeFullCompiler.handler crypto ledger serverKeyId bounds typed
          (.inl (.inr (.accept call.raw)))).run first) ∧
        Path (RegistrationNativeFullCompiler.handler crypto ledger serverKeyId bounds typed) last call.post result.2 :=
  RegistrationNativeRegistrationTargetAcceptedCall.accepted_call crypto ledger typed (fun current => current.1.parsedAccepts)
    (typed_counter setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer) serverKeyId bounds before initial result.2
    (full_path setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer crypto ledger serverKeyId bounds mode work before result supported) session parsed accepted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter.typed_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter.typed_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter.selection_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter.selection_parsed
