-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame

/-! Actual typed physical callbacks preserve the hidden seed table and every used-role bit. This is a source field invariant; private operational state outside these fields is not declared public. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame (nativeFields)
variable {n : Nat} {I KemSK P E A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

def Frame (work : StateT Native (StateT P ProbComp) A) : Prop :=
  ∀ before previous result next, (result,next) ∈ support ((work.run before).run previous) → nativeFields result.2 = nativeFields before

private theorem map_apply {S X Y : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before
private theorem pure_apply {S X : Type} {M : Type → Type} [Monad M] (value : X) (before : S) :
    (pure value : StateT S M X) before = pure (value,before) := rfl
private theorem pure_keeps (value : A) : Frame (n := n) (KemSK := KemSK) (source := source) (P := P) (pure value) := by
  intro before previous result next supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  rfl
private theorem bind_keeps (work : StateT Native (StateT P ProbComp) A)
    (next : A → StateT Native (StateT P ProbComp) B) (first : Frame work) (later : ∀ value, Frame (next value)) : Frame (work >>= next) := by
  intro before previous result platform supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle,reached,continued⟩ := supported
  exact (later middle.1.1 middle.1.2 middle.2 result platform continued).trans (first before previous middle.1 middle.2 reached)
private theorem map_keeps (observe : A → B) (work : StateT Native (StateT P ProbComp) A) (safe : Frame work) : Frame (observe <$> work) := by
  intro before previous result next supported
  simp only [StateT.run, map_apply, support_map] at supported
  obtain ⟨inner,reached,same⟩ := supported
  cases same
  exact safe before previous inner.1 inner.2 reached

private theorem server (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) A)
    (safe : RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.Keeps RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.serverFields work) :
    Frame (RegistrationNativePlatformExperiment.server (KemSK := KemSK) (source := source) work) := by
  intro before previous result next supported
  simp only [RegistrationNativePlatformExperiment.server, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner,reached,same⟩ := supported
  cases same
  exact safe _ _ _ _ reached

private theorem modify_keeps (change : Native → Native) (kept : ∀ before, nativeFields (change before) = nativeFields before) :
    Frame (P := P) (modify change : StateT Native (StateT P ProbComp) Unit) := by
  intro before previous result next supported
  simp only [StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact kept before

private theorem lift_native (coins : QueryImpl unifSpec (StateT P ProbComp)) (work : RegistrationNativeExperiment.M n KemSK source A)
    (safe : ∀ before result, result ∈ support (work.run before) → nativeFields result.2 = nativeFields before) :
    Frame (RegistrationNativePlatformExperiment.liftNative coins work) := by
  intro before previous result next supported
  exact safe before result (RegistrationNativePlatformHashReceipt.native_support coins _ result previous next supported)

private theorem world (work : RegistrationNativePlatformOrdinaryWorld.M n P A)
    (safe : ∀ initial previous (answer : A × PqxdhRecordLiftWorld.State n) next,
      (answer,next) ∈ support ((work.run initial).run previous) →
        RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.fields answer.2 =
          RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.fields initial) :
    Frame (RegistrationNativePlatformOrdinaryExperiment.world (KemSK := KemSK) (source := source) work) := by
  intro before previous result next supported
  simp only [RegistrationNativePlatformOrdinaryExperiment.world, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner,reached,same⟩ := supported
  cases same
  exact safe _ _ _ _ reached

private theorem record (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) :
    Frame (RegistrationNativePlatformOrdinaryExperiment.record (n := n) setup wire reserve route query source) := by
  cases query with
  | inl query =>
    exact world _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserve route
      (.inr (.inr (.inl query))) trivial)
  | inr query =>
    rcases query with ⟨owner, (plaintext | raw)⟩
    · intro before previous result next supported
      cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found, pure_apply, mem_support_pure_iff] at supported
        cases supported
        rfl
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        exact world _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserve route
          (.inr (.inr (.inr (selected.worldOwner,.inl plaintext)))) trivial) before previous result next supported
    · intro before previous result next supported
      cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found, pure_apply, mem_support_pure_iff] at supported
        cases supported
        rfl
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        exact world _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserve route
          (.inr (.inr (.inr (selected.worldOwner,.inr raw)))) trivial) before previous result next supported

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept
  RegistrationNativePlatformSourceSeal.build RegistrationServerNativeSource.agree
  RegistrationNativePlatformExperiment.bundle

set_option backward.isDefEq.respectTransparency true

/-- Every actual physical typed callback retains exactly the earlier seed table and every role-use bit on all outcomes. -/
theorem query (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    Frame (RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query) := by
  cases query with
  | inl coin =>
    apply lift_native
    intro before result reached
    exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.trusted setup checks (RegistrationNativeWire.ledgerCodec wire) route representation created
      (.inl (.inl coin)) (fun impossible => impossible) before result reached
  | inr command => cases command with
    | create edPin mlPin keyId =>
      intro before previous result next supported
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.create _ setup checks (RegistrationNativeWire.ledgerCodec wire) route
        representation created edPin mlPin keyId before previous (result,next) supported
    | bundle owner =>
      change Frame (RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformMldsaProgram.coins setup checks representation created source writer owner)
      intro before previous result next supported
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleFrame.bundle RegistrationNativePlatformMldsaProgram.coins setup checks
        (RegistrationNativeWire.ledgerCodec wire) route representation created source writer owner before previous (result,next) supported
    | accept packet =>
      change Frame ((modify (fun before : Native => {before with parsedAccepts := before.parsedAccepts + 1}) :
        StateT Native (StateT P ProbComp) Unit) >>= fun _ => RegistrationNativePlatformExperiment.server
          (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks reserveRegistration
            route source.verify representation created packet))
      apply bind_keeps (modify fun before => {before with parsedAccepts := before.parsedAccepts + 1}) _ (modify_keeps _ (fun _ => rfl))
      intro _
      exact server _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.accept _ setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks reserveRegistration route source.verify representation created packet)
    | build handle application =>
      change Frame (do
        let result ← RegistrationNativePlatformExperiment.server
          (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation
            erased reservePeer (RegistrationNativeMldsa.owned source credential) helper writer handle application)
        pure (do let optional ← result
                 .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2))))
      apply bind_keeps _ _ (server _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.source _ setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
        (RegistrationNativeMldsa.owned source credential) helper writer handle application))
      intro _
      exact pure_keeps _
    | finish owner packet =>
      intro before previous result next supported
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconProgram.finish _ setup checks (RegistrationNativeWire.ledgerCodec wire) route
        representation created (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) owner packet before previous (result,next) supported
    | hmac key message => exact lift_native _ _ (fun before result reached => by
        simp only [RegistrationNativeExperiment.handler, StateT.run_pure, mem_support_pure_iff] at reached
        cases reached
        rfl)
    | hash bytes =>
      apply lift_native
      intro before result reached
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.trusted setup checks (RegistrationNativeWire.ledgerCodec wire) route representation created
        (.inl (.inr (.hash bytes))) (fun impossible => impossible) before result reached
    | serverSend key plaintext => exact record setup wire reserveFrame route (.inl (.inl (plaintext,key)))
    | serverRaw raw => exact record setup wire reserveFrame route (.inl (.inr raw))
    | beaconSend owner plaintext => exact record setup wire reserveFrame route (.inr (owner,.inl plaintext))
    | beaconRaw owner raw => exact record setup wire reserveFrame route (.inr (owner,.inr raw))

/-- Arbitrary adaptive typed work retains the exact source seed table and role-use map, including every terminal refusal and failure. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) :
    Frame (simulateQ (RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_keeps value
  | query_bind selected next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_keeps _ _ (query setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected) ih

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.program
