-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach
/-! Client cuts of the record reachability fixture at supplied cuts (S2 of the live forward-secrecy non-vacuity controls). The accepted S-FIX7 lemma `RecordReachabilityTestSourceReach.client_reached` splits a supported client run at existentially chosen Build-prefix, Finish, warm-up and Test cuts. The live witness reads a test snapshot taken inside the instrumented run, so the warm-up cut must be the one of that run. `reached_at` proves the same receipts for supplied Finish, warm-up and Test cuts with the same proof, and `finish_some` shows that a supplied Finish cut returned application bytes. Statements hold for every HMAC. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned





open RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun (runFrom run_bind run_pure)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix (build_prefix ordinary_support native_support)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (client warmup test)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (Valid)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux (finishClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete (afterLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm (Warm warmup_installed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady (warm_ready)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger (Clean ordinary_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix (finish_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance (RootProvenance KemProvenance prefix_provenance)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach (Tested)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission (test_emits)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success finish_callback)
private abbrev Source (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  Base (n := n) sharedTag hmac initial.created initial.credential
private abbrev Result (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) (Value : Type) :=
  (Value × Ledger) × Source sharedTag hmac initial


/-- The client cuts of the record reachability fixture at given Finish and warm-up cuts: the same conjuncts as `RecordReachabilityTestSourceReach.Reached`, with the Finish and warm-up cuts fixed instead of existentially chosen. -/
def ReachedAt (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (start : Source sharedTag hmac initial) (finished : Result sharedTag hmac initial (Option Pqxdh.Bytes))
    (warmed : Result sharedTag hmac initial (Option RawCtxSourceSend.Encrypted))
    (result : Result sharedTag hmac initial (Option RawCtxSourceSend.Encrypted)) : Prop :=
  ∃ (prefixCut : Result sharedTag hmac initial (Option PqxdhServerRegistrationPublication.Response))
    (actual : (RustM (Option Pqxdh.Bytes) × Native n) × Unit)
    (encoded : Pqxdh.Bytes) (fits : encoded.length ≤ Usize.max),
    let nativePrefix := ((prefixCut.1, prefixCut.2.1.1.1.1), prefixCut.2.1.1.1.2)
    let nativeWarm := ((warmed.1, warmed.2.1.1.1.1), warmed.2.1.1.1.2)
    let nativeResult := ((result.1, result.2.1.1.1.1), result.2.1.1.1.2)
    prefixCut ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (prefixClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519)
        initial.public.mldsaPublic initial.public.serverKeyId)) start) ∧
    prefixCut.1.1 = some ⟨encoded, 1#u64⟩ ∧
    RootProvenance sharedTag hmac initial.created nativePrefix ∧ KemProvenance sharedTag hmac (some nativePrefix) ∧
    Nonempty (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceipt sharedTag hmac initial.created nativePrefix) ∧
    finished ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds prefixCut.1.2
      (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits))))) prefixCut.2) ∧
    Success actual ∧ finished.2.1.1.1 = (actual.1.2, actual.2) ∧ finished.1.2 = afterLedger nativePrefix actual ∧
    finished.2.1.1.2.calls = prefixCut.2.1.1.2.calls ++
      [⟨.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded)), prefixCut.2.1.1.1, actual.1.1, (actual.1.2, actual.2)⟩] ∧
    warmed ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds finished.1.2
      (simulateQ (modeEmbed .P) (warmup direction position)) finished.2) ∧
    Warm hmac direction position actual.1.2 nativeWarm ∧ Clean warmed.1.2 ∧
    result ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds warmed.1.2 (test direction) warmed.2) ∧
    Tested sharedTag hmac initial.created direction position nativeWarm nativeResult


/-- Repacking: client cuts at given Finish and warm-up cuts are client cuts of the record reachability fixture. -/
theorem reached_of_at (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (start : Source sharedTag hmac initial) (finished : Result sharedTag hmac initial (Option Pqxdh.Bytes))
    (warmed : Result sharedTag hmac initial (Option RawCtxSourceSend.Encrypted))
    (result : Result sharedTag hmac initial (Option RawCtxSourceSend.Encrypted))
    (reached : ReachedAt sharedTag hmac bounds direction position initial start finished warmed result) :
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.Reached sharedTag hmac bounds direction position initial
      start result := by
  obtain ⟨prefixCut, actual, encoded, fits, rest⟩ := reached
  exact ⟨prefixCut, finished, warmed, actual, encoded, fits, rest⟩

/-- At a given registration and Finish client cut from the actual startup carrier, the Finish returned application bytes. -/
theorem finish_some (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (started : some initial ∈ support (RegistrationNativeExperiment.start (taggedSetup sharedTag hmac) control ensureInit 0 0#u64))
    (start : Source sharedTag hmac initial) (atStart : start.1.1.1 = (initial.state, ()))
    (finished : Result sharedTag hmac initial (Option Pqxdh.Bytes))
    (finishSupport : finished ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (finishClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519)
        initial.public.mldsaPublic initial.public.serverKeyId)) start)) :
    ∃ application, finished.1.1 = some application := by
  obtain ⟨otherInitial, sameInitial, owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac (some initial) started
  have same : otherInitial = initial := (Option.some.inj sameInitial).symm
  subst otherInitial
  unfold finishClient at finishSupport
  simp only [simulateQ_bind] at finishSupport
  rw [run_bind] at finishSupport
  simp only [mem_support_bind_iff] at finishSupport
  obtain ⟨prefixResult, prefixSupport, finishSupport⟩ := finishSupport
  let nativePrefix := ((prefixResult.1, prefixResult.2.1.1.1.1), prefixResult.2.1.1.1.2)
  have prefixReached := build_prefix sharedTag hmac bounds initial started start atStart prefixResult prefixSupport
  obtain ⟨receipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt
    sharedTag hmac bounds initial.created nativePrefix prefixReached
  have reply : prefixResult.1.1 = some ⟨receipt.encoded, 1#u64⟩ := receipt.reply
  have fits := RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.response_fits receipt.decoded
  rw [reply] at finishSupport
  simp only [dite_eq_left fits] at finishSupport
  obtain ⟨actual, called, values, state, calls⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported sharedTag hmac initial.created initial.credential bounds
      prefixResult.1.2 receipt.encoded fits prefixResult.2 finished finishSupport
  have actualCall := called
  have sameRuntime := congrArg (fun key => implementation (n := n) sharedTag hmac initial.created key
    (.inr (.finish 0 (RegistrationNativeWire.readResponse wire receipt.encoded)))) owned
  rw [sameRuntime] at actualCall
  have success := finish_callback sharedTag hmac bounds initial.created nativePrefix prefixReached _ receipt.reply actual actualCall
  have successful := success
  obtain ⟨application, _owner, _established, _server, _peer, _shell, _kernel, returned, _rest⟩ := successful
  have finishedReply : finished.1.1 = some application := by
    rw [congrArg Prod.fst values, returned]
    rfl
  exact ⟨application, finishedReply⟩

/-- At given client cuts (the embedded registration and Finish client from the actual startup carrier, then the warm-up from the Finish cut, then the single Test from the warm-up cut) the Finish returned application bytes and every client-cut receipt of the record reachability fixture holds with these cuts. This is `RecordReachabilityTestSourceReach.client_reached` with the cuts supplied instead of chosen. -/
theorem reached_at (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position)
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (started : some initial ∈ support (RegistrationNativeExperiment.start (taggedSetup sharedTag hmac) control ensureInit 0 0#u64))
    (start : Source sharedTag hmac initial) (atStart : start.1.1.1 = (initial.state, ()))
    (finished : Result sharedTag hmac initial (Option Pqxdh.Bytes))
    (warmed : Result sharedTag hmac initial (Option RawCtxSourceSend.Encrypted))
    (result : Result sharedTag hmac initial (Option RawCtxSourceSend.Encrypted))
    (finishSupport : finished ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (finishClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519)
        initial.public.mldsaPublic initial.public.serverKeyId)) start))
    (warmSupport : warmed ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds finished.1.2
      (simulateQ (modeEmbed .P) (warmup direction position)) finished.2))
    (testSupport : result ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds warmed.1.2 (test direction)
      warmed.2)) :
    (∃ application, finished.1.1 = some application) ∧
      ReachedAt sharedTag hmac bounds direction position initial start finished warmed result := by
  obtain ⟨otherInitial, sameInitial, owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac (some initial) started
  have same : otherInitial = initial := (Option.some.inj sameInitial).symm
  subst otherInitial
  unfold finishClient at finishSupport
  simp only [simulateQ_bind] at finishSupport
  rw [run_bind] at finishSupport
  simp only [mem_support_bind_iff] at finishSupport
  obtain ⟨prefixResult, prefixSupport, finishSupport⟩ := finishSupport
  let nativePrefix := ((prefixResult.1, prefixResult.2.1.1.1.1), prefixResult.2.1.1.1.2)
  have prefixReached := build_prefix sharedTag hmac bounds initial started start atStart prefixResult prefixSupport
  obtain ⟨receipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt
    sharedTag hmac bounds initial.created nativePrefix prefixReached
  have reply : prefixResult.1.1 = some ⟨receipt.encoded, 1#u64⟩ := receipt.reply
  have fits := RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.response_fits receipt.decoded
  rw [reply] at finishSupport
  simp only [dite_eq_left fits] at finishSupport
  obtain ⟨actual, called, values, state, calls⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported sharedTag hmac initial.created initial.credential bounds
      prefixResult.1.2 receipt.encoded fits prefixResult.2 finished finishSupport
  have actualCall := called
  have sameRuntime := congrArg (fun key => implementation (n := n) sharedTag hmac initial.created key
    (.inr (.finish 0 (RegistrationNativeWire.readResponse wire receipt.encoded)))) owned
  rw [sameRuntime] at actualCall
  have success := finish_callback sharedTag hmac bounds initial.created nativePrefix prefixReached _ receipt.reply actual actualCall
  have successful := success
  obtain ⟨application, _owner, _established, _server, _peer, _shell, _kernel, returned, _rest⟩ := successful
  have finishedReply : finished.1.1 = some application := by
    rw [congrArg Prod.fst values, returned]
    rfl
  have ledger : finished.1.2 = afterLedger nativePrefix actual := by
    simp only [afterLedger, receipt.reply, Option.elim_some]
    exact congrArg Prod.snd values
  let nativeWarm := ((warmed.1, warmed.2.1.1.1.1), warmed.2.1.1.1.2)
  let nativeResult := ((result.1, result.2.1.1.1.1), result.2.1.1.1.2)
  have warmNative := ordinary_support sharedTag hmac initial.created initial.credential bounds finished.1.2
    (warmup direction position) finished.2 warmed warmSupport
  have stateNative := congrArg Prod.fst state
  have statePlatform := congrArg Prod.snd state
  rw [stateNative, statePlatform, ledger] at warmNative
  have warmRuntime := congrArg (fun key => RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
    sharedTag hmac initial.created key bounds (afterLedger nativePrefix actual) (warmup direction position) actual.1.2 actual.2) owned
  rw [warmRuntime] at warmNative
  have warm := warmup_installed sharedTag hmac bounds direction position valid initial.created actual success
    (afterLedger nativePrefix actual) nativeWarm warmNative
  have actualFinish : some (initial.created, nativePrefix, actual) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishOutcomes (n := n) sharedTag hmac bounds) := by
    unfold RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishOutcomes
    simp only [mem_support_bind_iff]
    refine ⟨some (initial.created, nativePrefix), prefixReached, ?_⟩
    simp only [receipt.reply, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨actual, actualCall, rfl⟩
  have clean := ordinary_clean sharedTag hmac initial.created RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.credential bounds
    (afterLedger nativePrefix actual) (finish_clean sharedTag hmac bounds initial.created nativePrefix actual actualFinish)
    (warmup direction position) actual.1.2 actual.2 nativeWarm warmNative
  have testNative := native_support sharedTag hmac initial.created initial.credential bounds warmed.1.2 (test direction) warmed.2 result testSupport
  have testRuntime := congrArg (fun key => RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom
    sharedTag hmac initial.created key bounds warmed.1.2 (test direction) warmed.2.1.1.1.1 warmed.2.1.1.1.2) owned
  rw [testRuntime] at testNative
  have tested := test_emits sharedTag hmac initial.created RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.credential bounds
    direction position warmed.1.2 clean warmed.2.1.1.1.1 (warm_ready hmac direction position valid actual.1.2 nativeWarm warm)
    warmed.2.1.1.1.2 nativeResult testNative
  obtain ⟨root, kem, build⟩ := prefix_provenance sharedTag hmac bounds initial.created nativePrefix prefixReached
  exact ⟨⟨application, finishedReply⟩, prefixResult, actual, receipt.encoded, fits, prefixSupport, reply, root, kem, build,
    finishSupport, success, state, ledger, calls, warmSupport, warm, clean, testSupport, tested⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.ReachedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.ReachedAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.reached_of_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.reached_of_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.finish_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.finish_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.reached_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach.reached_at
