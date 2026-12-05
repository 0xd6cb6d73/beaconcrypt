-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall
/-! The single Test query of the control under the root/test-instrumented record handler (S2 of the live forward-secrecy non-vacuity controls). From a ledger without an earlier Test, the Test query draws the native coin, which records no snapshot, and then makes exactly one native send of the tested sender, which appends exactly one test snapshot: its scope names the tested handle and its saved state is the joint source/root state right after the coin. The coin changes the native state only through the actual typed coin callback of the control. Statements hold for every HMAC. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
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
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle testLeft testRight testLeftSlice testRightSlice
  test_messages_admissible)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall (testLedger)
private abbrev Trace (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) (Tagged sharedTag hmac) created owned

/-- The original fresh-ledger Test of the control compiles to the lowered native coin draw followed by exactly one native send of the selected message by the tested sender, then the single Test ledger receipt. -/
theorem test_inner (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (fresh : ledger.ledger.test = none) (direction : Direction) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid bounds .P (.inr (.test (testHandle direction) testLeftSlice testRightSlice))).run ledger =
    simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower (do
      let chosen : Fin 2 ← (RegistrationNativeInterface.Spec.query (.inl 1) : OracleComp RegistrationNativeInterface.Spec _)
      let bit := decide (chosen = 1)
      let reply ← match direction with
        | .serverToBeacon => (RegistrationNativeInterface.Spec.query (.inr (.serverSend 1#u64 (if bit then testRight else testLeft))) :
            OracleComp RegistrationNativeInterface.Spec _)
        | .beaconToServer => (RegistrationNativeInterface.Spec.query (.inr (.beaconSend 0 (if bit then testRight else testLeft))) :
            OracleComp RegistrationNativeInterface.Spec _)
      pure (reply, testLedger ledger direction bit reply)) := by
  cases direction <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query]
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy, RegistrationNativeInterface.observeFull,
      simulateQ_spec_query]
    change simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      ((RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds
        (.inr (.test _ testLeft testRight))).run ledger) = _
    simp only [RegistrationNativeLedger.handler, PqxdhDeploymentSecrecy.ledgerImpl,
      test_messages_admissible, ite_true, fresh, PqxdhDeploymentSecrecy.send, testHandle,
      StateT.run, map_bind, map_pure, simulateQ_bind, simulateQ_map, simulateQ_spec_query, simulateQ_pure,
      RegistrationNativeLedger.legacyLift, PqxdhDeploymentSecrecy.drawBit, PqxdhDeploymentSecrecy.coin]
    simp only [bind_map_left]
    rfl

/-- The lowered native coin is the single public low coin query. -/
theorem lower_coin :
    RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inl 1) =
      (liftM (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inl 1))) :
        OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _) := rfl

/-- A native record send. -/
def NativeSend : RegistrationNativeInterface.Spec.Domain → Prop
  | .inr (.serverSend _ _) | .inr (.beaconSend _ _) => True
  | _ => False

/-- Inside a Test scope, a lowered native send appends exactly one snapshot: the scope, the low send query, the source ordinal and the joint source/root state before the send. -/
theorem send_snapshot (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativeInterface.Spec.Domain) (sending : NativeSend query)
    (before : Trace (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac) created owned
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) (some selected))
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)).run before),
      ∃ lower, result.2.2 = before.2 ++ [⟨selected, lower,
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2).position, before.1.1⟩] := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  rcases query with coin | command
  · exact absurd sending id
  · cases command with
    | serverSend kid bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      · simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
          RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at supported
        rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_run _ _ _ _ _ _ rfl, support_map] at supported
        obtain ⟨_, _, rfl⟩ := supported
        exact ⟨_, rfl⟩
      · simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits,
          simulateQ_spec_query] at supported
        rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_run _ _ _ _ _ _ rfl, support_map] at supported
        obtain ⟨_, _, rfl⟩ := supported
        exact ⟨_, rfl⟩
    | beaconSend index bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      · simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
          RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at supported
        rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_run _ _ _ _ _ _ rfl, support_map] at supported
        obtain ⟨_, _, rfl⟩ := supported
        exact ⟨_, rfl⟩
      · simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits,
          simulateQ_spec_query] at supported
        rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.send_run _ _ _ _ _ _ rfl, support_map] at supported
        obtain ⟨_, _, rfl⟩ := supported
        exact ⟨_, rfl⟩
    | _ => exact absurd sending id

/-- The low coin query records no snapshot. -/
theorem coin_keep (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (before : Trace (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac) created owned
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) (some selected)) (.inl (.inl 1))).run before), result.2.2 = before.2 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run, support_map,
    Set.mem_image] at supported
  obtain ⟨_, _, rfl⟩ := supported
  rfl

/-- The single Test query of the control from a ledger without an earlier Test appends exactly one test snapshot. Its scope names the tested handle, and its saved state is the joint source/root state right after the low coin query of the Test. -/
theorem test_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (before : RootState (n := n) sharedTag hmac created owned)
    (fresh : before.1.ledger.test = none) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inl (.inr (.test (testHandle direction) testLeftSlice testRightSlice)))).run before),
      ∃ (selected : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
        (coin : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl (.inl 1)))
        (middle : Trace (n := n) sharedTag hmac created owned) (lower : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain),
        selected.handle = testHandle direction ∧
        (coin, middle) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac)
          created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
          (some selected) (.inl (.inl 1))).run before.2) ∧
        result.2.2.2 = before.2.2 ++ [⟨selected, lower,
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan middle.1.1.1.2).position, middle.1.1⟩] := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler, QueryImpl.flattenStateT,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map, Set.mem_image] at supported
  obtain ⟨⟨⟨reply, ledger⟩, trace⟩, reached, rfl⟩ := supported
  replace reached : ((reply, ledger), trace) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac) created owned
        (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope (Tagged sharedTag hmac) created owned
          (.inr (.test (testHandle direction) testLeftSlice testRightSlice)) before))
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler (taggedSetup sharedTag hmac).source.crypto
        (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P
        (.inr (.test (testHandle direction) testLeftSlice testRightSlice))).run before.1)).run before.2) := reached
  rw [test_inner _ _ _ _ fresh] at reached
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope, simulateQ_bind, simulateQ_spec_query,
    lower_coin, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨⟨coin, middle⟩, coinSupport, rest⟩ := reached
  refine ⟨⟨testHandle direction, testLeftSlice, testRightSlice, before.1.transcript.length + before.2.1.2.1.reads.length⟩,
    coin, middle, ?_⟩
  have kept := coin_keep sharedTag hmac created owned _ before.2 _ coinSupport
  cases direction with
  | beaconToServer =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at rest
    obtain ⟨sent, sendSupport, same⟩ := rest
    obtain ⟨lower, appended⟩ := send_snapshot sharedTag hmac created owned _ (.inr (.beaconSend 0 _)) trivial middle sent sendSupport
    refine ⟨lower, rfl, coinSupport, ?_⟩
    change trace.2 = _
    rw [show trace = sent.2 from congrArg Prod.snd same, appended, kept]
  | serverToBeacon =>
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at rest
    obtain ⟨sent, sendSupport, same⟩ := rest
    obtain ⟨lower, appended⟩ := send_snapshot sharedTag hmac created owned _ (.inr (.serverSend 1#u64 _)) trivial middle sent sendSupport
    refine ⟨lower, rfl, coinSupport, ?_⟩
    change trace.2 = _
    rw [show trace = sent.2 from congrArg Prod.snd same, appended, kept]


/-- The low coin query of the audited low model is the actual typed coin callback of the control. -/
theorem core_coin (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel (n := n) (Tagged sharedTag hmac) created owned (.inl (.inl 1)) =
      RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created owned (.inl 1) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.typed_actual]
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel
  rw [QueryImpl.apply_compose]
  change simulateQ _ (liftM (RegistrationNativeInterface.Spec.query (.inl 1))) = _
  rw [simulateQ_spec_query]
  unfold RegistrationNativePlatformPublicAdapterDispatcherCore.native RegistrationNativePlatformPublicAdapterRawModel.raw
  rw [QueryImpl.apply_compose, RegistrationNativePlatformPackedState.simulate_pack]
  change simulateQ _ (liftM (RegistrationNativeRawAdapter.TypedSpec.query (.inl 1))) = _
  rw [simulateQ_spec_query]
  rfl

/-- The joint source/root state after the instrumented low coin query carries the native state and platform of one supported actual typed coin callback of the control from the incoming native state and platform. -/
theorem coin_native (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control)
    (selected : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (before : Trace (n := n) sharedTag hmac created owned)
    (coin : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl (.inl 1))) (middle : Trace (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (coin, middle) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      selected (.inl (.inl 1))).run before) →
    ∃ chosen : Fin 2, ((chosen, middle.1.1.1.1.1.1.1), middle.1.1.1.1.1.1.2) ∈ support
      (((implementation sharedTag hmac created owned (.inl 1)).run before.1.1.1.1.1.1.1).run before.1.1.1.1.1.1.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨high, ⟨joint, called, rfl⟩, same⟩ := supported
  have middleEq := congrArg (fun outcome => outcome.2.1.1) same
  simp only at middleEq
  rw [← middleEq]
  have paired := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support (Tagged sharedTag hmac) created owned
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) (.inl (.inl 1))
    before.1.1 joint.2 joint.1 (by simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler,
      StateT.run] using called)).1
  have projected : (joint.1, joint.2.1.1.1.1) ∈ support
      ((fun result => (result.1, result.2.1.1.1)) <$>
        (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned (.inl (.inl 1))).run
          before.1.1.1) := by
    rw [support_map]
    exact ⟨(joint.1, joint.2.1), paired, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal, core_coin] at projected
  simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual, StateT.run, support_map,
    Set.mem_image] at projected
  obtain ⟨⟨⟨chosen, native⟩, platform⟩, drawn, same⟩ := projected
  refine ⟨chosen, ?_⟩
  simp only [Prod.mk.injEq] at same
  obtain ⟨_, pairEq⟩ := same
  rw [← pairEq]
  exact drawn

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.test_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.test_inner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.lower_coin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.lower_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.NativeSend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.NativeSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.send_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.send_snapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.coin_keep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.coin_keep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.test_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.test_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.core_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.core_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.coin_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest.coin_native
