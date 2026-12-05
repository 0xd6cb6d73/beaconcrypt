-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowCodex
/-! Composition of the accepted low-query projections on the actual compiled public first phase. Startup establishes the joint invariant; public byte-size scope and invariant preservation are derived internally. The compared outcomes retain the full common state and disclosed archive.

The World-side start is the startup environment state together with any shared World whose analysis view `maskW` is that of the reached startup World. This covers the World after the KEM preparation, whose uniform-draw counter and coin-effect ledger have moved on. The ledger codec of the wrapped public program is independent of the entry-service wire `wire`, which also fixes the World codec `ledgerCodec wire` of `jointLow`; the actual objects use `wire = RegistrationNativeConcreteCodec.wire` and the ledger codec `ledgerCodec (canonicalWire RegistrationNativeConcreteCodec.wire)`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (JointA World maskW)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment (startA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary (coldOf)
open RegistrationWorldCoinCompiler (eraseCoin)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E I Value Reader Response : Type} {base : OracleSpec I}

/-- The joint invariant reads the shared World only through its owner list. -/
theorem inv_world (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (a : EA n mlSource KemSK P) (world other : World n)
    (owners : other.owners = world.owners) (prior : Inv created start (a, world)) : Inv created start (a, other) := by
  obtain ⟨placed, ⟨length, indices⟩, covered, fixed, started⟩ := prior
  exact ⟨placed, ⟨length.trans (congrArg List.length owners.symm), indices⟩, covered, fixed, started⟩

/-- The common view reads the shared World only through its analysis view `maskW`. -/
theorem view_world (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (a : EA n mlSource KemSK P) (world other : World n)
    (same : maskW other = maskW world) : viewJ created start (a, other) = viewJ created start (a, world) := by
  simp only [viewJ, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointA,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.joint,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.withWorld, same]

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup mlSource ensureInit identityIndex serverKeyId))
    (previous : P) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (world : World n)
    (ledger : maskW world = maskW initial.state.server.world.world.1)

omit primitive in
include ledger in
/-- The World-side start at any World with the analysis view of the reached startup World has the cold Codex view. -/
theorem start_view :
    viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) (startA previous (eraseInitial initial), world) =
      viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)
        ((coldOf (RegistrationNativeKemServerState.project initial.state) previous, ∅), []) := by
  rw [view_world _ _ _ (eraseCoin initial.state.server.world.world.1) world (ledger.trans (maskW_eraseCoin _).symm)]
  exact cold_view previous initial

omit primitive in
include supported ledger in
/-- The World-side start at any World with the analysis view of the reached startup World satisfies the joint invariant. -/
theorem start_inv :
    Inv initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) (startA previous (eraseInitial initial), world) := by
  have owners : (maskW world).owners = (maskW initial.state.server.world.world.1).owners :=
    congrArg PqxdhRecordLiftWorld.State.owners ledger
  exact inv_world _ _ _ (eraseCoin initial.state.server.world.world.1) world owners
    (cold_inv setup mlSource ensureInit identityIndex serverKeyId initial supported previous)

include supported ledger

/-- Both complete first-phase runs have exactly the same distribution of return value and accepted common view. No scope or whole-run alignment premise is supplied by the caller. -/
theorem first_views :
    Prod.map id (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)) <$> (simulateQ (jointLow setup checks representation writer initial.credential keyView failure allocation
  reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame) (RegistrationNativeLedger.wrap setup.source.crypto codec
  initial.public.serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
    (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work)))).run ((startA previous (eraseInitial initial), world)) =
      Prod.map id (viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)) <$> (simulateQ (codexNative setup checks representation initial.created selected prepared wire route reserveFrame
  writer initial.credential keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept) (RegistrationNativeLedger.wrap setup.source.crypto codec
  initial.public.serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
    (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work)))).run (((coldOf (RegistrationNativeKemServerState.project initial.state) previous, ∅), [])) := by
  have scopeProof := RegistrationNativePlatformPublicAdapterLedgerScope.full setup.source.crypto
    codec initial.public.serverKeyId bounds PqxdhDeploymentInterface.Mode.P work
  have left := joint_program setup checks representation initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) writer initial.credential keyView failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame (RegistrationNativeLedger.wrap setup.source.crypto codec
  initial.public.serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
    (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work))) scopeProof ((startA previous (eraseInitial initial), world))
    (start_inv setup ensureInit identityIndex serverKeyId initial supported previous world ledger)
  have right := codex_program setup checks representation initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) writer initial.credential keyView failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame (RegistrationNativeLedger.wrap setup.source.crypto codec
  initial.public.serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
    (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work))) (((coldOf (RegistrationNativeKemServerState.project initial.state) previous, ∅), []))
  rw [start_view initial previous world ledger] at left
  exact left.trans right.symm

/-- Every reached World-side first-phase outcome retains the full invariant needed for the original reveal and post continuation. -/
theorem first_inv :
    ∀ result ∈ support ((simulateQ (jointLow setup checks representation writer initial.credential keyView failure allocation
  reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame) (RegistrationNativeLedger.wrap setup.source.crypto codec
  initial.public.serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
    (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work)))).run ((startA previous (eraseInitial initial), world))), Inv initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) result.2 := by
  exact preserves_allowed (jointLow setup checks representation writer initial.credential keyView failure allocation
  reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame) RegistrationNativePlatformPublicAdapterLedgerScope.Allowed (Inv initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state))
    (fun query state _ prior => inv_preserved setup checks representation initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) writer initial.credential
      keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame
      query state prior)
    (RegistrationNativeLedger.wrap setup.source.crypto codec
  initial.public.serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
    (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work))) (RegistrationNativePlatformPublicAdapterLedgerScope.full setup.source.crypto
      codec initial.public.serverKeyId bounds PqxdhDeploymentInterface.Mode.P work)
    ((startA previous (eraseInitial initial), world)) (start_inv setup ensureInit identityIndex serverKeyId initial supported previous world ledger)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.inv_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.inv_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.view_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.view_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_views' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_views

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_inv
