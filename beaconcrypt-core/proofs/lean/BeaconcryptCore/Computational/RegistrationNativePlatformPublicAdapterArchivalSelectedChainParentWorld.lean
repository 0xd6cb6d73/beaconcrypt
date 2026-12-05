-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
/-! The complete record World retains the shared partial predecessor row under dynamic Server/Beacon routing. Runtime storage omits both selected chain bytes and seed bookkeeping. Canonical cell interpretation alone reconstructs source kernels; source equality does not supply a reached uniform miss or target independence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (State privateState native)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (nativeServer)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK P E Reader Response : Type} {baseSpec : OracleSpec I}
abbrev World := State RawCtxSelectedChain.Kernel
abbrev Backend (P : Type) := QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp))

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

def produce (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : World) : World :=
  {before with produced := before.produced ++ frames.map fun frame => (tag, frame)}

noncomputable def operation (base : Backend P) (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.OwnerOperation RawCtxSelectedChain.Kernel
      (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp)) :=
  RawCtxChainOwner.ownerImpl
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.calls
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.backend base) prior entry challenge)

noncomputable def serverStep (base : Backend P) (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) : StateT World (StateT P ProbComp) (RawCtxServerMixed.SourceSpec.Range query) :=
  fun before previous => match before.server with
  | none => match query with
      | .inl _ => pure ((none, before), previous)
      | .inr _ => pure ((.None, before), previous)
  | some server => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.serverTag query) result.2.2
      {before with server := some {server with records := result.1.1.2}, primitive := result.1.2}), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
        (operation base prior entry challenge) PqxdhRefinement.absBytes (fun _ => server.sender)
        route read query).run server.records).run before.primitive).run (previous, [])

theorem server_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (entry : Entry) (target : RootOutput) (route : RawCtxServerRouting.SenderDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : World) (previous : P) :
    ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.serverStep
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve route query).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.2), result.2)) <$>
        ((serverStep (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target) route codec.frameRead query).run before).run previous := by
  cases found : before.server with
  | none =>
      cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.serverStep,
        serverStep, native, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
        privateState, found, Option.map_none, StateT.run, map_pure] <;> rfl
  | some server =>
      have joint := RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.logged_server_source
        (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry target
        PqxdhRefinement.absBytes (fun _ : Unit => server.sender) route codec.frameRead query server.records before.primitive previous
      rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells.native_table] at joint
      have published := congrArg (fun computation => (fun result =>
        ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) result.2.2
          {native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before with
            server := some {nativeServer (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) server with records := result.1.1.2},
            primitive := result.1.2}), result.2.1)) <$> computation) joint
      simpa only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.serverStep,
        serverStep, native, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
        nativeServer, privateState, found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure,
        bind_pure_comp, map_apply, Functor.map_map, Prod.map_def, id_eq, operation, produce, PqxdhRecordLiftWorld.produce] using published

noncomputable def beaconStep (base : Backend P) (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse)
    (read : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    StateT World (StateT P ProbComp) (RawCtxMixedOwner.SourceSpec.Range query) := fun before previous =>
  match before.owners[owner]? with
  | none => pure ((PqxdhDeploymentNative.absent query, before), previous)
  | some phase => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
      {before with
        owners := before.owners.set owner result.1.1.2.1
        ownerRaw := Function.update before.ownerRaw owner result.1.1.2.2
        primitive := result.1.2}), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
        (operation base prior entry challenge) read query).run
        (phase, before.ownerRaw owner)).run before.primitive).run (previous, [])

theorem beacon_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (entry : Entry) (target : RootOutput) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : World) (previous : P) :
    ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beaconStep
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve owner query).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.2), result.2)) <$>
        ((beaconStep (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target) codec.frameRead owner query).run before).run previous := by
  cases found : before.owners[owner]? with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beaconStep,
        beaconStep, native, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
        privateState, List.getElem?_map, found, Option.map_none, StateT.run, map_pure]
      rfl
  | some phase =>
      have joint := RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentBeacon.logged_source
        (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry target
        codec.frameRead query (phase, before.ownerRaw owner) before.primitive previous
      rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells.native_table] at joint
      have published := congrArg (fun computation => (fun result =>
        ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
          {native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before with
            owners := (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before).owners.set owner result.1.1.2.phase,
            ownerRaw := Function.update before.ownerRaw owner result.1.1.2.rawAttempts,
            primitive := result.1.2}), result.2.1)) <$> computation) joint
      simpa only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.beaconStep,
        beaconStep, native, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native,
        privateState, List.getElem?_map, found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure,
        bind_pure_comp, map_apply, Functor.map_map, Prod.map_def, id_eq, operation, produce,
        PqxdhRecordLiftWorld.produce, List.map_set] using published

noncomputable def handler (base : Backend P) (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT World (StateT P ProbComp))
  | .inl (.inl input) => serverStep base prior entry challenge route read (.inl input)
  | .inl (.inr raw) => serverStep base prior entry challenge route read (.inr raw)
  | .inr (owner, .inl plaintext) => beaconStep base prior entry challenge read owner (.inl plaintext)
  | .inr (owner, .inr raw) => beaconStep base prior entry challenge read owner (.inr raw)

theorem query_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) (entry : Entry) (target : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World) (previous : P) :
    ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.handler
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve route (.inr (.inr query))).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.2), result.2)) <$>
        ((handler (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target) route codec.frameRead query).run before).run previous := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · exact server_source setup codec reserve prior entry target route (.inl input) before previous
  · exact server_source setup codec reserve prior entry target route (.inr raw) before previous
  · exact beacon_source setup codec reserve prior entry target owner (.inl plaintext) before previous
  · exact beacon_source setup codec reserve prior entry target owner (.inr raw) before previous

theorem program_source {Value : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) (entry : Entry) (target : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.handler
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve route (.inr (.inr query))) work).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.2), result.2)) <$>
        ((simulateQ (handler (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target) route codec.frameRead) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [query_source setup codec reserve prior entry target route query before previous, bind_map_left]
      exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.program_source
