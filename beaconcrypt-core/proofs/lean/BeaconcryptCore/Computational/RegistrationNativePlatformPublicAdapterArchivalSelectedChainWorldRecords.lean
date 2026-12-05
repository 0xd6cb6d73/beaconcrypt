-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
/-! Complete dynamic source record operations on the opaque-chain World. One original native counter/CTX state and platform state serve every owner; all attempted frames, including writer failures, are retained in the original produced history. Target bytes occur only in the real-source comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I}
abbrev World (n : Nat) := State n RawCtxSelectedChain.Kernel
abbrev M (n : Nat) (P : Type) := StateT (World n) (StateT P ProbComp)

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

def produce (tag : PqxdhDeploymentInterface.FrameTag)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : World n) : World n :=
  { before with produced := before.produced ++ frames.map fun frame => (tag, frame) }

noncomputable def operation (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.OwnerOperation RawCtxSelectedChain.Kernel
      (StateT PqxdhRecordLiftWorld.Primitive
        (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ProbComp)) :=
  RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.calls
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) challenge)

noncomputable def serverStep (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) :
    M n P (RawCtxServerMixed.SourceSpec.Range query) := fun before previous =>
  match before.server with
  | none => match query with
      | .inl _ => pure ((none, before), previous)
      | .inr _ => pure ((.None, before), previous)
  | some server => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.serverTag query) result.2.2
      { before with server := some { server with records := result.1.1.2 }, primitive := result.1.2 }), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
        (operation setup codec reserve challenge) PqxdhRefinement.absBytes (fun _ => server.sender)
        route codec.frameRead query).run server.records).run before.primitive).run (previous, [])

/-- The complete actual Server record callback, including stored AD, every peer, native counters/cache, platform effects and failed-writer history, is the opaque-chain callback under native interpretation. -/
theorem server_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run
      (native (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((serverStep setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route query).run before).run previous := by
  cases found : before.server with
  | none => cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStep,
      native, found, Option.map_none, StateT.run, map_pure] <;> rfl
  | some server =>
    have joint := RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.logged_server_source setup codec reserve target
      PqxdhRefinement.absBytes (fun _ : Unit => server.sender) route codec.frameRead query server.records before.primitive previous
    have published := congrArg (fun computation => (fun result =>
      ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) result.2.2
        { native (RawCtxSelectedChain.nativeKernel target) before with
          server := some { nativeServer (RawCtxSelectedChain.nativeKernel target) server with records := result.1.1.2 },
          primitive := result.1.2 }), result.2.1)) <$> computation) joint
    simpa only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStep, native, nativeServer,
      found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure, bind_pure_comp,
      map_apply, Functor.map_map, Prod.map_def, id_eq, operation, produce, PqxdhRecordLiftWorld.produce] using published

noncomputable def beaconStep (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    M n P (RawCtxMixedOwner.SourceSpec.Range query) := fun before previous =>
  match before.owners[owner]? with
  | none => pure ((PqxdhDeploymentNative.absent query, before), previous)
  | some phase => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
      { before with
        owners := before.owners.set owner result.1.1.2.1
        ownerRaw := Function.update before.ownerRaw owner result.1.1.2.2, primitive := result.1.2 }), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
        (operation setup codec reserve challenge) codec.frameRead query).run
          (phase, before.ownerRaw owner)).run before.primitive).run (previous, [])

/-- Absent owners, every inactive phase, established kernels, actual raw attempts and failed-writer histories retain the identical full original Beacon World/platform computation. -/
theorem beacon_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run
      (native (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((beaconStep setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) owner query).run before).run previous := by
  cases found : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStep, native,
      List.getElem?_map, found, Option.map_none, StateT.run, map_pure]
    rfl
  | some phase =>
    have joint := RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.logged_source setup codec reserve target
      codec.frameRead query (phase, before.ownerRaw owner) before.primitive previous
    have published := congrArg (fun computation => (fun result =>
      ((result.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
        { native (RawCtxSelectedChain.nativeKernel target) before with
          owners := (native (RawCtxSelectedChain.nativeKernel target) before).owners.set owner result.1.1.2.phase
          ownerRaw := Function.update before.ownerRaw owner result.1.1.2.rawAttempts
          primitive := result.1.2 }), result.2.1)) <$> computation) joint
    simpa only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStep, native,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native,
      List.getElem?_map, found, Option.map_some, StateT.run, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, map_apply, Functor.map_map, Prod.map_def, id_eq, operation, produce,
      PqxdhRecordLiftWorld.produce, List.map_set] using published

noncomputable def handler (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (M n P)
  | .inl (.inl input) => serverStep setup codec reserve challenge route (.inl input)
  | .inl (.inr raw) => serverStep setup codec reserve challenge route (.inr raw)
  | .inr (owner, .inl plaintext) => beaconStep setup codec reserve challenge owner (.inl plaintext)
  | .inr (owner, .inr raw) => beaconStep setup codec reserve challenge owner (.inr raw)

/-- Every original ordinary-record source query in either role has the same complete opaque-chain World/platform interpretation. -/
theorem query_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World n) (previous : P) :
    ((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))).run
      (native (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((handler setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route query).run before).run previous := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  · exact server_source setup codec reserve target route (.inl input) before previous
  · exact server_source setup codec reserve target route (.inr raw) before previous
  · exact beacon_source setup codec reserve target owner (.inl plaintext) before previous
  · exact beacon_source setup codec reserve target owner (.inr raw) before previous

/-- Every adaptive ordinary-record program keeps the complete original World, shared CTX/native state, writer journal and dynamic platform poststate under the same opaque-chain interpreter. -/
theorem program_source {Value : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World n) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))) work).run
      (native (RawCtxSelectedChain.nativeKernel target) before)).run previous =
      (fun result => ((result.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.2), result.2)) <$>
        ((simulateQ (handler setup codec reserve
          (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)) route) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query_source setup codec reserve target route query before previous, bind_map_left]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords.program_source
