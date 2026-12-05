-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordTyped

/-! The original typed command interface executes the closed concrete component controllers once. It preserves the original codec choices, all optional/Rust outcomes, per-call observations and actual reached Word/CTX state. Internal Build bookkeeping is eliminated only in the reply map; its actual source law supplies presence internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type} {base : OracleSpec I}

/-- Ordinary work keeps the same local observation list and the complete actually reached Word. -/
noncomputable def liftObserved (work : ServiceM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

/-- Exact lifting retains the same full head result and merely adds the unchanged local observations. -/
theorem lift_observed_run (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (liftObserved work).run before = (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := rfl

private theorem lift_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A)
    (native : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (law : (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before.2))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        (native.run (projectState key ctx.2.cache before.2))) :
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((liftObserved work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH native).run
          (before.1, projectState key ctx.2.cache before.2)) := by
  have mapped := congrArg (fun actual => (fun result => (result.1, (before.1, result.2))) <$> actual) law
  rw [lift_observed_run]
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
    simulateQ_map, StateT.run_map, Functor.map_map] using mapped

variable [primitive : AdapterSealPrimitive.Operations]

private def bundleBytes (result : RustM (Option (alloc.vec.Vec U8))) : RustM (Option Pqxdh.Bytes) := do
  let optional ← result
  .ok (optional.map TranscriptAuthParts.absSlice)

private def buildBytes (result : Option (RustM (Option (U64 × alloc.vec.Vec U8)))) :
    RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result.getD (.ok none)
  .ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

/-- The literal typed dispatcher runs every actual concrete controller with its original arguments, wire choice and ordered observations. No source key or interpretation function is a runtime argument. -/
noncomputable def typedQueries
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec))
  | .inl coin => liftObserved (BeaconFinish.beaconCoins coin)
  | .inr (.create edPin mlPin keyId) => liftObserved
      (BeaconCreate.create cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge edPin mlPin keyId)
  | .inr (.bundle owner) => liftObserved
      (bundleBytes <$> BeaconBundle.bundle cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge cfg.writer owner)
  | .inr (.accept packet) => ServerAccept.observed cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet
  | .inr (.build handle application) => liftObserved
      (buildBytes <$> Build.build cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle application)
  | .inr (.finish owner packet) => BeaconFinish.observed cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
      rootIndex owner packet
  | .inr (.hmac key message) => pure (cfg.setup.hmac.eval key message)
  | .inr (.hash bytes) => liftObserved (World.maskedQueries (.inr (.hash bytes)))
  | .inr (.serverSend key plaintext) => liftObserved
      (Records.recordQueries cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inl (plaintext, key))))
  | .inr (.serverRaw raw) => liftObserved
      (Records.recordQueries cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inl (.inr raw)))
  | .inr (.beaconSend owner plaintext) => liftObserved
      (Records.recordQueries cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inl plaintext)))
  | .inr (.beaconRaw owner raw) => liftObserved
      (Records.recordQueries cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inr raw)))

attribute [local irreducible] BeaconFinish.beaconCoins BeaconCreate.create BeaconBundle.bundle
  ServerAccept.observed Build.build BeaconFinish.observed World.maskedQueries Records.recordQueries
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptObservedH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishObservedH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH

/-- Every actual typed command restores its original reply, ordered observations and complete native Word marginal. Concrete callbacks and the Build presence fact are internal; only original conversion/length contracts and the incoming local prefix remain. -/
theorem typed_query_source
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (exposed : Bool) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before.2) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
        (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
          ((typedQueries cfg rootIndex exposed query).run before))).run ctx =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH cfg rootIndex exposed query).run
          (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
  cases query with
  | inl coin =>
    simp only [typedQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH,
      RegistrationNativeRawAdapter.TypedSpec, OracleSpec.add_apply_inl]
    apply lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
    have law := congrArg (fun actual => Prod.fst <$> actual)
      (BeaconFinish.beacon_coins_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal coin before.2 ctx held)
    simpa only [Functor.map_map, id_map'] using law
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      simp only [typedQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH,
        RegistrationNativeRawAdapter.TypedSpec, RegistrationNativeRawAdapter.CommandSpec,
        OracleSpec.add_apply_inr]
      apply lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
      have law := congrArg (fun actual => Prod.fst <$> actual)
        (BeaconCreate.create_source cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal edPin mlPin keyId before.2 ctx held)
      simpa only [Functor.map_map, id_map'] using law
    | bundle owner =>
      simp only [typedQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH,
        RegistrationNativeRawAdapter.TypedSpec, RegistrationNativeRawAdapter.CommandSpec,
        OracleSpec.add_apply_inr]
      apply lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
      have law := congrArg (fun actual => (fun result => (bundleBytes result.1, result.2)) <$> actual)
        (BeaconBundle.bundle_source cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge cfg.writer RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal owner before.2 ctx held)
      simp only [StateT.run_map, simulateQ_map, Functor.map_map] at law ⊢
      convert law using 1
      rfl
    | accept packet =>
      exact ServerAccept.observed_source cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed cfg.reserveRegistration
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
        cfg.setup.source world stop direction ordinal rootIndex packet before ctx held
    | build handle application =>
      simp only [typedQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH,
        RegistrationNativeRawAdapter.TypedSpec, RegistrationNativeRawAdapter.CommandSpec,
        OracleSpec.add_apply_inr]
      apply lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
      have law := congrArg (fun actual => (fun result => (buildBytes result.1, result.2)) <$> actual)
        (BuildFrontend.build_source cfg.setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          cfg.view converted cfg.failure length RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          world stop direction ordinal cfg.allocation cfg.erased cfg.credential cfg.reservePeer cfg.helper cfg.writer
          handle application before.2 ctx held)
      simp only [StateT.run_map, simulateQ_map, Functor.map_map] at law ⊢
      convert law using 1
      rfl
    | finish owner packet =>
      exact BeaconFinish.observed_source cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        world stop direction ordinal rootIndex owner packet before ctx held
    | hmac hmacKey message =>
      simp only [typedQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH,
        StateT.run_pure, simulateQ_pure, map_pure]
    | hash bytes =>
      simp only [typedQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH,
        RegistrationNativeRawAdapter.TypedSpec, RegistrationNativeRawAdapter.CommandSpec,
        OracleSpec.add_apply_inr]
      apply lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
      have law := World.masked_query_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal (.inr (.hash bytes)) before.2 ctx held
      simpa only [interpret_query_run, native_interpret_query_run, World.maskedNativeQueries,
        World.nativeQueries, Prod.map_def, id_eq, Functor.map_map,
        PqxdhRecordLiftInterface.EnvEffects, PqxdhRecordLiftInterface.CapabilitySpec,
        OracleSpec.add_apply_inr] using law
    | serverSend sender plain =>
      exact lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
        (Records.record_query_source cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame
          world stop direction ordinal cfg.route (.inl (.inl (plain, sender))) before.2 ctx held)
    | serverRaw raw =>
      exact lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
        (Records.record_query_source cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame
          world stop direction ordinal cfg.route (.inl (.inr raw)) before.2 ctx held)
    | beaconSend owner plain =>
      exact lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
        (Records.record_query_source cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame
          world stop direction ordinal cfg.route (.inr (owner, .inl plain)) before.2 ctx held)
    | beaconRaw owner raw =>
      exact lift_source _ cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal _ _ before ctx
        (Records.record_query_source cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame
          world stop direction ordinal cfg.route (.inr (owner, .inr raw)) before.2 ctx held)

/-- Every actual typed command preserves the full changing Word/CTX prefix from the SAME supported concrete callback, without a caller body, source, success or poststate certificate. -/
theorem typed_query_prefix
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (exposed : Bool) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before.2)
    (result : ((RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((typedQueries cfg rootIndex exposed query).run before))).run ctx)) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2.2 := by
  let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
  cases query with
  | inl coin =>
    simp only [typedQueries, lift_observed_run, simulateQ_map, StateT.run_map] at supported
    obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact BeaconFinish.beacon_coins_prefix RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal coin before.2 ctx held actual reached
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      simp only [typedQueries, lift_observed_run, simulateQ_map, StateT.run_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact BeaconCreate.create_prefix cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal edPin mlPin keyId before.2 ctx held actual reached
    | bundle owner =>
      simp only [typedQueries, lift_observed_run, simulateQ_map, StateT.run_map, Functor.map_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact BeaconBundle.bundle_prefix cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge cfg.writer RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal owner before.2 ctx held actual reached
    | accept packet =>
      exact ServerAccept.observed_prefix cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed cfg.reserveRegistration
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
        cfg.setup.source world stop direction ordinal rootIndex packet before ctx held result supported
    | build handle application =>
      simp only [typedQueries, lift_observed_run, simulateQ_map, StateT.run_map, Functor.map_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact BuildFrontend.build_prefix cfg.setup cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder world stop direction ordinal
        handle application before.2 ctx held actual reached
    | finish owner packet =>
      exact BeaconFinish.observed_prefix cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        world stop direction ordinal rootIndex owner packet before ctx held result supported
    | hmac hmacKey message =>
      simp only [typedQueries, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | hash bytes =>
      simp only [typedQueries, lift_observed_run, simulateQ_map, StateT.run_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      have flat : (actual.1.1, (actual.1.2, actual.2)) ∈ support
          ((interpret RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
            cfg.setup.source world stop direction ordinal World.maskedQueries (.inr (.hash bytes))).run (before.2, ctx)) := by
        rw [interpret_query_run, support_map]
        exact ⟨actual, reached, rfl⟩
      exact World.masked_query_prefix RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal (.inr (.hash bytes)) before.2 ctx held _ flat
    | serverSend sender plain =>
      simp only [typedQueries] at supported
      erw [lift_observed_run] at supported
      simp only [simulateQ_map, StateT.run_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact Records.record_query_prefix cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal
        cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inl (plain, sender))) before.2 ctx held actual reached
    | serverRaw raw =>
      simp only [typedQueries] at supported
      erw [lift_observed_run] at supported
      simp only [simulateQ_map, StateT.run_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact Records.record_query_prefix cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal
        cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inr raw)) before.2 ctx held actual reached
    | beaconSend owner plain =>
      simp only [typedQueries] at supported
      erw [lift_observed_run] at supported
      simp only [simulateQ_map, StateT.run_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact Records.record_query_prefix cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal
        cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inl plain)) before.2 ctx held actual reached
    | beaconRaw owner raw =>
      simp only [typedQueries] at supported
      erw [lift_observed_run] at supported
      simp only [simulateQ_map, StateT.run_map] at supported
      obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
      exact Records.record_query_prefix cfg.setup.source.crypto key cfg.setup.source world stop direction ordinal
        cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inr raw)) before.2 ctx held actual reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.liftObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.liftObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lift_observed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lift_observed_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordQueries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.observed_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_prefix]
