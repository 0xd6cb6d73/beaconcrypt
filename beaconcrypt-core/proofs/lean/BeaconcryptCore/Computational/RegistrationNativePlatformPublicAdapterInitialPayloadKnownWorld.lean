-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
import BeaconcryptCore.Computational.RegistrationNativePlatformCtxCacheFrame
/-! Ordinary source record controllers use known post-initial kernels while the initial-key challenger privately owns the common hash cache. This state retains every live peer, owner, raw counter, produced frame, seed and role marker, together with public-effect accounting. Native/uniform analysis counters are projected explicitly. No initial-material key or hash cache is an executable state field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld
open Classical
open PqxdhRecordLiftInterface
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative (compile)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
variable {n : Nat} {P E ι KemSK Reader Response : Type} {base : OracleSpec ι}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem native_effects {A : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P × PqxdhRecordLiftWorld.Primitive)
    (result : A × (P × PqxdhRecordLiftWorld.Primitive))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary setup codec reserve) work).run before)) :
    result.2.2.1.effects = before.2.1.effects := by
  refine simulateQ_run_preservesInv _ (fun current => current.2.1.effects = before.2.1.effects) ?_ work before rfl result supported
  intro query previous retained after reached
  rcases query with request | (input | (input | (bytes | frame)))
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary,
      RegistrationNativePlatformOrdinaryWorld.primitives, PqxdhRecordLiftWorld.primitives,
      StateT.run, lift_apply, bind_apply, pure_apply, bind_pure_comp, Functor.map_map, support_map] at reached
  all_goals
    obtain ⟨inner, _called, rfl⟩ := reached
    exact retained

private theorem native_source {A : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (counts : PqxdhRecordLiftWorld.Counts)
    (previous : P) (before : SourceState) :
    (fun result => (result.1.1, (result.2, (result.1.2.1.effects, result.1.2.2)))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run
        (counts, before.cache)).run previous =
      (fun result => (result.1.1, (result.1.2, (counts.effects, result.2.cache)))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          ((simulateQ (compile setup.source reserve) work).run previous)).run before := by
  have actual := congrArg (fun computation =>
    (fun result => (result.1, (result.2.1, (counts.effects, result.2.2)))) <$> computation)
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.actual_program setup codec key decode reserve work counts previous before)
  have framed :
      (fun result => (result.1.1, (result.2, (result.1.2.1.effects, result.1.2.2)))) <$>
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run (counts, before.cache)).run previous =
      (fun result => (result.1.1, (result.2, (counts.effects, result.1.2.2)))) <$>
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run (counts, before.cache)).run previous := by
    rw [← bind_pure_comp, ← bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro result supported
    have retained := native_effects setup codec reserve work (previous, (counts, before.cache))
      (result.1.1, (result.2, result.1.2)) (by
        rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten, support_map]
        exact ⟨result, supported, rfl⟩)
    rw [retained]
  exact framed.trans (by simpa only [Functor.map_map] using actual)

structure State (n : Nat) where
  server : Option PqxdhRecordLiftWorld.Server
  owners : List PqxdhRecordLiftBeacon.Phase
  ownerRaw : Nat → Nat
  produced : List (PqxdhDeploymentInterface.FrameTag × PqxdhDeploymentNative.Frame)
  seeds : PqxdhRecordLiftLazyTable.State (PqxdhRecordLiftWorld.SeedSpec n)
  used : Slot n → Role → Bool
  effects : EffectKind → Nat

def erase (before : PqxdhRecordLiftWorld.State n) : State n :=
  ⟨before.server, before.owners, before.ownerRaw, before.produced, before.seeds, before.used, before.primitive.1.effects⟩

noncomputable def resolve (role : Role) : KernelRef n → StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) ratchet.concrete.ConcreteRatchetKernel
  | .known kernel => pure kernel
  | .hidden slot => fun before => do
      let result ← simulateQ PqxdhServerAuthCtxAmbient.coin ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds)
      pure (PqxdhRecordLiftWorld.kernel role result.1, { before with seeds := result.2 })

/-- The same actual persistent seed table supplies each role; source uniform instrumentation is the only omitted coordinate. -/
theorem resolve_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (role : Role) (reference : KernelRef n) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) ((resolve role reference).run (erase before))).run component =
      (fun result => ((result.1, erase result.2), component)) <$>
        (PqxdhRecordLiftWorld.resolve role reference).run before := by
  cases reference with
  | known kernel => simp only [resolve, PqxdhRecordLiftWorld.resolve, StateT.run_pure, simulateQ_pure, map_pure]
  | hidden slot =>
    have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins crypto key decode
      ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds) component
    dsimp only [StateT.run] at coins
    have forgotten := congrArg (fun computation => (fun result =>
      ((PqxdhRecordLiftWorld.kernel role result.1, { erase before with seeds := result.2 }), component)) <$> computation)
      (PqxdhRecordLiftWorld.countCoin_forget ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds) before.primitive.1.uniform)
    simp only [resolve, StateT.run, simulateQ_bind, simulateQ_pure, bind_apply, pure_apply]
    simp only [erase]
    rw [coins]
    simp only [bind_pure_comp]
    simpa only [PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.sampled, StateT.run,
      bind_pure_comp, Functor.map_map, erase] using forgotten.symm

def Unused (before : State n) (role : Role) : KernelRef n → Prop
  | .known _ => True
  | .hidden slot => before.used slot role = false

def markUsed (before : State n) (role : Role) : KernelRef n → State n
  | .known _ => before
  | .hidden slot => { before with used := Function.update before.used slot (Function.update (before.used slot) role true) }

noncomputable def installServer (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) :
    StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Bool := fun before =>
  match before.server with
  | none => pure (false, before)
  | some server =>
      if server.records.server.peers keyId = none ∧ Unused before .server reference then do
        let resolved ← (resolve .server reference).run before
        let next := markUsed resolved.2 .server reference
        let peers := Function.update server.records.server.peers keyId
          (some ⟨identity.identity, resolved.1, identity.associatedArray server.records.server.identity⟩)
        pure (true, { next with server := some { server with records := { server.records with server := { server.records.server with peers := peers } } } })
      else pure (false, before)

noncomputable def installBeacon (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) :
    StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Bool := fun before =>
  if before.owners[owner]? = some (.inactive .initSent) ∧ Unused before .beacon reference then do
    let resolved ← (resolve .beacon reference).run before
    let next := markUsed resolved.2 .beacon reference
    pure (true, { next with owners := before.owners.set owner (.established shell resolved.1) })
  else pure (false, before)

/-- Actual occupied/unused-role checks precede the identical persistent seed resolution and owned peer insertion. -/
theorem installServer_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (keyId : U64) (identity : PeerBinding) (reference : KernelRef n)
    (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) ((installServer keyId identity reference).run (erase before))).run component =
      (fun result => ((result.1, erase result.2), component)) <$>
        (PqxdhRecordLiftWorld.installServer keyId identity reference).run before := by
  unfold installServer PqxdhRecordLiftWorld.installServer
  simp only [StateT.run, erase]
  cases current : before.server with
  | none => simp only [simulateQ_pure, pure_apply, map_pure, current]
  | some server =>
    simp only [Unused, PqxdhRecordLiftWorld.Unused]
    split_ifs with allowed <;> try contradiction
    · simp only [simulateQ_bind, simulateQ_pure, bind_apply, pure_apply, map_bind]
      have resolved := resolve_source crypto key decode .server reference before component
      simp only [StateT.run, erase, current] at resolved
      rw [resolved, bind_map_left]
      apply bind_congr
      intro result
      simp only [map_pure, markUsed, PqxdhRecordLiftWorld.markUsed]
      cases reference <;> rfl
    · simp only [simulateQ_pure, pure_apply, map_pure, current]

/-- Actual pending-owner and unused-role checks retain the same kernel installation and every earlier refusal. -/
theorem installBeacon_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (owner : Nat) (shell : BeaconShell) (reference : KernelRef n)
    (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) ((installBeacon owner shell reference).run (erase before))).run component =
      (fun result => ((result.1, erase result.2), component)) <$>
        (PqxdhRecordLiftWorld.installBeacon owner shell reference).run before := by
  unfold installBeacon PqxdhRecordLiftWorld.installBeacon
  simp only [StateT.run, erase, PqxdhRecordLiftWorld.BeaconReady, Unused, PqxdhRecordLiftWorld.Unused]
  split_ifs with allowed <;> try contradiction
  · simp only [simulateQ_bind, simulateQ_pure, bind_apply, pure_apply, map_bind]
    have resolved := resolve_source crypto key decode .beacon reference before component
    simp only [StateT.run, erase] at resolved
    rw [resolved, bind_map_left]
    apply bind_congr
    intro result
    simp only [map_pure, markUsed, PqxdhRecordLiftWorld.markUsed]
    cases reference <;> rfl
  · simp only [simulateQ_pure, pure_apply, map_pure]

noncomputable def capability : QueryImpl (CapabilitySpec n) (StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .peerPresent keyId => fun before => pure ((before.server.bind fun server => server.records.server.peers keyId).isSome, before)
  | .ownerPresent owner => fun before => pure ((before.owners[owner]?).isSome, before)
  | .appendOwner _ _ phase => fun before => pure (before.owners.length, { before with owners := before.owners ++ [.inactive phase] })
  | .advanceOwner owner phase => fun before =>
      match before.owners[owner]? with
      | some (.inactive previous) =>
          if PqxdhRecordLiftWorld.LegalAdvance previous phase then
            pure (true, { before with owners := before.owners.set owner (.inactive phase) })
          else pure (false, before)
      | _ => pure (false, before)
  | .installServer keyId identity reference => installServer keyId identity reference
  | .installBeacon owner shell reference => installBeacon owner shell reference
  | .hash bytes => fun before => do
      let digest ← PqxdhServerAuthCtxAmbient.hash bytes
      pure (digest, before)

/-- Administrative source capabilities preserve the same refusals, owner phases, installation and persistent seed table, and perform no hash-cache operation. -/
theorem capability_nonhash (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (query : (CapabilitySpec n).Domain) (allowed : RegistrationNativePlatformCtxCacheFrame.NonHash query)
    (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) ((capability query).run (erase before))).run component =
      (fun result => ((result.1, erase result.2), component)) <$>
        (PqxdhRecordLiftWorld.capability query).run before := by
  cases query with
  | installServer keyId identity reference => exact installServer_source crypto key decode keyId identity reference before component
  | installBeacon owner shell reference => exact installBeacon_source crypto key decode owner shell reference before component
  | hash bytes => exact allowed.elim
  | peerPresent keyId | ownerPresent owner | appendOwner publicKey identity phase =>
    simp only [capability, PqxdhRecordLiftWorld.capability, StateT.run, erase, simulateQ_pure, pure_apply, map_pure]
  | advanceOwner owner phase =>
    simp only [capability, PqxdhRecordLiftWorld.capability, StateT.run, erase]
    cases found : before.owners[owner]? with
    | none => simp only [simulateQ_pure, pure_apply, map_pure]
    | some previous => cases previous with
      | established shell kernel => simp only [simulateQ_pure, pure_apply, map_pure]
      | inactive prior =>
        dsimp only
        split_ifs <;> simp only [simulateQ_pure, pure_apply, map_pure]

/-- The literal public hash uses exactly the same selected-component cache and retains the complete source state except its separate uniform counter. -/
theorem capability_hash (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (bytes : Pqxdh.Bytes) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
      (simulateQ (sourceImpl true decode crypto key) ((capability (.hash bytes)).run (erase before))).run
        { component with cache := before.primitive.2 } =
      (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
        (PqxdhRecordLiftWorld.capability (.hash bytes)).run before := by
  have exactHash := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.hash_source crypto key decode bytes
    { component with cache := before.primitive.2 }
  dsimp only [StateT.run] at exactHash
  have forgotten := congrArg (fun computation => (fun result => (result.1, (erase before, result.2))) <$> computation)
    (PqxdhRecordLiftWorld.countCoin_forget ((ctxRandomOracle ((), bytes)).run before.primitive.2) before.primitive.1.uniform)
  simp only [capability, StateT.run, simulateQ_bind, simulateQ_pure, bind_apply, pure_apply]
  rw [exactHash]
  simp only [bind_pure_comp]
  simpa only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, erase] using forgotten.symm

private theorem capability_cache (query : (CapabilitySpec n).Domain)
    (allowed : RegistrationNativePlatformCtxCacheFrame.NonHash query) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => (result.1, (erase result.2, before.primitive.2))) <$>
      (PqxdhRecordLiftWorld.capability query).run before =
      (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
        (PqxdhRecordLiftWorld.capability query).run before := by
  have framed := congrArg (fun computation =>
    (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$> computation)
    (RegistrationNativePlatformCtxCacheFrame.capability before.primitive.2 query allowed before)
  simpa only [Functor.map_map, Prod.map_def, id_eq, RegistrationNativePlatformCtxCacheFrame.replace,
    erase, Prod.mk.eta] using framed

private theorem capability_nonhash_project (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (query : (CapabilitySpec n).Domain) (allowed : RegistrationNativePlatformCtxCacheFrame.NonHash query)
    (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
      (simulateQ (sourceImpl true decode crypto key) ((capability query).run (erase before))).run
        { component with cache := before.primitive.2 } =
      (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
        (PqxdhRecordLiftWorld.capability query).run before := by
  have mapped := congrArg (fun computation => (fun result => (result.1.1, (result.1.2, result.2.cache))) <$> computation)
    (capability_nonhash crypto key decode query allowed before { component with cache := before.primitive.2 })
  simp only [Functor.map_map] at mapped
  exact mapped.trans (capability_cache query allowed before)

/-- All actual environment capabilities share the single component cache, including hashing, refused installations and every owner-phase gate. -/
theorem capability_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (query : (CapabilitySpec n).Domain) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
      (simulateQ (sourceImpl true decode crypto key) ((capability query).run (erase before))).run
        { component with cache := before.primitive.2 } =
      (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
        (PqxdhRecordLiftWorld.capability query).run before := by
  cases query <;> first
    | exact capability_hash crypto key decode _ before component
    | exact capability_nonhash_project crypto key decode _ (by trivial) before component

def chargeEffect (query : (EnvEffects n).Domain) (before : State n) : State n :=
  let kind := effectKind query
  { before with effects := Function.update before.effects kind (before.effects kind + 1) }

noncomputable def effects : QueryImpl (EnvEffects n) (StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .inl coin => fun before => do
      let reply ← simulateQ PqxdhServerAuthCtxAmbient.coin (unifSpec.query coin : ProbComp _)
      pure (reply, chargeEffect (.inl coin) before)
  | .inr request => fun before => (capability request).run (chargeEffect (.inr request) before)

/-- Every actual public effect, including caller coins and rejected administrative attempts, retains its charged ledger and source protocol/cache marginal. -/
theorem effects_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (query : (EnvEffects n).Domain) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
      (simulateQ (sourceImpl true decode crypto key) ((effects query).run (erase before))).run
        { component with cache := before.primitive.2 } =
      (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
        (PqxdhRecordLiftWorld.effects query).run before := by
  cases query with
  | inr request =>
    have actual := capability_source crypto key decode request (PqxdhRecordLiftWorld.chargeEffect (.inr request) before) component
    simp only [effects, PqxdhRecordLiftWorld.effects, StateT.run, erase, chargeEffect,
      PqxdhRecordLiftWorld.chargeEffect] at actual ⊢
    convert actual using 1 <;> rfl
  | inl coin =>
    have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins crypto key decode
      (unifSpec.query coin : ProbComp _) { component with cache := before.primitive.2 }
    dsimp only [StateT.run] at coins
    have forgotten := congrArg (fun computation => (fun reply =>
      (reply, (erase (PqxdhRecordLiftWorld.chargeEffect (.inl coin) before), before.primitive.2))) <$> computation)
      (PqxdhRecordLiftWorld.countCoin_forget (unifSpec.query coin : ProbComp _) before.primitive.1.uniform)
    simp only [effects, StateT.run, simulateQ_bind, simulateQ_pure, bind_apply, pure_apply]
    rw [coins]
    simp only [bind_pure_comp, Functor.map_map]
    simpa only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.sampled, StateT.run,
      bind_pure_comp, Functor.map_map, PqxdhRecordLiftWorld.chargeEffect, chargeEffect, erase] using forgotten.symm


def produce (tag : PqxdhDeploymentInterface.FrameTag) (frames : List PqxdhDeploymentNative.Frame) (before : State n) : State n :=
  { before with produced := before.produced ++ frames.map fun frame => (tag, frame) }

abbrev M (n : Nat) (P : Type) := StateT (State n) (StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))

noncomputable def serverStep (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain) :
    M n P (RawCtxServerMixed.SourceSpec.Range query) := fun before =>
  match before.server with
  | none => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, before)
  | some server => do
      let result ← simulateQ (compile setup.source reserve) (PqxdhDeploymentNative.logged
        ((MldsaServerRouting.handler PqxdhRefinement.absBytes
          (fun _ => server.sender) route codec.frameRead query).run server.records))
      pure (result.1.1, produce (PqxdhDeploymentNative.serverTag query) result.2
        { before with server := some { server with records := result.1.2 } })

noncomputable def beaconStep (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) : M n P (RawCtxMixedOwner.SourceSpec.Range query) := fun before =>
  match before.owners[owner]? with
  | none => pure (PqxdhDeploymentNative.absent query, before)
  | some phase => do
      let result ← simulateQ (compile setup.source reserve) (PqxdhDeploymentNative.logged
        ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))
      pure (result.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2
        { before with owners := before.owners.set owner result.1.2.phase, ownerRaw := Function.update before.ownerRaw owner result.1.2.rawAttempts })

/-- Actual dynamic Server record routing retains the full live peer/kernel/raw/log/P result while using the challenger's private cache. -/
theorem server_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : PqxdhRecordLiftWorld.State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1, (erase result.1.2, result.2, result.1.2.primitive.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous =
      (fun result => (result.1.1.1, (result.1.1.2, result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (((serverStep setup codec reserve route query).run (erase before)).run previous)).run
            { component with cache := before.primitive.2 } := by
  cases current : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStep,
      erase, current, StateT.run, pure_apply, simulateQ_pure, map_pure]
  | some server =>
    let work := PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
      (fun _ => server.sender) route codec.frameRead query).run server.records)
    have actual := native_source setup codec key decode reserve work
      before.primitive.1 previous { component with cache := before.primitive.2 }
    have mapped := congrArg (fun computation => (fun result =>
      (result.1.1.1, (produce (PqxdhDeploymentNative.serverTag query) result.1.2
        { erase before with server := some { server with records := result.1.1.2 }, effects := result.2.2.1 },
        result.2.1, result.2.2.2))) <$> computation) actual
    simpa only [RegistrationNativePlatformOrdinaryWorld.serverStep, serverStep, erase, current,
      work, StateT.run, bind_apply, pure_apply, bind_pure_comp, simulateQ_map, map_apply, Functor.map_map,
      produce, PqxdhRecordLiftWorld.produce, Prod.mk.eta] using mapped

/-- Every actual ordinary Beacon send/raw continuation retains its complete phase, skipped-kernel/raw state, frame log, effect ledger and platform result. -/
theorem beacon_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : PqxdhRecordLiftWorld.State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1, (erase result.1.2, result.2, result.1.2.primitive.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous =
      (fun result => (result.1.1.1, (result.1.1.2, result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (((beaconStep setup codec reserve owner query).run (erase before)).run previous)).run
            { component with cache := before.primitive.2 } := by
  cases current : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStep,
      erase, current, StateT.run, pure_apply, simulateQ_pure, map_pure]
  | some phase =>
    let work := PqxdhDeploymentNative.logged
      ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩)
    have actual := native_source setup codec key decode reserve work
      before.primitive.1 previous { component with cache := before.primitive.2 }
    have mapped := congrArg (fun computation => (fun result =>
      (result.1.1.1, (produce (PqxdhDeploymentNative.beaconTag owner) result.1.2
        { erase before with owners := before.owners.set owner result.1.1.2.phase, ownerRaw := Function.update before.ownerRaw owner result.1.1.2.rawAttempts, effects := result.2.2.1 },
        result.2.1, result.2.2.2))) <$> computation) actual
    simpa only [RegistrationNativePlatformOrdinaryWorld.beaconStep, beaconStep, erase, current,
      work, StateT.run, bind_apply, pure_apply, bind_pure_comp, simulateQ_map, map_apply, Functor.map_map,
      produce, PqxdhRecordLiftWorld.produce, Prod.mk.eta] using mapped

noncomputable def initializeWorld (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) : M n P Unit := fun before =>
  match before.server with
  | some _ => pure ((), before)
  | none => pure ((), { before with server := some (PqxdhRecordLiftWorld.importedServer created) })

def privateWork {A : Type} (work : StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) A) : M n P A :=
  fun before => StateT.lift (work.run before)

noncomputable def handler (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (M n P)
  | .inl created => initializeWorld created
  | .inr (.inl query) => privateWork (effects query)
  | .inr (.inr (.inl (.inl input))) => serverStep setup codec reserve route (.inl input)
  | .inr (.inr (.inl (.inr raw))) => serverStep setup codec reserve route (.inr raw)
  | .inr (.inr (.inr (owner, .inl plaintext))) => beaconStep setup codec reserve owner (.inl plaintext)
  | .inr (.inr (.inr (owner, .inr raw))) => beaconStep setup codec reserve owner (.inr raw)

def shell (before : State n) : CborRecordWorldClient.Shell :=
  ⟨before.server.map fun server => ⟨server.sender, fun keyId =>
      (server.records.server.peers keyId).map fun peer => peer.kernel.refined.control.send_sequence.val⟩,
    fun owner => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established ownerShell kernel => some ⟨ownerShell.identityKeyId, kernel.refined.control.send_sequence.val⟩⟩

noncomputable def guarded (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (M n P) := fun query before =>
  match CborRecordWorldClient.refusal query (shell before) with
  | some reply => pure (reply, before)
  | none => (handler setup codec reserve route query).run before

theorem initialize_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (before : PqxdhRecordLiftWorld.State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1, (erase result.1.2, result.2, result.1.2.primitive.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.liftWorld (PqxdhRecordLiftWorld.initializeServer created)).run before).run previous =
      (fun result => (result.1.1.1, (result.1.1.2, result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode crypto key) (((initializeWorld created).run (erase before)).run previous)).run
          { component with cache := before.primitive.2 } := by
  cases current : before.server <;> simp only [initializeWorld, PqxdhRecordLiftWorld.initializeServer,
    RegistrationNativePlatformOrdinaryWorld.liftWorld, StateT.run, erase, current,
    pure_apply, lift_apply, simulateQ_pure, map_pure]

theorem effects_joint (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (query : (EnvEffects n).Domain) (before : PqxdhRecordLiftWorld.State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1, (erase result.1.2, result.2, result.1.2.primitive.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.liftWorld (PqxdhRecordLiftWorld.effects query)).run before).run previous =
      (fun result => (result.1.1.1, (result.1.1.2, result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode crypto key) (((privateWork (effects query)).run (erase before)).run previous)).run
          { component with cache := before.primitive.2 } := by
  have mapped := congrArg (fun computation =>
    (fun result => (result.1, (result.2.1, previous, result.2.2))) <$> computation)
    (effects_source crypto key decode query before component).symm
  simpa only [RegistrationNativePlatformOrdinaryWorld.liftWorld, privateWork, StateT.run,
    lift_apply, simulateQ_map, map_apply, Functor.map_map] using mapped

/-- Every current ordinary World callback runs through the one cache-free executable interpreter, retaining all source protocol and platform observations and the effect ledger. -/
theorem handler_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1, (erase result.1.2, result.2, result.1.2.primitive.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route query).run before).run previous =
      (fun result => (result.1.1.1, (result.1.1.2, result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (((handler setup codec reserve route query).run (erase before)).run previous)).run
            { component with cache := before.primitive.2 } := by
  rcases query with created | request | request | ⟨owner, request⟩
  · exact initialize_source setup.source.crypto key decode created before previous component
  · exact effects_joint setup.source.crypto key decode request before previous component
  · cases request with
    | inl input => exact server_source setup codec key decode reserve route (.inl input) before previous component
    | inr raw => exact server_source setup codec key decode reserve route (.inr raw) before previous component
  · cases request with
    | inl plaintext => exact beacon_source setup codec key decode reserve owner (.inl plaintext) before previous component
    | inr raw => exact beacon_source setup codec key decode reserve owner (.inr raw) before previous component

/-- The actual CBOR cursor/refusal gate remains before all native and hash effects. -/
theorem guarded_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n) (previous : P) (component : SourceState) :
    (fun result => (result.1.1, (erase result.1.2, result.2, result.1.2.primitive.2))) <$>
      ((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route query).run before).run previous =
      (fun result => (result.1.1.1, (result.1.1.2, result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (((guarded setup codec reserve route query).run (erase before)).run previous)).run
            { component with cache := before.primitive.2 } := by
  have cursor : shell (erase before) = CborRecordWorldCursor.worldShell before := rfl
  cases refused : CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
  | none =>
    simpa only [RegistrationNativePlatformOrdinaryWorld.guarded, guarded, StateT.run, cursor, refused] using
      handler_source setup codec key decode reserve route query before previous component
  | some reply =>
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded, guarded, StateT.run, cursor, refused,
      pure_apply, simulateQ_pure, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_nonhash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_nonhash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initialize_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initialize_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded_source
