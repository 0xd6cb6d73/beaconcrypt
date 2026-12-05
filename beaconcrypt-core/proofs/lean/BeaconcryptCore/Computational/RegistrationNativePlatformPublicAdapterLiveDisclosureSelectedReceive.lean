-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend
/-! The complete selected raw receive compiler is transported to the literal current native backend. Receive KDF/hash/open programs make no writer request, so the actual stateful allocator is retained unchanged without a writer-equivalence assumption. The real production table specialization derives its selected response internally. Rooted label construction and whole high-client cryptographic hybrid accounting remain separate consuming obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
variable {P E Metadata : Type}

/-- Production private KDF lookup and every actual receive leaf are the same current source computation; no writer call is present. -/
theorem native_production (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    RawCtxFunctionalFamily.native (A := P) source CborRawCanonicalBuild.canonicalWriter
        (PqxdhJointKdf.productionStream source.crypto) ∘ₛ RawCtxMixedOwner.receiveAdapter =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source source reserve ∘ₛ RawCtxMixedOwner.receiveAdapter := by
  have primitives : RawCtxFunctionalFamily.native (A := P) source CborRawCanonicalBuild.canonicalWriter
        (PqxdhJointKdf.productionStream source.crypto) ∘ₛ RawCtxMixedOwner.receiveLift =
      RawCtxSharedPrimitive.nativeImpl source.crypto (RawCtxSourceHkdf.kdfImpl source) := by
    funext query
    rcases query with request | (bytes | input)
    all_goals simp only [QueryImpl.apply_compose, RawCtxMixedOwner.receiveLift, simulateQ_spec_query]
    · rw [RawCtxFunctionalFamily.private_response]
      rfl
    all_goals simp [RawCtxFunctionalFamily.native, RawCtxFunctionalFamily.backend,
      QueryImpl.compose, RawCtxServerServices.nativeLift, RawCtxSelectiveKdfFamily.compiler,
      RawCtxRetainedTable.viewImpl, RawCtxProtocolBackend.backend]
    all_goals funext state
    all_goals simp [RawCtxServerServices.backendImpl, RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter,
      RawCtxSharedPrimitive.nativeImpl, QueryImpl.compose, StateT.run]

  funext query
  simp only [QueryImpl.apply_compose, RawCtxMixedOwner.receiveAdapter]
  rw [← QueryImpl.simulateQ_compose, primitives]
  conv => rhs; rw [← QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen.source_native]


/-- All current Native receive programs retain the literal KDF/hash/open effects, full optional result and P/cache; only analysis counters are projected. -/
theorem actual_source {I KemSK Reader Response A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxWholeOwner.PrimitiveSpec A)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (cache : CtxRomAuth.CtxRO.QueryCache) :
    (fun result => (result.1.1, result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RawCtxMixedOwner.receiveAdapter work)).run (counts, cache)).run previous =
    (simulateQ (RawCtxFunctionalFamily.native (A := P) setup.source CborRawCanonicalBuild.canonicalWriter
        (PqxdhJointKdf.productionStream setup.source.crypto) ∘ₛ RawCtxMixedOwner.receiveAdapter) work).run (previous, cache) := by
  rw [native_production setup.source reserve, QueryImpl.simulateQ_compose]
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_program setup codec reserve
    (simulateQ RawCtxMixedOwner.receiveAdapter work) (previous, (counts, cache))
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten] at actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinaryProject, Functor.map_map,
    Prod.map, id_eq] using actual

/-- The complete literal current raw receive has the fixed key-free selected compiler, on its actual real full response derived internally. Empty/malformed/refused/cached/future/opening-failure cases and whole owner publication all remain. -/
theorem actual_raw {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (target : RootOutput) (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State RawCtxSelectedMessageReveals.Kernel Metadata)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (before : SourceState) :
    let prior := PqxdhJointKdf.productionStream setup.source.crypto
    let output := prior (RawCtxSelectedParentPrivatePatch.targetAddress target)
    let key := (PqxdhOrderedChainHybrids.material output).1
    let nonce := (PqxdhOrderedChainHybrids.material output).2
    let next := PqxdhOrderedChainHybrids.nextChain output
    (fun result => (result.1.1, result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RawCtxMixedOwner.receiveAdapter
          ((RawCtxWholeOwner.rawReceive read bytes).run
            (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) owner)))).run
              (counts, before.cache)).run previous =
    (fun result => ((result.1.1,
      RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) result.1.2), result.2.1, result.2.2.cache)) <$>
      (RawCtxSelectedReceiveCompiler.evaluated setup.source key read
        (RawCtxSelectedReceiveCompiler.raw prior none target nonce next read bytes owner)).run (previous, before) := by
  dsimp only
  rw [actual_source]
  have compiled := RawCtxSelectedReceiveCompiler.native_raw setup.source CborRawCanonicalBuild.canonicalWriter
    (PqxdhJointKdf.productionStream setup.source.crypto) none
    (PqxdhOrderedChainHybrids.material (PqxdhJointKdf.productionStream setup.source.crypto (RawCtxSelectedParentPrivatePatch.targetAddress target))).1
    target
    (PqxdhOrderedChainHybrids.material (PqxdhJointKdf.productionStream setup.source.crypto (RawCtxSelectedParentPrivatePatch.targetAddress target))).2
    (PqxdhOrderedChainHybrids.nextChain (PqxdhJointKdf.productionStream setup.source.crypto (RawCtxSelectedParentPrivatePatch.targetAddress target)))
    read bytes owner (previous, before)
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.production_table] at compiled
  exact compiled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive.native_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive.native_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive.actual_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive.actual_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive.actual_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive.actual_raw
