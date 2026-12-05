-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealFrame
/-! Actual ordinary seal/hash/writer leaves preserve their original native counts, shared cache and dynamic allocator state. These source equalities precede the selected nonce comparison and add no source or writer law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal
open PqxdhRecordLiftWorld (Primitive)
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen (charge hash)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}

noncomputable def service (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceSeal.SealSpec (StateT Primitive (StateT P ProbComp)) := fun query before => match query with
  | .inl input => pure (some (crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), charge .sealing before)
  | .inr (.inl bytes) => StateT.lift ((RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.hash bytes).run before)
  | .inr (.inr frame) => do
      let output ← RegistrationNativePlatformOrdinaryWriter.write reserve frame
      pure (output, charge .writer before)

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceSeal.SealSpec (StateT Primitive (StateT P ProbComp)) :=
  RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve ∘ₛ
    (RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift)

private theorem native_seal_apply (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (input : RawCtxSourceSeal.AeadInput)
    (before : RawCtxSharedPrimitive.SharedState Unit) :
    PqxdhDeploymentNative.primitives setup codec (.inr (.inl input)) before =
      pure (some (setup.source.crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), before) := rfl

private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl

private theorem sealing (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (input : RawCtxSourceSeal.AeadInput) (before : Primitive) :
    (PqxdhRecordLiftWorld.primitives setup codec (.inr (.inl input))).run before =
      pure (some (setup.source.crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), charge .sealing before) := by
  simp only [PqxdhRecordLiftWorld.primitives, StateT.run, native_seal_apply, simulateQ_pure,
    pure_apply, pure_bind, charge, RawCtxMixedOwner.callKind]

/-- Concrete AEAD/hash leaves use the original audit, and the real dynamic writer keeps the exact allocator result and poststate. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (request : RawCtxSourceSeal.SealSpec.Domain) :
    actual setup codec reserve request = service setup.source.crypto reserve request := by
  cases request with
  | inl input =>
    funext before
    apply StateT.ext
    intro previous
    change ((StateT.lift ((PqxdhRecordLiftWorld.primitives setup codec (.inr (.inl input))).run before) :
      StateT P ProbComp _).run previous) = _
    rw [sealing]
    simp only [StateT.run_lift, service, StateT.run_pure, pure_bind]
  | inr request => cases request with
    | inl bytes =>
      funext before
      simp only [actual, QueryImpl.apply_compose, RawCtxMixedOwner.sendLift, RawCtxSourceSeal.sealLift,
        simulateQ_spec_query, RegistrationNativePlatformOrdinaryWorld.primitives]
      have leaf := congrFun (RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.query setup codec (.inl bytes)) before
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.actual,
        QueryImpl.apply_compose, RawCtxMixedOwner.receiveLift, RawCtxSourceOpen.openLift,
        simulateQ_spec_query] at leaf
      change StateT.lift (PqxdhRecordLiftWorld.primitives setup codec (.inr (.inr (.inr (.inl bytes)))) before) = _
      rw [leaf]
      rfl
    | inr frame =>
      funext before
      simp only [actual, QueryImpl.apply_compose, RawCtxMixedOwner.sendLift, RawCtxSourceSeal.sealLift,
        simulateQ_spec_query, RegistrationNativePlatformOrdinaryWorld.primitives, service]
      rfl

/-- The whole actual seal preserves complete native and allocator state under the same audited dictionary. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) {Value : Type}
    (work : OracleComp RawCtxSourceSeal.SealSpec Value) :
    simulateQ (actual setup codec reserve) work = simulateQ (service setup.source.crypto reserve) work := by
  have handlers : actual setup codec reserve = service setup.source.crypto reserve := funext (query setup codec reserve)
  rw [handlers]

/-- Only the passive native audit is omitted. The authoritative cache and allocator state remain exact. -/
noncomputable def cacheService (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceSeal.SealSpec (StateT CtxRomAuth.CtxRO.QueryCache (StateT P ProbComp)) := fun request cache =>
  match request with
  | .inl input => pure (some (crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), cache)
  | .inr (.inl bytes) => StateT.lift ((simulateQ CtxRomAuth.ctxRandomOracle
      (RawCtxCanonicalSeal.romAdapter crypto RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter (.inr (.inl bytes)))).run cache)
  | .inr (.inr frame) => do
      let output ← RegistrationNativePlatformOrdinaryWriter.write reserve frame
      pure (output, cache)

/-- The cache marginal retains every effect of the real allocator, including rejection and its reached poststate. -/
theorem cache_query (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (request : RawCtxSourceSeal.SealSpec.Domain) (before : Primitive) :
    Prod.map id Prod.snd <$> (service crypto reserve request).run before =
      (cacheService crypto reserve request).run before.2 := by
  cases request with
  | inl input => rfl
  | inr request => cases request with
    | inl bytes =>
      have erased :
          (Prod.map id Prod.snd <$> (RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.hash bytes).run before) =
          (simulateQ CtxRomAuth.ctxRandomOracle
            (RawCtxCanonicalSeal.romAdapter crypto RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter (.inr (.inl bytes)))).run before.2 := by
        simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.service,
          RawCtxSourceOpen.romAdapter, RawCtxCanonicalSeal.romAdapter, simulateQ_map, simulateQ_spec_query] using
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_query crypto (.inl bytes) before
      apply StateT.ext
      intro previous
      change (Prod.map id Prod.snd <$>
        (StateT.lift ((RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.hash bytes).run before) : StateT P ProbComp _)).run previous =
        (StateT.lift ((simulateQ CtxRomAuth.ctxRandomOracle
          (RawCtxCanonicalSeal.romAdapter crypto RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter (.inr (.inl bytes)))).run before.2) : StateT P ProbComp _).run previous
      rw [StateT.run_map, StateT.run_lift, StateT.run_lift]
      simp only [bind_pure_comp, Functor.map_map]
      convert congrArg (Functor.map (fun result : Option Pqxdh.Bytes × CtxRomAuth.CtxRO.QueryCache => (result, previous))) erased using 1 <;>
        first | rfl | simp only [Functor.map_map]

    | inr frame =>
      apply StateT.ext
      intro previous
      simp only [service, cacheService, StateT.run, bind_pure_comp, Functor.map_map,
        Prod.map_def, id_eq, charge]


/-- Arbitrary adaptive native sealing keeps the full result/cache/allocator marginal, while its original audit remains private. -/
theorem cache_program (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) {Value : Type}
    (work : OracleComp RawCtxSourceSeal.SealSpec Value) (before : Primitive) :
    Prod.map id Prod.snd <$> (simulateQ (service crypto reserve) work).run before =
      (simulateQ (cacheService crypto reserve) work).run before.2 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.snd (cache_query crypto reserve) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cacheService' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cacheService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.actual includes [BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.primitives]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeSeal.cache_query]
