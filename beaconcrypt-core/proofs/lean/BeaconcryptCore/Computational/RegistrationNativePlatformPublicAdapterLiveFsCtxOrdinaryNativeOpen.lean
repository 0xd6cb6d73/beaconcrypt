-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld
import BeaconcryptCore.Computational.RegistrationNativeExtractedReceive
/-! Exact ordinary opening leaves retain the original native hash/opening counters and authoritative cache. Conditional AEAD attempts stay private. The deterministic AEAD and actual ROM draws are unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen
open PqxdhRecordLiftWorld (Primitive)
variable {I KemSK Reader Response : Type} {base : OracleSpec I}

def charge (kind : RawCtxMixedOwner.CallKind) (before : Primitive) : Primitive :=
  ({before.1 with native := Function.update before.1.native kind (before.1.native kind + 1)}, before.2)

/-- Count the original hash draw, with cache hits retaining their actual zero-draw cost. -/
noncomputable def hash (bytes : Pqxdh.Bytes) : StateT Primitive ProbComp (Option Pqxdh.Bytes) := fun before => do
  let result ← (simulateQ PqxdhRecordLiftWorld.countCoin ((CtxRomAuth.ctxRandomOracle ((), bytes)).run before.2)).run before.1.uniform
  pure (some result.1.1.toList, ({(charge .hash before).1 with uniform := result.2}, result.1.2))

noncomputable def service (crypto : Pqxdh.Crypto) : QueryImpl RawCtxSourceOpen.OpenSpec (StateT Primitive ProbComp)
  | .inl bytes => hash bytes
  | .inr input => fun before => pure (RawCtxSourceOpen.baseOpen crypto input, charge .opening before)

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    QueryImpl RawCtxSourceOpen.OpenSpec (StateT Primitive ProbComp) :=
  PqxdhRecordLiftWorld.primitives setup codec ∘ₛ (RawCtxMixedOwner.receiveLift ∘ₛ RawCtxSourceOpen.openLift)

private theorem map_apply {S A B : Type} (f : A → B) (work : StateT S ProbComp A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := StateT.run_map f work before

private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl

private theorem native_hash_apply (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (bytes : Pqxdh.Bytes)
    (before : RawCtxSharedPrimitive.SharedState Unit) :
    PqxdhDeploymentNative.primitives setup codec (.inr (.inr (.inr (.inl bytes)))) before = (do
      let result ← CtxRomAuth.ctxRandomOracle ((), bytes) before.2
      pure (some result.1.toList, (before.1, result.2))) :=
  RawCtxMixedShared.shared_hash _ _ _ bytes before

private theorem native_open_apply (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (input : RawCtxSourceOpen.BaseInput)
    (before : RawCtxSharedPrimitive.SharedState Unit) :
    PqxdhDeploymentNative.primitives setup codec (.inr (.inr (.inl input))) before =
      pure (RawCtxSourceOpen.baseOpen setup.source.crypto input, before) := rfl

/-- The actual counted primitive leaves are this private audit; no primitive/source equation is supplied by the caller. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (request : RawCtxSourceOpen.OpenSpec.Domain) : actual setup codec request = service setup.source.crypto request := by
  cases request with
  | inl bytes =>
    funext before
    simp only [actual, QueryImpl.apply_compose, RawCtxMixedOwner.receiveLift, RawCtxSourceOpen.openLift,
      simulateQ_spec_query, PqxdhRecordLiftWorld.primitives, native_hash_apply,
      StateT.run, bind_pure_comp, simulateQ_map, map_apply, Functor.map_map, service, hash, charge, RawCtxMixedOwner.callKind]
  | inr input =>
    funext before
    simp only [actual, QueryImpl.apply_compose, RawCtxMixedOwner.receiveLift, RawCtxSourceOpen.openLift,
      simulateQ_spec_query, PqxdhRecordLiftWorld.primitives,
      native_open_apply, StateT.run, simulateQ_pure, pure_apply, pure_bind,
      service, charge, RawCtxMixedOwner.callKind]

/-- Arbitrary adaptive source opening programs retain their entire original native counts and cache under the same concrete interpreter. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    {Value : Type} (work : OracleComp RawCtxSourceOpen.OpenSpec Value) :
    simulateQ (actual setup codec) work = simulateQ (service setup.source.crypto) work := by
  have handlers : actual setup codec = service setup.source.crypto := funext (query setup codec)
  rw [handlers]

/-- Dropping private counts exposes exactly the ordinary ROM opening leaf and the same authoritative cache. -/
theorem cache_query (crypto : Pqxdh.Crypto) (request : RawCtxSourceOpen.OpenSpec.Domain) (before : Primitive) :
    Prod.map id Prod.snd <$> (service crypto request).run before =
      (simulateQ CtxRomAuth.ctxRandomOracle (RawCtxSourceOpen.romAdapter crypto request)).run before.2 := by
  cases request with
  | inl bytes =>
    have erased := congrArg (Functor.map (fun value => (some value.1.toList, value.2)))
      (PqxdhRecordLiftWorld.countCoin_forget ((CtxRomAuth.ctxRandomOracle ((), bytes)).run before.2) before.1.uniform)
    simpa only [service, hash, StateT.run, bind_pure_comp, Functor.map_map, Prod.map, id_eq,
      RawCtxSourceOpen.romAdapter, simulateQ_map, simulateQ_spec_query, map_apply] using erased
  | inr input => rfl

/-- Every adaptive ordinary opening has the original full ROM result/cache marginal; the original native counters remain in the private audit. -/
theorem cache_program (crypto : Pqxdh.Crypto) {Value : Type} (work : OracleComp RawCtxSourceOpen.OpenSpec Value)
    (before : Primitive) :
    Prod.map id Prod.snd <$> (simulateQ (service crypto) work).run before =
      (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxSourceOpen.romAdapter crypto) work)).run before.2 := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.snd (cache_query crypto) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.charge' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.charge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.actual includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.primitives]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_query includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.countCoin_forget]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_query]
