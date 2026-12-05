-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSealBackend
/-! Actual physical first-record KDF support determines the literal functional-source replies internally. The flattened shared backend and persistent platform state remain in the trace; no static record writer is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformSdkReification (Backend)
variable {n :Nat} {I KemSK P Reader Response :Type} {base :OracleSpec I}

noncomputable def records (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :Setup base KemSK) (codec :Codec Reader Response) :
    QueryImpl RegistrationRecordPrimitives.Spec (StateT (Backend n KemSK×P) ProbComp) :=fun query before=>
  (fun result=>(result.1.1,result.1.2,result.2)) <$>
    ((RegistrationNativePlatformPublicAdapterSealBackend.records coins setup codec query).run before.1).run before.2

private theorem pure_apply {q :Type→Type} [Monad q] {State Value :Type} (value :Value) (before :State) :
    (pure value :StateT State q Value) before=pure (value,before) :=rfl

private theorem bind_apply {q :Type→Type} [Monad q] {State A B :Type}
    (work :StateT State q A) (next :A→StateT State q B) (before :State) :
    (work >>=next) before=(do let result←work before;next result.1 result.2) :=rfl

private theorem primitive_kdf (setup :Setup base KemSK) (codec :Codec Reader Response)
    (request :ratchet.SymmetricRatchetKdfRequest) (before :PqxdhRecordLiftWorld.Primitive) :
    ∃after,(PqxdhRecordLiftWorld.primitives setup codec (.inl request)).run before=
      pure (RawCtxSourceHkdf.response setup.source.crypto request,after) :=by
  change ∃after,PqxdhRecordLiftWorld.primitives setup codec (.inl request) before=
    pure (RawCtxSourceHkdf.response setup.source.crypto request,after)
  simp only [PqxdhRecordLiftWorld.primitives,PqxdhDeploymentNative.primitives,
    RawCtxMixedShared.sharedImpl,QueryImpl.apply_compose,RawCtxMixedShared.sharedAdapter,
    simulateQ_spec_query]
  have native:RawCtxSharedPrimitive.nativeImpl setup.source.crypto (RawCtxSourceHkdf.kdfImpl setup.source) (.inl request)=
      (pure (RawCtxSourceHkdf.response setup.source.crypto request) :StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp _):=rfl
  rw [native,StateT.run_pure,simulateQ_pure,StateT.run_pure,pure_bind]
  exact ⟨_,rfl⟩

/-- Physical initialization retains the exact original initial-HKDF response and persistent state. -/
theorem initial_run (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :Setup base KemSK) (codec :Codec Reader Response) (request :ratchet.InitialRatchetKdfRequest)
    (before :Backend n KemSK×P) :
    (records coins setup codec (.initialKdf request)).run before=
      pure (.Some (RawCtxSourceHkdf.initialResponse setup.source.crypto request),before) :=by
  simp only [records,RegistrationNativePlatformPublicAdapterSealBackend.records,
    RegistrationNativePlatformPublicAdapterRecordBackend.records,QueryImpl.apply_compose,
    RegistrationRecordPrimitives.callbacks,simulateQ_pure,StateT.run]
  rw [pure_apply,simulateQ_pure,pure_apply,map_pure]

/-- Physical ratchet HKDF returns the same complete functional stream while retaining its actual reached backend. -/
theorem ratchet_run (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :Setup base KemSK) (codec :Codec Reader Response) (request :ratchet.SymmetricRatchetKdfRequest)
    (before :Backend n KemSK×P) :
    ∃after,(records coins setup codec (.ratchetKdf request)).run before=
      pure (.Some (RawCtxSourceHkdf.response setup.source.crypto request),after,before.2) :=by
  simp only [records,RegistrationNativePlatformPublicAdapterSealBackend.records,
    RegistrationNativePlatformPublicAdapterRecordBackend.records,QueryImpl.apply_compose,
    RegistrationRecordPrimitives.callbacks,MldsaSharedNative.recordLift,simulateQ_bind,simulateQ_spec_query,
    simulateQ_pure,RegistrationNativePlatformPublicAdapterRecordBackend.shared,
    StateT.run]
  simp only [bind_apply,RegistrationNativePlatformPublicAdapterRecordBackend.record,pure_apply]
  obtain ⟨after,primitive⟩:=primitive_kdf setup codec request before.1.world.primitive
  rw [primitive,map_pure,pure_bind,simulateQ_pure,pure_apply,map_pure]
  exact ⟨_,rfl⟩

/-- The same actual stateful source trace supplies both concrete KDF replies; callers do not provide reply equalities. -/
theorem trace_replies (coins :QueryImpl unifSpec (StateT P ProbComp))
    (setup :Setup base KemSK) (codec :Codec Reader Response)
    {sealing :RegistrationNativePlatformRecordTrace.Seal (Backend n KemSK×P)}
    {hash :RegistrationNativePlatformRecordTrace.Hash (Backend n KemSK×P)}
    {write :RegistrationNativePlatformRecordTrace.Write (Backend n KemSK×P)}
    {initial :registration.ServerInitialKdf} {completed :registration.ServerResponseHash} {before after :Backend n KemSK×P}
    (trace :RegistrationNativePlatformRecordTrace.Trace (records coins setup codec) sealing hash write initial completed before after) :
    trace.initialReply=.Some (RawCtxSourceHkdf.initialResponse setup.source.crypto trace.initialRequest) ∧
    trace.ratchetReply=.Some (RawCtxSourceHkdf.response setup.source.crypto trace.ratchetRequest) :=by
  constructor
  · have called:=trace.initialCalled
    rw [initial_run] at called
    simp only [support_pure,Set.mem_singleton_iff] at called
    exact congrArg Prod.fst called
  · have called:=trace.ratchetCalled
    obtain ⟨next,run⟩:=ratchet_run coins setup codec trace.ratchetRequest trace.first
    rw [run] at called
    simp only [support_pure,Set.mem_singleton_iff] at called
    exact congrArg Prod.fst called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.initial_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.initial_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.ratchet_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.ratchet_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.trace_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.trace_replies
