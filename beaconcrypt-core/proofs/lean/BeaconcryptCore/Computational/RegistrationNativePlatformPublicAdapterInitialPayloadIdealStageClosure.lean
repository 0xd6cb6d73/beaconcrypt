-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
/-! Literal saved frontend Stage work is the same charged current World/CTX client used by the public ideal source theorem. The complete opaque backend is retained exactly and never consulted by this transport. This is an AST source equation, not a claim that backend state is safe to disclose. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure
open CtxRomAuth
open PqxdhRecordLiftInterface (Slot)
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
variable {n : Nat} {I KemSK ProviderState Reader Response A : Type} {base : OracleSpec I}

/-- The literal saved closure executes each Stage query with the same actual World/CTX counters and retains the entire opaque backend unchanged. -/
theorem query (request : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage request).run before =
      (fun result => (result.1, (before.1,result.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source request).run before.2 := by
  cases request with
  | inl query => rfl
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source,
      StateT.run, bind_pure_comp, Functor.map_map]

/-- The whole adaptive saved Stage program preserves that exact source client and opaque backend, including every failure-dependent continuation. -/
theorem program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage work).run before =
      (fun result => (result.1, (before.1,result.2))) <$>
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source work).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind request next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, query, map_bind, bind_map_left]
    exact bind_congr fun result => ih result.1 (before.1,result.2)

/-- Literal current Frontend.stage work is the same complete source tree before the ordinary CTX reduction; no source run equation or state-image premise is supplied. -/
theorem frontend (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before =
      (fun result => (result.1, (before.1,result.2))) <$>
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source work).run before.2 := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.program setup codec route wire sign seed scalar candidate provider nonces]
  exact program work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.frontend
