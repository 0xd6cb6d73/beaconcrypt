-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! Literal original frontend lowering retains its actual native/source coin bill, conservative seed-installation allowance and each external platform uniform query. No selected private key or source-run equation is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
open RegistrationNativePlatformPublicFrontendCaps (IsRecord)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add weighted_indicator)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

variable (qSign qKem : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
variable (kem : ∀ query before, ((provider query).run before).IsTotalQueryBound qKem)
include signing kem


/-- Every original source leaf retains its actual primitive, seed and external coin allowance under the saved closure. -/
theorem query (request : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower request)).run before).IsQueryBoundP UniformRoute
        (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native qSign qKem request) := by
  cases request with
  | inl request =>
    rcases request with (message | ((message | (publication | effect)) | kemQuery)) | record
    case inl.inr.inl.inl =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original, simulateQ_pure, StateT.run_pure,
        isQueryBoundP_pure]
    all_goals
      first
      | exact isQueryBoundP_pure _ _ _
      | simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
          RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePlatformPublicExternalLocal.IsExternal,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.bill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.originalBill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.effect_expansion] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.closed
            setup wire sign seed scalar candidate provider nonces qSign qKem signing kem codec route _ before
  | inr coin =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, PqxdhRecordLiftInterface.coinLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler]
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world, StateT.run, isQueryBoundP_map_iff,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
      RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativePlatformPublicExternalLocal.IsExternal,
      ite_true, Nat.mul_zero, Nat.zero_add] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.client setup codec route
        ((WorldSpec n).query (.inr (.inl (.inl coin))) : OracleComp (WorldSpec n) _) 1
        (RegistrationNativeWeightedContext.query_bound
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (.inr (.inl (.inl coin)))) before.2

/-- The full adaptive original frontend source tree retains its explicit combined uniform allowance and complete state. -/
theorem program (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A)
    (budget : Nat)
    (bounded : Weighted (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native qSign qKem) work budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work)).run before).IsQueryBoundP UniformRoute budget := by
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxBills.run_bound _ UniformRoute _
    (query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem) work budget bounded before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.program
