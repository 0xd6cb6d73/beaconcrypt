-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceOrdinaryCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! Literal original frontend lowering retains its source-native hash bill plus one hash for each actual ongoing record query. Every native KEM/signing/publication and stateful external sampler stays in the saved source tree; probability-level output equality is not used for counting. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicFrontendCaps (IsRecord)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add weighted_indicator)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

variable (qSign qKem : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
include signing

/-- Each original source leaf keeps its own actual native hash bill and ongoing record allowance under the current closed lowering. -/
theorem query (request : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower request)).run before).IsQueryBoundP HashRoute
        (RegistrationNativePlatformPublicWorldBills.nativeBill (n := n) (KemSK := KemSK) qSign qKem .hash request + if IsRecord request then 1 else 0) := by
  cases request with
  | inl request =>
    rcases request with (message | ((message | (publication | effect)) | kem)) | record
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
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
          RegistrationNativePrimitiveCosts.coinCost, IsRecord,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.bill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.originalBill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.effect_hash] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.closed
            setup wire sign seed scalar candidate provider nonces qSign signing codec route _ before
  | inr coin =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, PqxdhRecordLiftInterface.coinLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler]
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world, StateT.run, isQueryBoundP_map_iff,
      RegistrationNativePlatformPublicWorldBills.nativeBill, IsRecord, ite_false, Nat.add_zero,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.Work,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.EffectWork] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.client setup codec route
        ((WorldSpec n).query (.inr (.inl (.inl coin))) : OracleComp (WorldSpec n) _) 0
        (by simp [isQueryBoundP_query_iff, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.Work,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.EffectWork]) before.2

/-- Every adaptive original frontend source tree keeps the combined native and ordinary-record hash allowance. -/
theorem program (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A)
    (budget : Nat)
    (bounded : Weighted (fun request => RegistrationNativePlatformPublicWorldBills.nativeBill (n := n) (KemSK := KemSK) qSign qKem .hash request +
      if IsRecord request then 1 else 0) work budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work)).run before).IsQueryBoundP HashRoute budget := by
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxBills.run_bound _ HashRoute _
    (query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing) work budget bounded before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.program
