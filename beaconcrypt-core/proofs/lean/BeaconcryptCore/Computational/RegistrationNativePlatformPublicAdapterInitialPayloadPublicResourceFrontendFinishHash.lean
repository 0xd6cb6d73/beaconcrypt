-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterialCaps
/-! The complete current outer Finish and saved shared component keep the source-derived four-hash bound. Owner scalar materialization, native indexed KEM routing, public hashes and every malformed or refused source continuation remain actual. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash (FinishHash ReferenceHash)
open RegistrationNativePlatformPublicFrontendCaps (IsRecord)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

variable (qSign qKem : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
include signing qKem

/-- Every actual response prefix leaf keeps its original one-hash category, including scalar materialization and opaque KEM routing. -/
theorem prefix_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ownerScalar query)).run before).IsQueryBoundP HashRoute
        (if ReferenceHash n KemSK query.1 then 1 else 0) := by
  rcases query with ⟨message | ((message | common) | kem), excluded⟩
  · cases ownerScalar with
    | none =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, ReferenceHash, RegistrationNativeReferenceCosts.bill,
        RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill, IsRecord] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing
          (.inl (.inl (.inl message))) before
    | some ownerScalar =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      cases RegistrationNativeLocalMessage.materialize setup.joint setup.dh ownerScalar message with
      | none => exact isQueryBoundP_pure _ _ _
      | some message =>
        simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, ReferenceHash, RegistrationNativeReferenceCosts.bill,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill, IsRecord] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing
            (.inl (.inl (.inl message))) before
  · exact (excluded trivial).elim
  · have bounded := RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.query
      setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing
      (.inl (.inl (.inr (.inl (.inr common))))) before
    rcases common with publication | effect
    · rcases publication with raw | signed
      · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, ReferenceHash, RegistrationNativeReferenceCosts.bill,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
          RegistrationNativePublicationCosts.bill, RegistrationNativePublicationCosts.hashCost, IsRecord] using bounded
      · cases signed <;>
          simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
            RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, ReferenceHash, RegistrationNativeReferenceCosts.bill,
            RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
            RegistrationNativePublicationCosts.bill, RegistrationNativePublicationCosts.hashCost,
            RegistrationNativePrimitiveCosts.coinCost, IsRecord] using bounded
    · by_cases hit : PqxdhRecordLiftInterface.effectKind effect = .hash <;>
        simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, ReferenceHash, RegistrationNativeReferenceCosts.bill,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill, IsRecord, hit] using bounded
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    rw [← QueryImpl.simulateQ_compose]
    apply (isQueryBoundP_false (RegistrationNativeKemRouting.route false kem) 0).simulateQ_run_StateT_of_step
    intro request current
    simpa [ReferenceHash, RegistrationNativeReferenceCosts.bill, RegistrationNativePrimitiveCosts.coinCost,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
      RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill, IsRecord] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerHash.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing
        (.inl (.inl (.inr (.inr request)))) current

/-- The exact full Finish embedding retains public hash counts across response preparation, masked demand and source record work. -/
theorem finish_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar query)).run before).IsQueryBoundP HashRoute
        (if FinishHash n KemSK query then 1 else 0) := by
  cases query with
  | inl query =>
    by_cases counted : ReferenceHash n KemSK query.1 <;>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding, FinishHash, counted, ite_true, ite_false] using
        prefix_query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing ownerScalar query before
  | inr query =>
    cases query <;>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding, FinishHash] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.server_query setup codec route wire sign seed scalar candidate provider nonces qSign signing _ before

/-- Every adaptive actual Finish continuation retains its genuine full public hash allowance under the saved closure. -/
theorem finish_program (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) A)
    (budget : Nat) (bounded : work.IsQueryBoundP (FinishHash n KemSK) budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar) work)).run before).IsQueryBoundP HashRoute budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  exact finish_query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing ownerScalar query current

/-- One complete actual outer Finish keeps the four-hash source envelope, retaining consumed-owner lookup and every source failure result. -/
theorem finish (mldsa : RegistrationNativeMldsa.Source) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire mldsa selectedSlot knownKeys index packet).run front)).run before).IsQueryBoundP HashRoute 4 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run]
  cases present : front.1.1.beacons[index]? with
  | none => exact isQueryBoundP_pure _ _ _
  | some owner =>
    simp only [simulateQ_map, map_apply, isQueryBoundP_map_iff]
    exact finish_program setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing owner.scalar _ 4
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash.finish setup wire selectedSlot knownKeys packet owner.view front.1.1.environment) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.prefix_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.prefix_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishHash.finish
