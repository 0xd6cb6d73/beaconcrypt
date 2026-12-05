-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterialCaps
/-! The complete actual outer Finish retains its original primitive sampler bill, genuine masked dictionary and conservative source seed allowance. Native owner lookup, scalar materialization, indexed KEM routing and all failure continuations remain literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform (bill referenceBill)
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
variable (kem : ∀ query before, ((provider query).run before).IsTotalQueryBound qKem)
include signing kem

/-- Every literal actual response-prefix leaf keeps its original primitive coin and administrative seed bill. -/
theorem prefix_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ownerScalar query)).run before).IsQueryBoundP UniformRoute
        (referenceBill (n := n) (KemSK := KemSK) qSign qKem query.1) := by
  rcases query with ⟨message | ((message | common) | kemQuery), excluded⟩
  · cases ownerScalar with
    | none =>
      simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
        RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
        RegistrationNativePlatformPublicExternalLocal.IsExternal] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem
          (.inl (.inl (.inl message))) before
    | some ownerScalar =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      cases RegistrationNativeLocalMessage.materialize setup.joint setup.dh ownerScalar message with
      | none => exact isQueryBoundP_pure _ _ _
      | some message =>
        simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
          RegistrationNativePlatformPublicExternalLocal.IsExternal] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem
            (.inl (.inl (.inl message))) before
  · exact (excluded trivial).elim
  · have bounded := RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query
      setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem
      (.inl (.inl (.inr (.inl (.inr common))))) before
    rcases common with publication | effect
    · rcases publication with raw | signed
      · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
          RegistrationNativePublicationCosts.bill, RegistrationNativePublicationCosts.hashCost,
          RegistrationNativePlatformPublicExternalLocal.IsExternal] using bounded
      · cases signed <;>
          simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
            RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
            RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
            RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
            RegistrationNativePublicationCosts.bill, RegistrationNativePublicationCosts.hashCost,
            RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePlatformPublicExternalLocal.IsExternal] using bounded
    · cases kind : PqxdhRecordLiftInterface.effectKind effect <;>
        simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix,
          RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
          RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
          RegistrationNativePlatformPublicExternalLocal.IsExternal, kind] using bounded
  · rcases kemQuery with ordinary | (privateQuery | publicKey)
    · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix, RegistrationNativeKemRouting.route,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
        RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePlatformPublicExternalLocal.IsExternal] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem
          (.inl (.inl (.inr (.inr (.inl (.inl ordinary)))))) before
    · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix, RegistrationNativeKemRouting.route,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
        RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePlatformPublicExternalLocal.IsExternal] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem
          (.inl (.inl (.inr (.inr (.inr (.inl privateQuery)))))) before
    · simpa [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix, RegistrationNativeKemRouting.route,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, referenceBill, RegistrationNativeReferenceCosts.bill,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.native,
        RegistrationNativePlatformPublicWorldBills.nativeBill, RegistrationNativeRestrictedCosts.bill,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePlatformPublicExternalLocal.IsExternal] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceLowerUniform.query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem
          (.inl (.inl (.inr (.inr (.inl (.inr publicKey)))))) before

/-- The full actual Finish embedding retains its weighted source uniform bill across original prefix, masked demand and record completion. -/
theorem finish_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar query)).run before).IsQueryBoundP UniformRoute
        (bill (n := n) (KemSK := KemSK) qSign qKem query) := by
  cases query with
  | inl query => exact prefix_query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem ownerScalar query before
  | inr query =>
    cases query <;>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding, bill] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.server_query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem _ before

/-- Every actual adaptive Finish source continuation retains its explicit weighted uniform allowance under the shared closure. -/
theorem finish_program (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) A)
    (cap : Nat) (bounded : PqxdhRecordLiftCtxProgramBounds.Weighted (bill (n := n) (KemSK := KemSK) qSign qKem) work cap)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar) work)).run before).IsQueryBoundP UniformRoute cap := by
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxBills.run_bound _ UniformRoute _
    (finish_query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem ownerScalar) work cap bounded before

/-- The complete actual outer Finish retains owner lookup and all native failure results within its original primitive, dictionary and source seed allowance. -/
theorem finish (mldsa : RegistrationNativeMldsa.Source) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire mldsa selectedSlot knownKeys index packet).run front)).run before).IsQueryBoundP UniformRoute
      (12 * qKem + 236) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run]
  cases present : front.1.1.beacons[index]? with
  | none => exact isQueryBoundP_pure _ _ _
  | some owner =>
    simp only [simulateQ_map, map_apply, isQueryBoundP_map_iff]
    exact finish_program setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem owner.scalar _ _
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform.finish qSign qKem setup wire selectedSlot knownKeys packet owner.view front.1.1.environment) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.prefix_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.prefix_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFrontendFinishUniform.finish
