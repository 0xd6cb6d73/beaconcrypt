-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend
import BeaconcryptCore.Computational.RegistrationNativePublicationCosts
import BeaconcryptCore.Computational.RegistrationNativeWeightedContext
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The actual material-free backend has a derived uniform source bill: original signing and KEM sampler queries, full nonselected-cache misses, explicit public coins and conservative persistent seed installation. All source counting is on the free World tree, before probability interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform
open PqxdhRecordLiftInterface (WorldSpec EnvEffects effectLift effectKind)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform (effectBill)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_indicator weighted_add)
variable {n : Nat} {A : Type}


private theorem weighted_uniform (work : ProbComp A) (cap : Nat) (bounded : work.IsTotalQueryBound cap) :
    Weighted (fun _ => 1) work cap := by
  simpa only [ite_true, Nat.one_mul] using weighted_indicator (fun _ => True) 1 work cap ((isQueryBoundP_true_iff _ _).mpr bounded)

/-- Actual restricted effects retain their explicit public coin and administrative seed bills under the World embedding. -/
theorem effects (work : OracleComp (EnvEffects n) A) (cap : Nat) (bounded : Weighted effectBill work cap) :
    Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (simulateQ effectLift work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate effectBill _ _ work cap bounded
  intro request
  exact RegistrationNativeWeightedContext.query_bound (source := WorldSpec n) RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (.inr (.inl request))

/-- Two existing source class bounds combine into the literal weighted coin/seed bill. -/
theorem effect_budget (work : OracleComp (EnvEffects n) A) (qCoins qAdmin : Nat)
    (coins : work.IsQueryBoundP (fun query => effectKind query = .coin) qCoins)
    (admin : work.IsQueryBoundP (fun query => effectKind query = .administrative) qAdmin) :
    Weighted effectBill work (qCoins + 64 * qAdmin) := by
  have combined := weighted_add _ _ work _ _ (weighted_indicator _ 1 work qCoins coins) (weighted_indicator _ 64 work qAdmin admin)
  convert combined using 1
  · funext query
    unfold effectBill
    cases effectKind query <;> simp
  · simp only [Nat.one_mul]

/-- Every original primitive sampler keeps its actual uniform-query allowance through the World coin embedding. -/
theorem coins (work : ProbComp A) (cap : Nat) (bounded : work.IsTotalQueryBound cap) :
    Weighted (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (n := n))
      (simulateQ PqxdhRecordLiftInterface.coinLift work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => 1) _ _ work cap (weighted_uniform work cap bounded)
  intro query
  exact RegistrationNativeWeightedContext.query_bound (source := WorldSpec n) RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (.inr (.inl (.inl query)))

/-- Actual hidden-service probability queries are genuine unit-cost public coins, with their complete source continuation retained. -/
theorem key_coins (work : ProbComp A) (cap : Nat) (bounded : work.IsTotalQueryBound cap) :
    Weighted (effectBill (n := n)) (simulateQ RegistrationNativeHiddenService.coins work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => 1) _ _ work cap (weighted_uniform work cap bounded)
  intro query
  exact RegistrationNativeWeightedContext.query_bound (source := EnvEffects n) effectBill (.inl query)

/-- Actual known-output cache hits cost zero and misses cost at most 108 public byte queries. -/
theorem known (bytes : Pqxdh.Bytes) (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) :
    Weighted effectBill ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known bytes).run before) 108 := by
  cases cached : before.known bytes with
  | some value => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, cached]; trivial
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, cached, Weighted, isQueryBound_map_iff]
    exact key_coins _ 108 RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceKnown.output

/-- Every actual material-demand branch has the full 108-byte miss allowance, including aliases and refusals. -/
theorem demand (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : RegistrationNativeRelatedFamily.Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce)
    (message : RegistrationNativeRelatedFamily.Message) (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) :
    Weighted effectBill ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand source input inside candidate nonces message).run before) 108 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand
  dsimp only [StateT.run]
  split_ifs
  · cases realized : input message with
    | none => trivial
    | some bytes =>
      dsimp only
      split_ifs
      · exact (isQueryBound_map_iff _ _ _ _ _).mpr (known bytes _)
      · trivial
      · trivial
  · trivial

open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
variable {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

noncomputable def originalBill (qSign qKem : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.OriginalSpec n KemSK).Domain → Nat
  | .inl (.inr (.inl (.inr (.inl query)))) => RegistrationNativePublicationCosts.bill qSign query .coin +
      64 * RegistrationNativePublicationCosts.bill qSign query .administrative
  | .inl (.inr (.inl (.inr (.inr query)))) => effectBill query
  | .inl (.inr (.inr _)) => qKem
  | _ => 0

noncomputable def bill (qSign qKem : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain → Nat
  | .inl query => originalBill qSign qKem query.1
  | .inr _ => 108

variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce)
    (qSign qKem : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (kem : ∀ query before, ((provider query).run before).IsTotalQueryBound qKem)
include signing kem

/-- All actual backend leaves have their original primitive and public seed bill, with every pool/platform poststate retained. -/
theorem original (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.OriginalSpec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) :
    Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original setup wire sign seed scalar provider query).run before)
      (originalBill qSign qKem query) := by
  rcases query with (message | ((message | (publication | effect)) | query)) | record
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare,
      StateT.run, simulateQ_pure, map_pure, originalBill]; trivial
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, StateT.run_pure, originalBill]; trivial
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.publication,
      StateT.run, Weighted, isQueryBound_map_iff, originalBill]
    apply effects
    exact effect_budget _ _ _
      (RegistrationNativePublicationCosts.compiler_bound setup.source wire.frameWrite sign qSign signing publication before.receipts .coin)
      (RegistrationNativePublicationCosts.compiler_bound setup.source wire.frameWrite sign qSign signing publication before.receipts .administrative)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.effect,
      StateT.run_lift, bind_pure_comp, Weighted, isQueryBound_map_iff]
    exact RegistrationNativeWeightedContext.query_bound (source := WorldSpec n) RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (.inr (.inl effect))
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.routed, StateT.run, Weighted, isQueryBound_map_iff,
      originalBill] using coins ((provider query).run (before.pool, before.provider)) qKem (kem query _)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      StateT.run_lift, bind_pure_comp, Weighted, isQueryBound_map_iff]
    exact RegistrationNativeWeightedContext.query_bound (source := WorldSpec n) RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill (.inr (.inr record))

/-- The actual masked demand receives its explicit 108-byte allowance, while all original callbacks retain their source leaf bill. -/
theorem handler (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) :
    Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider nonces query).run before)
      (bill qSign qKem query) := by
  cases query with
  | inl query => exact original setup wire sign seed scalar provider qSign qKem signing kem query.1 before
  | inr message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys, StateT.run,
      Weighted, isQueryBound_map_iff, bill]
    exact effects _ 108 (demand setup.source _ _ candidate nonces message before.keys)

/-- Closing the actual backend through the canonical World retains its genuine uniform bill and all backend/World coordinates. -/
theorem closed (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider nonces query).run before).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.UniformRoute (bill qSign qKem query) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend, StateT.run, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.client setup codec route _ (bill qSign qKem query)
      (handler setup wire sign seed scalar candidate provider nonces qSign qKem signing kem query before.1) before.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.effect_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.effect_budget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.key_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.key_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.demand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.original

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.closed
