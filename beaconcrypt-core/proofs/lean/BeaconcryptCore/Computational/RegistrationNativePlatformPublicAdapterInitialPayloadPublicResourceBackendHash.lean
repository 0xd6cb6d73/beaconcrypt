-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend
import BeaconcryptCore.Computational.RegistrationNativePublicationCosts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The actual masked backend's hash bill is measured on its free World source tree. Native preparation and full-output demand coins add no hash; actual publication and ordinary record callbacks retain their genuine source allowances. Source equality after probability interpretation is not used to infer query counts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash
open PqxdhRecordLiftInterface (WorldSpec EnvEffects effectLift effectKind)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld (Work EffectWork CapabilityWork)
variable {n : Nat} {A : Type}

/-- The resource category selects precisely the actual environment hash capability. -/
theorem effect_hash (query : (EnvEffects n).Domain) : EffectWork query ↔ effectKind query = .hash := by
  rcases query with coin | capability
  · simp [EffectWork, effectKind]
  · cases capability <;> simp [EffectWork, CapabilityWork, effectKind]

/-- Lifting genuine source effects into the World preserves the source hash count exactly. -/
theorem effects (work : OracleComp (EnvEffects n) A) (budget : Nat) (bounded : work.IsQueryBoundP EffectWork budget) :
    (simulateQ effectLift work).IsQueryBoundP Work budget := by
  apply RawCtxSourceOpen.simulate_bound _ EffectWork _ work budget bounded
  intro query
  simp only [effectLift, isQueryBoundP_query_iff, Work]
  by_cases hit : EffectWork query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

/-- Every original probability sampler has zero source hash or ordinary-record queries under the actual World coin route. -/
theorem coins (work : ProbComp A) : (simulateQ PqxdhRecordLiftInterface.coinLift work).IsQueryBoundP (Work (n := n)) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [PqxdhRecordLiftInterface.coinLift, isQueryBoundP_query_iff, Work, EffectWork, false_implies]

/-- Hidden-service source coins also add no native public hash, including all repeated cache-miss draws. -/
theorem key_coins (work : ProbComp A) :
    (simulateQ RegistrationNativeHiddenService.coins work).IsQueryBoundP (EffectWork (n := n)) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [RegistrationNativeHiddenService.coins, isQueryBoundP_query_iff, EffectWork, false_implies]

/-- The genuine persistent known-output dictionary draws no public hash on hits or misses. -/
theorem known (bytes : Pqxdh.Bytes) (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known bytes).run before).IsQueryBoundP EffectWork 0 := by
  cases cached : before.known bytes with
  | some value =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, cached]
    trivial
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, cached, isQueryBoundP_map_iff]
    exact key_coins _

/-- Every actual source demand branch adds zero hashes, including full-input aliases, overflow and unprepared refusals. -/
theorem demand (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : RegistrationNativeRelatedFamily.Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce)
    (message : RegistrationNativeRelatedFamily.Message) (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand source input inside candidate nonces message).run before).IsQueryBoundP EffectWork 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand
  dsimp only [StateT.run]
  split_ifs
  · cases realized : input message with
    | none => trivial
    | some bytes =>
      dsimp only
      split_ifs
      · exact (isQueryBoundP_map_iff _ _ _).mpr (known bytes _)
      · trivial
      · trivial
  · trivial

open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
variable {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

noncomputable def originalBill (qSign : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.OriginalSpec n KemSK).Domain → Nat
  | .inl (.inr (.inl (.inr (.inl query)))) => RegistrationNativePublicationCosts.bill qSign query .hash
  | .inl (.inr (.inl (.inr (.inr query)))) => if EffectWork query then 1 else 0
  | .inr _ => 1
  | _ => 0

noncomputable def bill (qSign : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain → Nat
  | .inl query => originalBill qSign query.1
  | .inr _ => 0

variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce)
    (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)

include signing

/-- Every actual original backend leaf has its literal free-World hash bill, including source publication, opaque KEM calls and ordinary records. -/
theorem original (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.OriginalSpec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original setup wire sign seed scalar provider query).run before).IsQueryBoundP Work
      (originalBill qSign query) := by
  rcases query with (message | ((message | (publication | effect)) | kem)) | record
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare,
      StateT.run, simulateQ_pure, map_pure, originalBill]
    trivial
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, StateT.run_pure, originalBill]
    trivial
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.publication,
      StateT.run, isQueryBoundP_map_iff, originalBill]
    apply effects
    apply OracleComp.IsQueryBoundP.of_imp (fun query counted => (effect_hash query).mp counted)
      (RegistrationNativePublicationCosts.compiler_bound setup.source wire.frameWrite sign qSign signing publication before.receipts .hash)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.effect,
      StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff, effectLift, isQueryBoundP_query_iff,
      Work, originalBill]
    intro counted
    simp only [counted, ite_true, Nat.zero_lt_succ]
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.routed, StateT.run, isQueryBoundP_map_iff,
      originalBill] using coins ((provider kem).run (before.pool, before.provider))
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original,
      StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, Work, originalBill, Nat.zero_lt_succ, true_implies]

/-- The genuine masked material-demand callback adds no hash and all other actual callbacks keep their original source bills. -/
theorem handler (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider nonces query).run before).IsQueryBoundP Work
      (bill qSign query) := by
  cases query with
  | inl query => exact original setup wire sign seed scalar provider qSign signing query.1 before
  | inr message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys, StateT.run,
      isQueryBoundP_map_iff, bill]
    exact effects _ 0 (demand setup.source _ _ candidate nonces message before.keys)

/-- Closing this actual source leaf through the saved canonical World retains its explicit hash bill and every backend/World coordinate. -/
theorem closed (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider nonces query).run before).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.HashRoute (bill qSign query) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend, StateT.run, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.client setup codec route _ (bill qSign query)
      (handler setup wire sign seed scalar candidate provider nonces qSign signing query before.1) before.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.effect_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.effect_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.key_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.key_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.demand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.original

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.closed
