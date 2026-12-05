-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformServerHashBounds
/-! Shared hash counts for the actual World-external archival Build leaves. The restricted known/hidden completion branch is counted by the existing source-syntax proof, and collapsing public coins into environment coins adds no hash. The AD transcript request is one separate hash; stored pins, occupancy, platform coins and entry lookups add none. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env coins effect collapse adHashEnv)
variable {n : Nat} {P S A E : Type}

/-- Exactly the shared World hash capability, excluding all public/native coins and administrative requests. -/
def Hash : (EnvEffects n).Domain → Prop
  | .inr (.hash _) => True
  | _ => False

/-- The shared-hash request tag is decidable without inspecting any secret state. -/
instance hashDecidable : DecidablePred (Hash (n := n)) := fun query => by
  cases query with
  | inl coin => simp only [Hash]; infer_instance
  | inr request => cases request <;> simp only [Hash] <;> infer_instance

/-- A stateful environment computation has the given actual shared-hash allowance from every incoming state. -/
def HashBound (work : StateT S (Env n) A) (cap : Nat) : Prop :=
  ∀ before, (work.run before).IsQueryBoundP Hash cap

/-- Collapsing the restricted source effect interface preserves its source-derived hash allowance. -/
theorem collapse_hash (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (cap : Nat) (bounded : RegistrationNativePlatformEffectHashBounds.Bounded work cap) :
    HashBound (collapse work) cap := by
  intro before
  apply (bounded before).simulateQ_of_step
  · intro query counted
    rcases query with effect | coin
    · cases effect with
      | inl coin => exact False.elim counted
      | inr request => cases request <;>
          simp_all [effect, Hash, RegistrationNativePlatformEffectHashBounds.IsHash, isQueryBoundP_query_iff]
    · exact False.elim counted
  · intro query uncounted
    rcases query with selected | coin
    · cases selected with
      | inl coin => simp [effect, Hash, isQueryBoundP_query_iff]
      | inr request => cases request <;>
          simp_all [effect, Hash, RegistrationNativePlatformEffectHashBounds.IsHash, isQueryBoundP_query_iff]
    · simp [effect, Hash, isQueryBoundP_query_iff]

/-- Arbitrary source platform or signer coins are forwarded without a shared hash request. -/
theorem coins_hash (work : ProbComp A) : (coins (n := n) work).IsQueryBoundP Hash 0 := by
  unfold coins
  apply (isQueryBoundP_false work 0).simulateQ_of_step
  · intro _ impossible
    exact impossible.elim
  · intro query _
    simp [RegistrationWorldCoinCompiler.envCoin, Hash, isQueryBoundP_query_iff]

/-- The real Build AD transcript callback contributes one shared hash request. -/
theorem ad_hash (request : registration.HashRequest) :
    (adHashEnv (n := n) request).IsQueryBoundP Hash 1 := by
  simp [adHashEnv, Hash]

variable [primitive : AdapterSealPrimitive.Operations]

/-- Both actual known and hidden completion branches contribute at most four hashes, from the source record/publication syntax. -/
theorem branch_hash (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (choice : RegistrationNativePairedChoice.Choice n) :
    HashBound (collapse (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased
      helper sign writer control initial choice)) 4 :=
  collapse_hash _ 4 (RegistrationNativePlatformServerHashBounds.branch source view failure allocation erased
    helper sign writer control initial choice)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.HashBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.HashBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.collapse_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.collapse_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.coins_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.coins_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.ad_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.ad_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.branch_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.branch_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.hashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.hashDecidable
