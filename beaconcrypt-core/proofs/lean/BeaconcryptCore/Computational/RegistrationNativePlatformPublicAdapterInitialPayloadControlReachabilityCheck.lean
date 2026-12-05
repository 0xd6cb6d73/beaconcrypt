-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents
/-! A finite public checker for the unchanged frozen eligibility predicate. Only actual public accept/bundle receipts and created-owner indices are inspected; no secret state, private target selector or stronger publication relation is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ designationPrefix)
open PqxdhDeploymentTranscript
variable {Reader Response : Type}

def published (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (entries : List PqxdhDeploymentInterface.Entry) (accepted : PqxdhEd25519EufCma.Phase1Candidate)
    (pqKey : PqxdhKemIndCca.MlKem768PublicKey) (owner : Nat) : Bool :=
  match (bundleOf entries owner).bind (candidateOf codec) with
  | none => false
  | some value => decide (value.identityKey = accepted.identityKey) && decide (publishedPq value = some pqKey)

/-- The finite bundle comparison is precisely the existing broad public publication relation. -/
theorem published_iff (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (entries : List PqxdhDeploymentInterface.Entry) (accepted : PqxdhEd25519EufCma.Phase1Candidate)
    (pqKey : PqxdhKemIndCca.MlKem768PublicKey) (owner : Nat) :
    published codec entries accepted pqKey owner = true ↔ Publishes codec entries accepted pqKey owner := by
  unfold published Publishes
  cases found : (bundleOf entries owner).bind (candidateOf codec) with
  | none => simp
  | some value => simp

def check (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget) : Bool :=
  target.tokenPresent &&
    match (acceptOf (designationPrefix target.before) target.session).bind (candidateOf codec) with
    | none => false
    | some accepted => match acceptedKeys crypto accepted with
      | none => false
      | some keys => (List.range (summarize (designationPrefix target.before)).owners.length).any
          (published codec (designationPrefix target.before) accepted keys.2.pqKey)

/-- Finite public checking is equivalent to the exact original eligibility event on every public target. -/
theorem check_iff (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget) :
    check crypto codec target = true ↔ PublicJ crypto codec target := by
  unfold check PublicJ
  cases parsed : (acceptOf (designationPrefix target.before) target.session).bind (candidateOf codec) with
  | none => simp
  | some accepted =>
    cases verified : acceptedKeys crypto accepted with
    | none => simp [verified]
    | some keys =>
      rcases keys with ⟨identity, tuple⟩
      simp [verified, List.any_eq_true, published_iff]

/-- The original optional classical event is the same finite public check. No eligibility condition is changed. -/
theorem eligible_eq (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : Option PublicTarget) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible crypto codec target = target.any (check crypto codec) := by
  classical
  cases target with
  | none => rfl
  | some target =>
    change decide (PublicJ crypto codec target) = check crypto codec target
    by_cases valid : PublicJ crypto codec target
    · rw [decide_eq_true valid, (check_iff crypto codec target).2 valid]
    · have rejected : check crypto codec target = false := by
        cases result : check crypto codec target with
        | false => rfl
        | true => exact (valid ((check_iff crypto codec target).1 result)).elim
      rw [decide_eq_false valid, rejected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.published_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.published_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.check_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.eligible_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.eligible_eq
