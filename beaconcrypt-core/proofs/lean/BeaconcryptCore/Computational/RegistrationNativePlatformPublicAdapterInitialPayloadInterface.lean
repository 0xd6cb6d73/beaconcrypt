-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLowSpec
/-! A named private-application observation for the current public adapter. Every Finish and every ordinary receive exposes only its success bit. The challenge operands contain both alternatives, never the privately selected Build input. This interface states no cryptographic security result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface
abbrev Command := RegistrationNativePlatformPublicAdapterInterface.Command
abbrev SourceSpec := RegistrationNativePlatformPublicAdapterInterface.Spec
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec

abbrev CommandSpec : OracleSpec Command
  | .finish _ _ => Bool
  | .serverRaw _ => Bool
  | .beaconRaw _ _ => Bool
  | command => RegistrationNativePlatformPublicAdapterInterface.CommandSpec command
abbrev OrdinarySpec := unifSpec + CommandSpec

inductive Challenge where
  | build (session : Nat) (left right : Slice U8)

abbrev ChallengeSpec : OracleSpec Challenge := fun _ => Option PqxdhServerRegistrationPublication.Response
abbrev Spec := OrdinarySpec + ChallengeSpec

/-- Challenge attempts consume the existing Build coordinate, including public rejection before a source call. -/
def queryClass :Spec.Domain→Fin 14
  | .inl query=>RegistrationNativeInterface.queryClass
      (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query))
  | .inr (.build session _ _)=>RegistrationNativeInterface.queryClass (.inl (.inr (.build session none)))

def Respects {A :Type} (budget :PqxdhDeploymentInterface.Budget) (work :OracleComp Spec A) :Prop :=
  ∀kind,work.IsQueryBoundP (fun query=>queryClass query=kind) (budget.cap kind)

/-- Both alternatives are public and have representable slice lengths. Remaining size checks belong to the actual source Build. -/
def Admissible (left right : Slice U8) : Prop :=
  (TranscriptAuthParts.absSlice left).length =
    (TranscriptAuthParts.absSlice right).length ∧
  (TranscriptAuthParts.absSlice left).length ≠ 0

instance (left right : Slice U8) : Decidable (Admissible left right) :=
  inferInstanceAs (Decidable (_ = _ ∧ _ ≠ 0))

theorem unequal_not_admissible (left right :Slice U8)
    (different :(TranscriptAuthParts.absSlice left).length≠
      (TranscriptAuthParts.absSlice right).length) :¬Admissible left right :=
  fun admitted=>different admitted.1

theorem empty_not_admissible (left right :Slice U8)
    (empty :(TranscriptAuthParts.absSlice left).length=0) :¬Admissible left right :=
  fun admitted=>admitted.2 empty

theorem challenge_class (session :Nat) (left right :Slice U8) :
    queryClass (.inr (.build session left right))=4 :=rfl

/-- The source still returns the complete application result; projection happens only at the network interface. -/
def project : (query : SourceSpec.Domain) → SourceSpec.Range query → OrdinarySpec.Range query
  | .inl _, reply => reply
  | .inr (.finish _ _), reply => reply.isSome
  | .inr (.serverRaw _), reply => PqxdhDeploymentInterface.succeeded reply
  | .inr (.beaconRaw _ _), reply => PqxdhDeploymentInterface.succeeded reply
  | .inr (.create _ _ _), reply => reply
  | .inr (.bundle _), reply => reply
  | .inr (.accept _), reply => reply
  | .inr (.build _ _), reply => reply
  | .inr (.hmac _ _), reply => reply
  | .inr (.hash _), reply => reply
  | .inr (.serverSend _ _), reply => reply
  | .inr (.beaconSend _ _), reply => reply

/-- Ordinary commands are sent to the original source interface with every operand unchanged. -/
def ordinary (query : OrdinarySpec.Domain) : OracleComp LowSpec (OrdinarySpec.Range query) :=
  project query <$> RegistrationNativePlatformPublicAdapterLowSpec.publicQuery query

structure Entry where
  query : Spec.Domain
  reply : Spec.Range query

/-- Public transcripts contain the challenge request with both alternatives and its public reply. -/
def challengeEntry (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response) : Entry :=
  ⟨.inr (.build session left right), reply⟩

/-- Even a modified or replayed Finish addressed to another owner receives the same private-application projection. -/
theorem finish_private (owner : Nat) (raw : Slice U8) (left right : Pqxdh.Bytes) :
    project (.inr (.finish owner raw)) (some left) =
      project (.inr (.finish owner raw)) (some right) := rfl

theorem finish_refused (owner : Nat) (raw : Slice U8) :
    project (.inr (.finish owner raw)) none = false := rfl

/-- The canonical observation remains unchanged and still returns Finish plaintext. -/
theorem canonical_finish (owner :Nat) (raw payload :Pqxdh.Bytes) :
    RegistrationNativeInterface.project .P (.inl (.inr (.finish owner raw))) (some payload)=some payload :=rfl

theorem build_some (session :Nat) (payload :Slice U8) :
    ordinary (.inr (.build session (some payload))) =
      (RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build session (some payload))) : OracleComp LowSpec _) :=
  LawfulFunctor.id_map _

theorem build_none (session : Nat) :
    ordinary (.inr (.build session none)) =
      (RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr (.build session none)) : OracleComp LowSpec _) :=
  LawfulFunctor.id_map _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.unequal_not_admissible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.unequal_not_admissible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.empty_not_admissible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.empty_not_admissible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challenge_class' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challenge_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.finish_private' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.finish_private
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.finish_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.finish_refused
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.canonical_finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.canonical_finish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.build_some' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.build_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.build_none' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface.build_none
