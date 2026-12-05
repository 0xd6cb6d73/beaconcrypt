-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution
import BeaconcryptCore.Computational.PqxdhDeploymentTranscript
/-! Initial-payload eligibility is fixed on the actual pre-Build token and public creation/bundle/accept receipts. Its recipient relation is exactly the existing broad acceptedKeys/Publishes designation relation, allowing changed valid packets. This defines the requested event; source origin-loss and cryptographic transport remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Entry)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Target Dispatch Private dispatch)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :BeaconcryptCore.Refinement.AdapterInitEdPrimitive.Operations]
variable {R A :Type}

/-- Only original creation, bundle and acceptance entries enter public recipient designation. Every failed attempt in those classes is retained. -/
def designationEntry :Entry→Option PqxdhDeploymentInterface.Entry
  | ⟨.inl (.inr (.create edPin _ keyId)),reply⟩=>some ⟨.inl (.inr (.create (TranscriptAuthParts.absSlice edPin) keyId)),reply⟩
  | ⟨.inl (.inr (.bundle owner)),reply⟩=>some ⟨.inl (.inr (.bundle owner)),reply⟩
  | ⟨.inl (.inr (.accept raw)),reply⟩=>some ⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice raw))),reply⟩
  | _=>none

def designationPrefix (entries :List Entry) :List PqxdhDeploymentInterface.Entry :=entries.filterMap designationEntry

/-- The actual successful session must still own its token at dispatch. Honest recipient matching uses the existing broad verified identity/PQ publication relation, with an actual prior created-owner index. -/
def J {Reader Response :Type} (crypto :Pqxdh.Crypto) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    (target :Target R) :Prop :=
  ∃ token accepted keys owner,
    target.before.tokens target.session=some token ∧
    (PqxdhDeploymentTranscript.acceptOf (designationPrefix target.publicBefore) target.session).bind
      (PqxdhDeploymentTranscript.candidateOf codec)=some accepted ∧
    PqxdhDeploymentTranscript.acceptedKeys crypto accepted=some keys ∧
    owner<(PqxdhDeploymentTranscript.summarize (designationPrefix target.publicBefore)).owners.length ∧
    PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.publicBefore) accepted keys.2.pqKey owner

/-- The event reads only presence of the source token and the frozen public designation prefix, not token/root/key bytes. -/
structure PublicTarget where
  session :Nat
  tokenPresent :Bool
  before :List Entry

def publicTarget (target :Target R) :PublicTarget :=
  ⟨target.session,(target.before.tokens target.session).isSome,target.publicBefore⟩

def PublicJ {Reader Response :Type} (crypto :Pqxdh.Crypto) (codec :PqxdhServerAuthExperiment.Codec Reader Response)
    (target :PublicTarget) :Prop :=
  target.tokenPresent=true ∧∃ accepted keys owner,
    (PqxdhDeploymentTranscript.acceptOf (designationPrefix target.before) target.session).bind
      (PqxdhDeploymentTranscript.candidateOf codec)=some accepted ∧
    PqxdhDeploymentTranscript.acceptedKeys crypto accepted=some keys ∧
    owner<(PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ∧
    PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.before) accepted keys.2.pqKey owner

/-- Replacing secret token contents cannot affect the challenge event; only the actual source presence bit and public receipts remain. -/
theorem J_public {Reader Response :Type} (crypto :Pqxdh.Crypto)
    (codec :PqxdhServerAuthExperiment.Codec Reader Response) (target :Target R) :
    J crypto codec target↔PublicJ crypto codec (publicTarget target) :=by
  constructor
  · rintro ⟨token,accepted,keys,owner,present,receipt,verified,created,published⟩
    exact ⟨by simp only [publicTarget,present,Option.isSome_some],accepted,keys,owner,receipt,verified,created,published⟩
  · rintro ⟨present,accepted,keys,owner,receipt,verified,created,published⟩
    obtain ⟨token,stored⟩:=Option.isSome_iff_exists.mp present
    exact ⟨token,accepted,keys,owner,stored,receipt,verified,created,published⟩

open Classical in
noncomputable def eligible {Reader Response :Type} (crypto :Pqxdh.Crypto)
    (codec :PqxdhServerAuthExperiment.Codec Reader Response) (trace :Private R) :Bool :=
  trace.selected.any fun receipt=>decide (J crypto codec receipt.target)

/-- Terminal source failure and divergence use a fixed public default guess, retaining the eligibility receipt. -/
def finalGuess (guess :A→Bool) :RustM (A×RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)→Bool
  | .ok (answer,_)=>guess answer
  | .fail _ | .div=>false

def correct (guess :A→Bool) (bit :Bool)
    (outcome :RustM (A×RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) :Bool :=
  decide (finalGuess guess outcome=bit)

noncomputable def eligibleCorrect {Reader Response :Type} (crypto :Pqxdh.Crypto)
    (codec :PqxdhServerAuthExperiment.Codec Reader Response) (guess :A→Bool) (bit :Bool)
    (trace :Private R) (outcome :RustM (A×RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) :Bool :=
  eligible crypto codec trace &&correct guess bit outcome

/-- No published response, successful Finish or later source outcome participates in this pre-execution event. -/
theorem dispatch_J {Reader Response :Type} (crypto :Pqxdh.Crypto)
    (codec :PqxdhServerAuthExperiment.Codec Reader Response) (session :Nat) (left right :Slice U8)
    (first second :Bool) (before :RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) (trace :Private R) :
    eligible crypto codec (dispatch session left right first before trace)=
      eligible crypto codec (dispatch session left right second before trace) :=rfl

/-- Missing or consumed actual tokens cannot qualify, even if public packet fields match an honest publication. -/
theorem no_token {Reader Response :Type} (crypto :Pqxdh.Crypto)
    (codec :PqxdhServerAuthExperiment.Codec Reader Response) (target :Target R)
    (missing :target.before.tokens target.session=none) :¬J crypto codec target :=by
  rintro ⟨token,_,_,_,present,_⟩
  rw [missing] at present
  cases present

/-- The protected event requires the existing broad published identity/PQ relation; exact original packet bytes and Beacon ML enrollment are absent. -/
theorem honest_publication {Reader Response :Type} (crypto :Pqxdh.Crypto)
    (codec :PqxdhServerAuthExperiment.Codec Reader Response) (target :Target R) (admitted :J crypto codec target) :
    ∃ accepted keys owner,
      PqxdhDeploymentTranscript.acceptedKeys crypto accepted=some keys ∧
      owner<(PqxdhDeploymentTranscript.summarize (designationPrefix target.publicBefore)).owners.length ∧
      PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.publicBefore) accepted keys.2.pqKey owner :=by
  obtain ⟨_,accepted,keys,owner,_,_,verified,created,published⟩:=admitted
  exact ⟨accepted,keys,owner,verified,created,published⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.dispatch_J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.dispatch_J

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.no_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.no_token

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.honest_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.honest_publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public
