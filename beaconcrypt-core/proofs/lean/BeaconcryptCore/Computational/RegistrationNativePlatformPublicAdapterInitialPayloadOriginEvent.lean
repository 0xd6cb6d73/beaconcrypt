-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEligibility
import BeaconcryptCore.Computational.RegistrationNativePrekeyEvents
/-! Prekey pinning is a public event on the original frozen pre-Build designation prefix. Broad initial eligibility is unchanged. Its exceptional branch retains the original valid identity/PQ publication relation and an unequal accepted/published prekey, independent of Build, signing, writing, installation or Finish outcomes. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ designationPrefix)
variable {Reader Response : Type}

/-- Every original honest-publication witness retains its literal public prekey equality on the good branch. -/
def Pinned (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget) : Prop :=
  ∀ accepted keys owner,
    (PqxdhDeploymentTranscript.acceptOf (designationPrefix target.before) target.session).bind
      (PqxdhDeploymentTranscript.candidateOf codec) = some accepted →
    PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys →
    owner < (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length →
    PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.before) accepted keys.2.pqKey owner →
    RegistrationNativePrekeyEvents.acceptedAt crypto codec (designationPrefix target.before) target.session =
      RegistrationNativePrekeyEvents.publishedAt codec (designationPrefix target.before) owner

/-- The exceptional original source event names the same available token and honest public recipient relation as broad eligibility. -/
def Changed (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget) : Prop :=
  target.tokenPresent = true ∧ ∃ accepted keys owner,
    (PqxdhDeploymentTranscript.acceptOf (designationPrefix target.before) target.session).bind
      (PqxdhDeploymentTranscript.candidateOf codec) = some accepted ∧
    PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys ∧
    owner < (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ∧
    PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.before) accepted keys.2.pqKey owner ∧
    RegistrationNativePrekeyEvents.acceptedAt crypto codec (designationPrefix target.before) target.session ≠
      RegistrationNativePrekeyEvents.publishedAt codec (designationPrefix target.before) owner

/-- Splitting the original broad event never requires successful payload-dependent source work. -/
theorem split (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget)
    (eligible : PublicJ crypto codec target) : Pinned crypto codec target ∨ Changed crypto codec target := by
  classical
  by_cases pinned : Pinned crypto codec target
  · exact Or.inl pinned
  · right
    unfold Pinned at pinned
    push Not at pinned
    exact ⟨eligible.1, pinned⟩

/-- Every changed-prekey exception retains the same original broad eligibility. -/
theorem broad (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (target : PublicTarget)
    (changed : Changed crypto codec target) : PublicJ crypto codec target := by
  obtain ⟨present, accepted, keys, owner, receipted, verified, created, published, _different⟩ := changed
  exact ⟨present, accepted, keys, owner, receipted, verified, created, published⟩

open Classical in
noncomputable def event (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (target : Option PublicTarget) : Bool := target.any fun actual => decide (Changed crypto codec actual)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.split
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.broad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.broad
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent
