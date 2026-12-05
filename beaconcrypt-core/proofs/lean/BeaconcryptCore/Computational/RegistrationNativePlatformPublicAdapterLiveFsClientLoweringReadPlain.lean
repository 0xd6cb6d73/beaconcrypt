-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
/-! Every non-KEM template answer is the actual pool-free native getter and emits no service query. The classification is discharged internally by the complete native read bridge. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- A non-KEM request returns the literal masked getter, independently of the refused handle. -/
theorem answer_plain (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (refused : Option Nat) (request : Request)
    (opening : RegistrationNativeKemServerState.State n source) (notKem : ∀ index, request ≠ .beacon index .kem) :
    answer (KemSK := KemSK) created credential refused request opening =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        (RegistrationNativeKemServerState.toNative opening (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK))) := by
  cases request
  all_goals try rfl
  case beacon index field =>
    cases field
    all_goals try rfl
    exact False.elim (notKem index rfl)


/-- Any backend executes a non-KEM answer as the exact native getter with unchanged complete state. -/
theorem plain_answer_source {S : Type}
    (implementation : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
      (n := n) (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (refused : Option Nat) (request : Request)
    (native : RegistrationNativeExperiment.State n KemSK source) (backend : S)
    (notKem : ∀ index, request ≠ .beacon index .kem) :
    (simulateQ implementation (answer created credential refused request (RegistrationNativeKemServerState.project native))).run backend =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request native, backend) := by
  simpa only [answer_plain created credential refused request (RegistrationNativeKemServerState.project native) notKem,
    simulateQ_pure, StateT.run_pure] using
    congrArg (fun reply => (pure (reply, backend) : ProbComp (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × S)))
      (RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_masked created credential request native notKem)

#guard_full_output_values plain_answer_source includes [answer_plain, RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_masked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer_plain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.plain_answer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.plain_answer_source
