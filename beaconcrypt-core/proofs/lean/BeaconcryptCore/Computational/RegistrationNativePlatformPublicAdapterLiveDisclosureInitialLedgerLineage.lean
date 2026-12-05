-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
/-! The complete high initial/private-application/test/fresh/read client carries actual source-root coverage and all directional material positions. Each internal test/fresh callback is an actual supported original source callback in this same maintained Carrier; no whole-run or externally supplied root equation is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep (Invariant)
open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential

private theorem step (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected × High)
    (seed : Shadow) (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support ((sourceStep configuration created credential selected).run before)) :
    Invariant configuration created credential seed result.2.1 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.query
    configuration created credential selected before.1 actual.2 actual.1 seed prior
  simpa only [baseHandler, StateT.run] using called

private theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (result : A × High) (seed : Shadow)
    (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential) work).run before)) :
    Invariant configuration created credential seed result.2.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle (sourceStep configuration created credential)
    (fun current => Invariant configuration created credential seed current.1)
    (fun query current proof actual called => step configuration created credential query current actual seed proof called)
    work before prior result supported

/-- Every complete high query, including all original test/fresh inner callbacks, preserves actual birth coverage and full current source positions. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (seed : Shadow) (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support ((handler configuration created credential serverKid bounds bit selected).run before)) :
    Invariant configuration created credential seed result.2.1 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected =>
        simp only [handler, ordinary, StateT.run, support_map] at supported
        obtain ⟨actual, called, same⟩ := supported
        cases same
        apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.query
          configuration created credential (.inl selected) before.1 actual.2 actual.1 seed prior
        simpa only [baseHandler, StateT.run] using called
      | inr selected => cases selected with
        | build session left right =>
          by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
          · simp only [handler, challenge, StateT.run, ite_eq_left admitted, support_map] at supported
            obtain ⟨actual, called, same⟩ := supported
            cases same
            apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram.query configuration created credential
              (.inl (.inr (.build session (some (if bit then right else left))))) before.1 actual.2 actual.1 seed prior
            simpa only [baseHandler, StateT.run] using called
          · simp only [handler, challenge, StateT.run, ite_eq_right admitted, mem_support_pure_iff] at supported
            cases supported
            exact prior
    | inr selected =>
      simp only [handler, secrecy, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact lower configuration created credential _ before actual seed prior called
  | inr selected =>
    simp only [handler, readOperation, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- The whole adaptive complete high client preserves the root receipts and material positions of its own actual initialized source streams. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High) (seed : Shadow)
    (prior : Invariant configuration created credential seed before.1)
    (supported : result ∈ support ((simulateQ (handler configuration created credential serverKid bounds bit) work).run before)) :
    Invariant configuration created credential seed result.2.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle (handler configuration created credential serverKid bounds bit)
    (fun current => Invariant configuration created credential seed current.1)
    (fun selected current proof actual called => query configuration created credential serverKid bounds bit selected current actual seed proof called)
    work before prior result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerLineage.program
