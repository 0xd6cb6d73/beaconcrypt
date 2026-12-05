-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighPreservation
/-! The complete actual ordinary/challenge/test/fresh/read execution retains a the actual generated-row ownership and scalar/prekey coherence relation for its current native state and the exact frozen pre-Build state. Source invariants are maintained through all actual callbacks rather than supplied as final execution assumptions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh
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
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


open RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential


def BaseInvariant (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Base (n := n) configuration created credential) : Prop :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot.Invariant configuration created credential before

def Saved (before : High) : Prop :=
  ∀ frozen, before.2.2 = some frozen → RegistrationNativePlatformOwnerInvariants.Holds setup frozen.1.1.1.1

def Invariant (before : High) : Prop :=
  BaseInvariant configuration created credential before.1 ∧ Saved configuration created credential before

/-- Every actual full high query preserves its current generated-row ownership and scalar/prekey coherence through every original lower callback. -/
theorem query_current (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (prior : BaseInvariant configuration created credential before.1)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    BaseInvariant configuration created credential result.2.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighPreservation.query configuration created credential
    correct (BaseInvariant configuration created credential)
    (fun query initial final reply maintained called =>
      RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot.query configuration created credential correct
        query initial final reply maintained called)
    serverKid bounds bit selected before result prior supported

/-- The first admitted actual challenge freezes that original owner relation before Build; every later operation retains it. -/
theorem query_saved (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (current : BaseInvariant configuration created credential before.1)
    (prior : Saved configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Saved configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected =>
        simp only [handler, ordinary, StateT.run, support_map] at supported
        obtain ⟨actual, _called, same⟩ := supported
        cases same
        exact prior
      | inr selected => cases selected with
        | build session left right =>
          by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
          · simp only [handler, challenge, StateT.run, ite_eq_left admitted, support_map] at supported
            obtain ⟨actual, _called, same⟩ := supported
            cases same
            intro frozen stored
            cases stored
            exact current
          · simp only [handler, challenge, StateT.run, ite_eq_right admitted, mem_support_pure_iff] at supported
            cases supported
            exact prior
    | inr selected =>
      simp only [handler, secrecy, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      apply PqxdhRecordLiftFlat.support_keep_oracle (sourceStep configuration created credential correct)
        (Saved configuration created credential) _ _ before prior actual called
      intro query first held next reached
      simp only [sourceStep, StateT.run, support_map] at reached
      obtain ⟨actual, _called, same⟩ := reached
      cases same
      exact held
  | inr request =>
    simp only [handler, readOperation, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Every complete actual high query retains both the current owner coherence and the exact frozen path. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 :=
  ⟨query_current configuration created credential correct serverKid bounds bit selected before result prior.1 supported,
    query_saved configuration created credential correct serverKid bounds bit selected before result prior.1 prior.2 supported⟩

/-- Arbitrary complete adaptive disclosure clients retain both actual current and frozen generated-row ownership and scalar/prekey coherences. -/
theorem program (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current held next called => query configuration created credential correct serverKid bounds bit selected current next held called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The named initial high extension starts with no saved challenge state and the exact original owner coherence. -/
theorem start (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Base (n := n) configuration created credential)
    (valid : BaseInvariant configuration created credential before) :
    Invariant configuration created credential (before, {}, none) :=
  ⟨valid, fun _ stored => by cases stored⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A stored initial challenge snapshot yields its own original generated-row ownership and scalar/prekey coherence independently of later token consumption or failure. -/
theorem saved (current : High) (maintained : Invariant configuration created credential current)
    (frozen : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential)
    (stored : current.2.2 = some frozen) :
    RegistrationNativePlatformOwnerInvariants.Holds setup frozen.1.1.1.1 :=
  maintained.2 frozen stored

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.query_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.query_current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.query_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.query_saved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersHigh.saved
