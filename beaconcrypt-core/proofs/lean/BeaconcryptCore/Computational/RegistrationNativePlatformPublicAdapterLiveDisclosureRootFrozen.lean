-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighAssociation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen
/-! An admitted initial challenge freezes the actual source Base while retaining every frozen authentication entry's original private root occurrence in the continuing current collector. Consuming the selected token does not erase its dependency receipt. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen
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


variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "OldBase" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (scan empty)

def Snapshot (current : High) : Prop :=
  ∀ frozen : OldBase, current.2.2 = some frozen →
    ∀ handle authentication, (scan frozen.2 empty).tokens handle = some authentication →
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) current.1.2.2 handle authentication

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem move (before after : High) (same : after.2.2 = before.2.2)
    (ordered : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.Prefix before.1.2.2 after.1.2.2)
    (prior : Snapshot configuration created credential before) : Snapshot configuration created credential after := by
  intro frozen stored handle authentication recorded
  obtain ⟨accepted, birth, receipt, present, registrationEq, ordinal, command, frontier⟩ :=
    prior frozen (same.symm.trans stored) handle authentication recorded
  exact ⟨accepted, birth, receipt,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained ordered receipt.root present,
    registrationEq, ordinal, command, frontier⟩

private theorem step (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected × High)
    (prior : Snapshot configuration created credential before)
    (supported : result ∈ support ((sourceStep configuration created credential correct selected).run before)) :
    Snapshot configuration created credential result.2 := by
  simp only [sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  apply move configuration created credential before (actual.2, before.2.1, before.2.2) rfl _ prior
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix
    configuration created credential correct selected before.1 actual.2 actual.1 called

private theorem lower (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : High) (result : A × High) (prior : Snapshot configuration created credential before)
    (supported : result ∈ support ((simulateQ (sourceStep configuration created credential correct) work).run before)) :
    Snapshot configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle (sourceStep configuration created credential correct)
    (Snapshot configuration created credential)
    (fun query current proof actual called => step configuration created credential correct query current actual proof called)
    work before prior result supported

/-- The first admitted initial challenge links its literal frozen source tokens to their original actual root occurrences, and every subsequent high operation retains those receipts. -/
theorem query_snapshot (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (current : RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Associated configuration created credential before.1)
    (prior : Snapshot configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Snapshot configuration created credential result.2 := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected =>
        simp only [handler, ordinary, StateT.run, support_map] at supported
        obtain ⟨actual, called, same⟩ := supported
        cases same
        apply move configuration created credential before (actual.2, before.2.1, before.2.2) rfl _ prior
        exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix
          configuration created credential correct (.inl selected) before.1 actual.2 actual.1 called
      | inr selected => cases selected with
        | build session left right =>
          by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
          · simp only [handler, challenge, StateT.run, ite_eq_left admitted, support_map] at supported
            obtain ⟨actual, called, same⟩ := supported
            cases same
            let saved : High := (before.1, before.2.1, some before.1.1)
            have held : Snapshot configuration created credential saved := by
              intro frozen stored handle authentication recorded
              have equal : before.1.1 = frozen := Option.some.inj stored
              subst frozen
              exact current handle authentication recorded
            apply move configuration created credential saved (actual.2, before.2.1, some before.1.1) rfl _ held
            exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix
              configuration created credential correct
                (.inl (.inr (.build session (some (if bit then right else left))))) before.1 actual.2 actual.1 called
          · simp only [handler, challenge, StateT.run, ite_eq_right admitted, mem_support_pure_iff] at supported
            cases supported
            exact prior
    | inr selected =>
      simp only [handler, secrecy, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact lower configuration created credential correct _ before actual prior called
  | inr request =>
    simp only [handler, readOperation, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen.query_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen.query_snapshot
