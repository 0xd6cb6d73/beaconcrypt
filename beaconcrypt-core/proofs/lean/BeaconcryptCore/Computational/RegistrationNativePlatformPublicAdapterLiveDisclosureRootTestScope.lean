-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime
/-! The literal original repeated-test controller can reach only experiment coins and a send on that test's own public handle carrying one of its two public alternatives. This is derived through the old shared-bit ledger, native lift and exact public-adapter lowering, including private oversized refusal attempts. No successful ciphertext, SameSession, authentication or one-test premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope
open PqxdhDeploymentInterface (Handle)
variable {Reader Response : Type}

def AllowedNative (handle : Handle) (left right : Pqxdh.Bytes) : RegistrationNativeInterface.Spec.Domain → Prop
  | .inl _ => True
  | .inr (.serverSend key bytes) => handle = .peer key ∧ (bytes = left ∨ bytes = right)
  | .inr (.beaconSend index bytes) => handle = .owner index ∧ (bytes = left ∨ bytes = right)
  | _ => False

def AllowedLegacy (handle : Handle) (left right : Pqxdh.Bytes) : PqxdhDeploymentInterface.Spec.Domain → Prop
  | .inl _ => True
  | .inr (.serverSend key bytes) => handle = .peer key ∧ (bytes = left ∨ bytes = right)
  | .inr (.beaconSend index bytes) => handle = .owner index ∧ (bytes = left ∨ bytes = right)
  | _ => False

def AllowedLow (handle : Handle) (left right : Pqxdh.Bytes) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Prop :=
  AllowedNative handle left right (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)

private theorem map_safe {I X Y : Type} {spec : OracleSpec I} {predicate : I → Prop}
    (work : OracleComp spec X) (project : X → Y) (safe : AllQueriesSatisfy work predicate) :
    AllQueriesSatisfy (project <$> work) predicate := by
  simpa only [allQueriesSatisfy_def, isQueryBound_map_iff] using safe

private theorem transfer {I J X : Type} {spec : OracleSpec I} {target : OracleSpec J}
    (implementation : QueryImpl spec (OracleComp target)) (work : OracleComp spec X)
    {predicate : I → Prop} {result : J → Prop} (safe : AllQueriesSatisfy work predicate)
    (leaves : ∀ query, predicate query → AllQueriesSatisfy (implementation query) result) :
    AllQueriesSatisfy (simulateQ implementation work) result := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (leaves query safe.1) (fun reply => ih reply (safe.2 reply))

private theorem send_safe (handle : Handle) (left right bytes : Pqxdh.Bytes) (chosen : bytes = left ∨ bytes = right) :
    AllQueriesSatisfy (PqxdhDeploymentSecrecy.send handle bytes) (AllowedLegacy handle left right) := by
  cases handle <;>
    simpa only [PqxdhDeploymentSecrecy.send, allQueriesSatisfy_query_iff, AllowedLegacy, true_and] using chosen

/-- The old ledger's full literal test tree has only same-handle alternative sends, for both first and later tests and all rejected branches. -/
theorem legacy (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : Handle) (left right : Pqxdh.Bytes) (before : PqxdhDeploymentSecrecy.Ledger) :
    AllQueriesSatisfy
      ((PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds (.inr (.test handle left right))).run before)
      (AllowedLegacy handle left right) := by
  classical
  simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run]
  split
  · cases selected : before.test with
    | none =>
      dsimp only
      apply allQueriesSatisfy_bind
      · apply map_safe
        exact (allQueriesSatisfy_query_iff _ _).mpr trivial
      · intro bit
        apply allQueriesSatisfy_bind
        · exact send_safe handle left right _ (by cases bit <;> simp)
        · intro reply
          exact allQueriesSatisfy_pure _ _
    | some current =>
      dsimp only
      split
      · apply allQueriesSatisfy_bind
        · exact send_safe handle left right _ (by cases current.bit <;> simp)
        · intro reply
          exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

/-- The ML-aware native ledger preserves the same exact test handles and alternatives through its original embedding and transcript update. -/
theorem native (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : Handle) (left right : Pqxdh.Bytes) (before : RegistrationNativeLedger.State) :
    AllQueriesSatisfy
      ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr (.test handle left right))).run before)
      (AllowedNative handle left right) := by
  rw [RegistrationNativeLedger.query_secrecy]
  apply map_safe
  apply transfer _ _ (legacy crypto codec serverKid bounds handle left right before.ledger)
  intro query safe
  cases query with
  | inl coin => exact (allQueriesSatisfy_query_iff _ _).mpr safe
  | inr command =>
    cases command <;> simp only [AllowedLegacy] at safe
    case serverSend key bytes =>
      simpa only [RegistrationNativeLedger.legacyLift, allQueriesSatisfy_query_iff, AllowedNative] using safe
    case beaconSend index bytes =>
      simpa only [RegistrationNativeLedger.legacyLift, allQueriesSatisfy_query_iff, AllowedNative] using safe

/-- The exact source lowering changes no test handle or byte alternative, including explicit oversized refused attempts. -/
theorem lower (handle : Handle) (left right : Pqxdh.Bytes) (query : RegistrationNativeInterface.Spec.Domain)
    (safe : AllowedNative handle left right query) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query) (AllowedLow handle left right) := by
  cases query with
  | inl coin => exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  | inr command =>
    cases command <;> simp only [AllowedNative] at safe
    case serverSend key bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      · simpa only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
          RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, allQueriesSatisfy_query_iff, AllowedLow,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand, AllowedNative,
          RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes] using safe
      · simpa only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits,
          allQueriesSatisfy_query_iff, AllowedLow, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, AllowedNative] using safe
    case beaconSend index bytes =>
      by_cases fits : bytes.length ≤ Usize.max
      · simpa only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
          RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, allQueriesSatisfy_query_iff, AllowedLow,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand, AllowedNative,
          RegistrationNativePlatformPublicAdapterSendRepresentability.slice_bytes] using safe
      · simpa only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits,
          allQueriesSatisfy_query_iff, AllowedLow, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, AllowedNative] using safe

/-- Every callback reached by the actual current source test program is an experiment coin or its same-public-handle send of one of the two literal public alternatives. -/
theorem source_queries (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (handle : Handle) (left right : Slice U8) (before : RegistrationNativeLedger.State) :
    AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram crypto codec serverKid bounds
        (.test handle left right) before)
      (AllowedLow handle (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)) :=
  transfer _ _ (native crypto codec serverKid bounds handle _ _ before) (lower handle _ _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.legacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.legacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.lower' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.source_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestScope.source_queries
