-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend
/-! The unchanged public admission rule privately brackets its actual native Build through the original parser/ledger and current frontend. The returned slot option is obtained from a real masked backend reply during that bracket. Erasing tracking recovers the entire original native/typed/frontend continuation, including private application results. The complete source/crypto comparison remains a separate subsequent theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
variable {n : Nat} {S T KemSK A ι : Type} {base : OracleSpec.{0, 0} ι}
abbrev FrontendSpec (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK

noncomputable def compile
    (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (FrontendSpec n KemSK))))
    (close : QueryImpl (FrontendSpec n KemSK) (StateT T (OracleComp base)))
    (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : S) (closeBefore : T) (tracker : Tracker n := {}) :
    OracleComp base ((((A × RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor) × RegistrationNativeLedger.State) × S) × (T × Tracker n)) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler close)
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) frontBefore)).run (closeBefore, tracker)

private theorem untracked_compose
    (close : QueryImpl (FrontendSpec n KemSK) (StateT T (OracleComp base))) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked close =
      close ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget := by
  funext query
  cases query with
  | inl query => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget, simulateQ_spec_query]
  | inr active => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget, simulateQ_pure]

/-- The actual initial challenge's source program is unchanged by private admitted-callback tracking, for every adaptive continuation and every native outcome. -/
theorem source
    (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (FrontendSpec n KemSK))))
    (close : QueryImpl (FrontendSpec n KemSK) (StateT T (OracleComp base)))
    (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : S) (closeBefore : T) (tracker : Tracker n) :
    Prod.map id Prod.fst <$> compile front close crypto wire serverKeyId bounds bit work monitor frontBefore closeBefore tracker =
      (simulateQ close
        ((simulateQ front (RegistrationNativeFullCompiler.compile crypto wire serverKeyId bounds .P
          (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run frontBefore)).run closeBefore := by
  rw [compile, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases,
    untracked_compose, QueryImpl.simulateQ_compose,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.initial_source]

/-- Once an actual challenged hidden slot was recorded, every later callback and failure retains it. -/
theorem selected_retains
    (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S (OracleComp (FrontendSpec n KemSK))))
    (close : QueryImpl (FrontendSpec n KemSK) (StateT T (OracleComp base)))
    (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : S) (closeBefore : T) (tracker : Tracker n) (slot : PqxdhRecordLiftInterface.Slot n)
    (retained : tracker.selected = some slot)
    (result : (((A × RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor) × RegistrationNativeLedger.State) × S) × (T × Tracker n))
    (supported : result ∈ support (compile front close crypto wire serverKeyId bounds bit work monitor frontBefore closeBefore tracker)) :
    result.2.2.selected = some slot :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_retains close _ (closeBefore, tracker) slot retained result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.selected_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.selected_retains
