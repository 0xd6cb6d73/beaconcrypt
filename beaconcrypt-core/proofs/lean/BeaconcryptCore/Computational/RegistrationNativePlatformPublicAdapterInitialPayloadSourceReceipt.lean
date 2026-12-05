-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields
/-! The frozen pre-Build source receipt carries its actual maintained native carrier internally. Adaptive clients cannot supply a source/native equality premise. Successful-session indices and raw acceptance ordinals remain distinct. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec Spec Admissible project)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private dispatch record recordOrdinary)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (Base State sourceObjects handler ordinary challenge)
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


def Frozen (before :State (n:=n) configuration created credential) :Prop :=
  match before.2.1.selected with
  | none=>before.2.2=none
  | some receipt=>∃snapshot,before.2.2=some snapshot ∧receipt.before=sourceObjects configuration created credential snapshot

/-- Ordinary source commands preserve the same frozen challenge/native carrier pair. -/
theorem ordinary_frozen (query :OrdinarySpec.Domain) (before :State (n:=n) configuration created credential)
    (safe :Frozen configuration created credential before)
    (result :OrdinarySpec.Range query×State (n:=n) configuration created credential)
    (supported :result∈support ((ordinary configuration created credential query).run before)) :
    Frozen configuration created credential result.2 :=by
  simp only [ordinary,StateT.run,support_map,Set.mem_image] at supported
  obtain ⟨sourceResult,_,rfl⟩:=supported
  exact safe

/-- Challenge dispatch stores the actual earlier carrier before any payload-dependent work. Rejection preserves a prior snapshot. -/
theorem challenge_frozen (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :State (n:=n) configuration created credential) (safe :Frozen configuration created credential before)
    (result :Option PqxdhServerRegistrationPublication.Response×State (n:=n) configuration created credential)
    (supported :result∈support ((challenge configuration created credential bit session left right).run before)) :
    Frozen configuration created credential result.2 :=by
  unfold challenge at supported
  dsimp only [StateT.run] at supported
  split at supported
  · simp only [support_map,Set.mem_image] at supported
    obtain ⟨sourceResult,_,rfl⟩:=supported
    exact ⟨before.1,rfl,rfl⟩
  · simp only [support_pure,Set.mem_singleton_iff] at supported
    cases supported
    exact safe

/-- Every adaptive step derives the same-run snapshot invariant internally. -/
theorem query_frozen (bit :Bool) (query :Spec.Domain) (before :State (n:=n) configuration created credential)
    (safe :Frozen configuration created credential before) (result :Spec.Range query×State (n:=n) configuration created credential)
    (supported :result∈support ((handler configuration created credential bit query).run before)) :
    Frozen configuration created credential result.2 :=by
  cases query with
  | inl query=>exact ordinary_frozen configuration created credential query before safe result supported
  | inr query=>cases query with
    | build session left right=>exact challenge_frozen configuration created credential bit session left right before safe result supported

/-- Full adaptive source execution retains the original frozen carrier after arbitrary subsequent commands. -/
theorem program_frozen (bit :Bool) (work :OracleComp Spec A)
    (before :State (n:=n) configuration created credential) (safe :Frozen configuration created credential before)
    (result :A×State (n:=n) configuration created credential)
    (supported :result∈support ((simulateQ (handler configuration created credential bit) work).run before)) :
    Frozen configuration created credential result.2 :=by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer=>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at supported
    cases supported
    exact safe
  | query_bind query next ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at supported
    obtain ⟨current,called,continued⟩:=supported
    exact ih current.1 current.2 (query_frozen configuration created credential bit query before safe current called) continued

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The frozen token is exactly the successful-session slot of the internally retained pre-Build native carrier. -/
theorem receipt_token (before :State (n:=n) configuration created credential)
    (safe :Frozen configuration created credential before)
    (receipt :RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected :before.2.1.selected=some receipt) :
    ∃snapshot,before.2.2=some snapshot ∧
      (receipt.before.tokens receipt.session).map (fun token=>token.registration)=
        (snapshot.1.1.1.server.sessions[receipt.session]?).join :=by
  rw [Frozen,selected] at safe
  obtain ⟨snapshot,kept,actual⟩:=safe
  refine ⟨snapshot,kept,?_⟩
  rw [actual]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_registration
    configuration.view configuration.views setup.joint created credential snapshot.1.1 snapshot.2.base receipt.session

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The canonical empty challenge annotation supplies the snapshot invariant without a caller premise. -/
theorem initial_frozen (before :Base (n:=n) configuration created credential) :
    Frozen configuration created credential (before,{},none):=rfl

/-- Starting at the actual empty challenge annotation, every supported adaptive result internally identifies its selected source token with the frozen successful-session slot. -/
theorem initialized_receipt (bit :Bool) (work :OracleComp Spec A)
    (before :Base (n:=n) configuration created credential)
    (result :A×State (n:=n) configuration created credential)
    (supported :result∈support ((simulateQ (handler configuration created credential bit) work).run (before,{},none)))
    (receipt :RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected :result.2.2.1.selected=some receipt) :
    ∃snapshot,result.2.2.2=some snapshot ∧
      (receipt.before.tokens receipt.session).map (fun token=>token.registration)=
        (snapshot.1.1.1.server.sessions[receipt.session]?).join:=
  receipt_token configuration created credential result.2
    (program_frozen configuration created credential bit work (before,{},none)
      (initial_frozen configuration created credential before) result supported) receipt selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.ordinary_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.ordinary_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.challenge_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.challenge_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.query_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.query_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.program_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.program_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.receipt_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.receipt_token

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.initial_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.initial_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.initialized_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceReceipt.initialized_receipt
