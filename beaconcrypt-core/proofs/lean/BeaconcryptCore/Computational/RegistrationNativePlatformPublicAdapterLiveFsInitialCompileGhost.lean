-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileEventView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad
/-! The initial ghost executes every actual source read and only records a sticky private stop flag. The censored source handler has exactly the same masked behavior before the first flagged disclosure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential

local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "State" => Knowledge × Bool
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)


local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Receipts" => List (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.Receipt source KemSK)

local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation

/-- The original production source handler, with all operands and actual disclosure replies unchanged. -/
noncomputable def originalHandler (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl Combined (StateT Knowledge ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
    configuration created credential correct serverKid bounds bit)
    (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production (source := source) (KemSK := KemSK) query)

/-- Original source disclosures are retained in full; the ghost only records whether the concrete stop policy fired. -/
noncomputable def ghostHandler (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl Combined (StateT State ProbComp) := fun query before => match query with
  | .inl query => sourceHandler configuration created credential correct policy serverKid bounds bit (.inl query) before
  | .inr request => pure (readReply configuration created credential request before.1,
      readAfter configuration created credential request (readReply configuration created credential request before.1) before.1
        (before.1.2 ++ [⟨before.1.1.1.2.2.position, before.1.1.1.2.2.position,
          ⟨.inr request, readReply configuration created credential request before.1⟩⟩]),
      before.2 || policy before.1.1.2.1.initial.transcript
        (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1.1) request)

/-- Erasing only the ghost flag retains the exact original production callback. -/
theorem ghost_query_erase (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : State) :
    Prod.map id Prod.fst <$> (ghostHandler configuration created credential correct policy serverKid bounds bit query).run before =
      (originalHandler configuration created credential correct serverKid bounds bit query).run before.1 := by
  cases query with
  | inl query =>
    simp only [ghostHandler, sourceHandler, originalHandler, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.eta, id_map']
  | inr request =>
    simp only [ghostHandler, StateT.run, map_pure, Prod.map_def, id_eq]
    have source := congrArg (Functor.map (Prod.map id Prod.fst))
      (source_read_run configuration created credential correct (fun _ _ _ => false) serverKid bounds bit request before.1 false)
    simp only [sourceHandler, StateT.run, Bool.false_eq_true, ite_false, map_pure, Functor.map_map,
      Prod.map_def, id_eq, Prod.eta, id_map'] at source
    exact source.symm

/-- The ghost flag erases from every original adaptive initial/read execution without changing any source state or reply. -/
theorem ghost_program_erase {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) :
    Prod.map id Prod.fst <$> (simulateQ (ghostHandler configuration created credential correct policy serverKid bounds bit) work).run before =
      (simulateQ (originalHandler configuration created credential correct serverKid bounds bit) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (ghost_query_erase configuration created credential correct policy serverKid bounds bit) work before

/-- Before the first stop, the original-read ghost and censored source have exactly the same masked query distribution. -/
theorem ghost_agreement (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Agreement
      (ghostHandler configuration created credential correct policy serverKid bounds bit)
      (sourceHandler configuration created credential correct policy serverKid bounds bit) := by
  intro query before down
  cases query with
  | inl query => intro event; rfl
  | inr request =>
    rw [source_read_run]
    simp only [ghostHandler, StateT.run]
    cases stopped : policy before.1.1.2.1.initial.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1.1) request
    all_goals simp only [down, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, map_pure,
      RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask]
    all_goals intro event; rfl

/-- The original-read ghost preserves its raised stop flag through every later callback. -/
theorem ghost_absorbing (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Absorbing
      (ghostHandler configuration created credential correct policy serverKid bounds bit) := by
  intro query before up result supported
  cases query with
  | inl query =>
    simp only [ghostHandler, sourceHandler, StateT.run, support_map] at supported
    obtain ⟨actual, _, rfl⟩ := supported
    exact up
  | inr request =>
    simp only [ghostHandler, StateT.run, mem_support_pure_iff] at supported
    cases supported
    simp only [up, Bool.true_or]

/-- The censored initial source preserves its raised stop flag through every later callback. -/
theorem source_absorbing (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Absorbing
      (sourceHandler configuration created credential correct policy serverKid bounds bit) := by
  intro query before up result supported
  cases query with
  | inl query =>
    simp only [sourceHandler, StateT.run, support_map] at supported
    obtain ⟨actual, _, rfl⟩ := supported
    exact up
  | inr request =>
    rw [source_read_run] at supported
    split at supported
    all_goals simp only [mem_support_pure_iff] at supported
    all_goals cases supported
    · rfl
    · exact up

/-- The original-read ghost and censored initial source agree on every final unflagged event of the full adaptive program. -/
theorem stopped_good {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : State) (event : Value × State → Prop) :
    Pr{let result ← (simulateQ (ghostHandler configuration created credential correct policy serverKid bounds bit) work).run before}[event result ∧ ¬result.2.2 = true] =
    Pr{let result ← (simulateQ (sourceHandler configuration created credential correct policy serverKid bounds bit) work).run before}[event result ∧ ¬result.2.2 = true] :=
  RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_good _ _
    (ghost_agreement configuration created credential correct policy serverKid bounds bit)
    (ghost_absorbing configuration created credential correct policy serverKid bounds bit)
    (source_absorbing configuration created credential correct policy serverKid bounds bit) work before event

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.originalHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.originalHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghostHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghostHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_absorbing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.source_absorbing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopped_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopped_good
