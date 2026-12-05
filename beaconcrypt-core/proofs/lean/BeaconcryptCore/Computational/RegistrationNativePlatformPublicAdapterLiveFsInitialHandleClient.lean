-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClientCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! The canonical no-bit initial client runs the original public adversary from its actual constructor Ready and cold Word state. The stacked opacity interface retains the original five local Word-class obligations, and literal lowering preserves the complete outer and inner states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (CellSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- The original empty source client projects to the exact no-bit initial state. -/
theorem initial_state_source : projI (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial (n := n) (source := source) (KemSK := KemSK)) =
    (initialClientGI : StateGI RatchetChain source KemSK) := rfl

/-- Whole-program literal lowering retains the same reply and every reached outer and inner state. -/
theorem initial_literal_stack (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit : Bool) {Inner Value : Type}
    (inner : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
      (n := n) (source := source) (KemSK := KemSK)) (StateT Inner ProbComp))
    (program : OracleComp Combined Value) (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) (privateState : Inner) :
    Prod.map id (Prod.map projI id) <$> (simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy created credential target) (some target.2.val) bit) inner)
      program).run (before, privateState) =
      (simulateQ (stack (initialG lastFixed (some target.2.val) bit)
        (fun query => simulateQ inner (lower created credential
          (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target) query)))
        program).run (projI before, privateState) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_lower _ _ (lower created credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)) projI
    (fun query before => initial_source created credential target bit query before) inner program before privateState

section Layer
variable {P E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

/-- The initial bookkeeping layer reuses the actual Word handler and its original five local class contracts. -/
noncomputable def initialClientLayer (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (roots : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws cfg rootIndex target .roots)
    (birth : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws cfg rootIndex target .birth)
    (ordinary : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws cfg rootIndex target .ordinary)
    (reads : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws cfg rootIndex target .reads)
    (frames : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws cfg rootIndex target .frames) (bit : Bool) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.stacked (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cells cfg) (initialG lastFixed (some target.2.val) bit)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordB cfg rootIndex target) (initialG last (some target.2.val) bit) (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target)
    (fun world => tau (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.interp cfg world)) (fun world => projCI (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.interp cfg world))
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projW cfg.setup.source) (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.InvW cfg.setup.hmac)
    (fun world query before => initial_natural (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.interp cfg world) (some target.2.val) bit query before)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.presH cfg rootIndex target roots birth ordinary reads frames)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.presB cfg rootIndex target roots birth ordinary reads frames)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.word_lift cfg rootIndex target roots birth ordinary reads frames)

end Layer

section Client
variable {P E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [AdapterServerConstructorPrimitive.Standard]

/-- The actual initialized public adversary runs on canonical initialG and the same concrete cold Word state. -/
noncomputable def initialClient (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit : Bool) (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value) :
    OracleComp CellSpec (Value × (StateGI Handle source KemSK × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) :=
  (simulateQ (stack (initialG last (some target.2.val) bit)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target))
    (adversary ready.initial.public)).run
      (initialClientGI, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold (RegistrationNativeKemServerState.project ready.initial.state, previous))

end Client

#guard_full_output_values initial_literal_stack includes [initial_source]
#guard_full_output_values initialClientLayer includes [initial_natural, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.word_lift]
#guard_full_output_values initialClient includes [initialG, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_state_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_state_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_literal_stack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_literal_stack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClientLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClientLayer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initialClient
