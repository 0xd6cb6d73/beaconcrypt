-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative
/-! Actual terminal owner advancement and known-kernel installation have deterministic source interpretations. The private Stage observation therefore has no residual source sampling after a completed body, including refused installation and abort branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
variable {n : Nat} {A B : Type}

def Deterministic (work : ProbComp A) : Prop := ∃ value, work = pure value

private theorem mapped (observe : A → B) (work : ProbComp A) (quiet : Deterministic work) :
    Deterministic (observe <$> work) := by
  obtain ⟨value, same⟩ := quiet
  exact ⟨observe value, by rw [same, map_pure]⟩

private theorem sequenced (work : ProbComp A) (next : A → ProbComp B) (quiet : Deterministic work)
    (later : ∀ value, Deterministic (next value)) : Deterministic (work >>= next) := by
  obtain ⟨value, same⟩ := quiet
  rw [same, pure_bind]
  exact later value

/-- Actual owner advancement is deterministic on missing, established, legal and refused inactive phases. -/
theorem advance (owner : Nat) (phase : PqxdhRecordLiftInterface.InactivePhase) (before : PqxdhRecordLiftWorld.State n) :
    Deterministic ((PqxdhRecordLiftWorld.effects (.inr (.advanceOwner owner phase))).run before) := by
  simp only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, StateT.run,
    PqxdhRecordLiftWorld.chargeEffect]
  cases found : before.owners[owner]? with
  | none => exact ⟨_, rfl⟩
  | some current =>
    cases current with
    | established shell kernel => exact ⟨_, rfl⟩
    | inactive previous =>
      dsimp only
      split_ifs <;> exact ⟨_, rfl⟩

/-- The actual known-kernel Beacon installation samples no seed on either its admitted or refused branch. -/
theorem known (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ratchet.concrete.ConcreteRatchetKernel) (before : PqxdhRecordLiftWorld.State n) :
    Deterministic ((PqxdhRecordLiftWorld.effects (.inr (.installBeacon owner shell (.known kernel)))).run before) := by
  simp only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
    PqxdhRecordLiftWorld.installBeacon, StateT.run]
  split_ifs
  · simp only [PqxdhRecordLiftWorld.resolve]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential


local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Collected" => RootState × Trace


noncomputable def world (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    OracleComp RootSpec ((PqxdhRecordLiftInterface.EnvEffects n).Range query) :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemBeaconCompiler.trusted (.inl query)))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual terminal administrative World leaves retain deterministic interpretation through the literal root-aware service and collector. -/
theorem world_leaf (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : Collected)
    (quiet : Deterministic ((PqxdhRecordLiftWorld.effects query).run before.1.1.1.1.server.world.world.1)) :
    Deterministic ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (world (n := n) (source := source) (E := E) (KemSK := KemSK) query)).run before) := by
  simp only [world, RegistrationNativeKemBeaconCompiler.trusted, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, Functor.map_map]
  exact mapped _ _ quiet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
variable {n : Nat} {KemSK Auxiliary A : Type} {source : RegistrationNativeMldsa.Source}

inductive Administrative : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain → Prop where
  | advance (owner : Nat) (phase : PqxdhRecordLiftInterface.InactivePhase) :
      Administrative (.inl (.inr (.advanceOwner owner phase)))
  | known (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ratchet.concrete.ConcreteRatchetKernel) :
      Administrative (.inl (.inr (.installBeacon owner shell (.known kernel))))

private theorem abort_administrative (owner : RegistrationNativeBeaconFrontend.Owner source)
    (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.abort owner *> pure value : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A).run owners).run environment).AllQueriesSatisfy (Administrative (n := n) (KemSK := KemSK)) := by
  simp only [RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    seqRight_eq_bind, StateT.run, StateT.lift, StateT.monad_bind_def, StateT.bind,
    StateT.monad_pure_def, StateT.pure, bind_assoc, pure_bind]
  rw [allQueriesSatisfy_query_bind_iff]
  exact ⟨Administrative.advance _ _, fun _ => trivial⟩

private theorem install_administrative (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : registration.CompletedBeacon) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) index owner completed).run owners).run environment).AllQueriesSatisfy (Administrative (n := n) (KemSK := KemSK)) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run, StateT.lift,
    StateT.monad_bind_def, StateT.bind, StateT.monad_pure_def, StateT.pure, bind_assoc, pure_bind]
  rw [allQueriesSatisfy_query_bind_iff]
  constructor
  · exact Administrative.known _ _ _
  · intro installed
    cases installed with
    | false => exact abort_administrative owner _ owners environment
    | true =>
      simp only [RegistrationNativeBeaconFrontend.updatePhase]
      trivial

/-- The literal complete native terminal contains only actual phase advancement and known-kernel installation effects, on every abort and refusal branch. -/
theorem terminal_administrative (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM RegistrationNativeFinishFactor.Ending) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeFinishFactor.terminal (n := n) (KemSK := KemSK) index owner reply).run owners).run environment).AllQueriesSatisfy (Administrative (n := n) (KemSK := KemSK)) := by
  cases reply with
  | fail error | div => exact abort_administrative owner _ owners environment
  | ok result => cases result with
    | rejected =>
      simp only [RegistrationNativeFinishFactor.terminal, RegistrationNativeBeaconFrontend.updatePhase, seqRight_eq_bind]
      trivial
    | finished result => cases result with
      | none => exact abort_administrative owner _ owners environment
      | some completed => exact install_administrative index owner completed owners environment

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
variable {n : Nat} {KemSK E A Log : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def trusted (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) :
    OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      ((RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query) :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.trusted query))

/-- Trusted native program embedding retains its exact original oracle tree under the same root-aware interface. -/
theorem trusted_program_tree (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A) :
    simulateQ (trusted (source := source) (E := E)) work =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (simulateQ RegistrationNativeKemBeaconCompiler.trusted work)) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, trusted, ih]

/-- The actual nested owner/environment lifting retains an arbitrary private Stage tape without changing native state packing. -/
theorem old_nested (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old (E := E) (Log := Log) work).run past).run owners).run environment =
      (fun result => (((result.1.1, past), result.1.2), result.2)) <$>
        ((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work).run owners).run environment := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old,
    StateT.run_lift, StateT.run_map, bind_pure_comp]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential


local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Collected" => RootState × Trace


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Each actual permitted terminal native leaf has a deterministic complete root-service interpretation, derived from its concrete World operation. -/
theorem trusted_leaf (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (before : Collected)
    (quiet : Administrative query) :
    Deterministic ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (trusted (n := n) (source := source) (E := E) query)).run before) := by
  cases quiet with
  | advance owner phase => exact world_leaf configuration created credential _ before (advance owner phase _)
  | known owner shell kernel => exact world_leaf configuration created credential _ before (known owner shell kernel _)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- All actual administrative native continuations retain deterministic full source state without crypto or source sampling. -/
theorem administrative_program (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (quiet : work.AllQueriesSatisfy (Administrative (n := n) (KemSK := KemSK))) (before : Collected) :
    Deterministic ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (simulateQ (trusted (source := source) (E := E)) work)).run before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => exact ⟨(value, before), rfl⟩
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact sequenced _ _ (trusted_leaf configuration created credential query before quiet.1)
      (fun result => ih result.1 (quiet.2 result.1) result.2)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal complete native terminal has a deterministic interpretation from arbitrary owner/environment/root states, including all installation refusals and abort results. -/
theorem terminal_native (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM RegistrationNativeFinishFactor.Ending) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) (before : Collected) :
    Deterministic ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (n := n) (E := E)
        (RegistrationNativeFinishFactor.terminal (KemSK := KemSK) index owner reply)).run owners).run environment)).run before) := by
  change Deterministic ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          (((RegistrationNativeFinishFactor.terminal (n := n) (KemSK := KemSK) index owner reply).run owners).run environment))))).run before)
  rw [← trusted_program_tree]
  exact administrative_program configuration created credential _ (terminal_administrative index owner reply owners environment) before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- After the same completed body, the actual complete terminal Stage observation is the exact pure prior tape; full native updates remain underneath this projection. -/
theorem terminal_stage (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM RegistrationNativeFinishFactor.Ending) (past : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) (before : Collected) :
    (fun result => result.1.1.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
          (n := n) (KemSK := KemSK) (E := E) (Auxiliary := RegistrationServerRoleBackend.State) index owner reply).run past).run owners).run environment)).run before =
      pure past := by
  obtain ⟨actual, same⟩ := terminal_native configuration created credential index owner reply owners environment before
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal,
    old_nested, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [same, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.advance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.world_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.world_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_administrative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_administrative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.trusted_program_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.trusted_program_tree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.old_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.old_nested

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.trusted_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.trusted_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.administrative_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.administrative_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_stage
