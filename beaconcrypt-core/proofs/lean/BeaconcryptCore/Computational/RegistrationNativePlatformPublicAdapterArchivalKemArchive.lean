-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost
/-! The ordinary indexed KEM client accumulates the same chronological classical source archive at the exact current low callback boundaries. Neither private KEM rows nor sampler receipts enter its normalized later-disclosure handoff. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive
private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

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


open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev Client (n : Nat) (source : RegistrationNativeMldsa.Source) := RegistrationNativeKemServerState.State n source


abbrev ServiceSpec := RegistrationNativePlatformPublicAdapterArchivalKemSource.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
abbrev State := Archive × Backend (n := n) (source := source) (P := P) (KemSK := KemSK)

def project (before : RegistrationNativePlatformPublicAdapterArchivalCore.State
    (n := n) (source := source) (P := P) (KemSK := KemSK)) : State (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (before.2, RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1)

noncomputable def annotated : QueryImpl LowSpec (StateT Archive (OracleComp (ServiceSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))) :=
  fun selected past => do
    let before ← simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get
    let reply ← RegistrationNativePlatformPublicAdapterArchivalKemSource.free (setup := setup) (checks := checks) selected
    let after ← simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get
    pure (reply, past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before ++
      (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created after ++
        RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after))

noncomputable def interpreter : QueryImpl LowSpec (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun selected =>
  RegistrationNativeStateInterpreter.interpret
    (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
    (annotated (setup := setup) (checks := checks) created selected)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem get_run (before : RegistrationNativeExperiment.State n KemSK source × P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      pure (RegistrationNativeKemServerState.project before.1,
        RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project
  rw [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask_idempotent]

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual boundary-by-boundary classical archival accumulation has the same ordinary indexed KEM implementation and complete reached operational state. -/
theorem query (selected : LowSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential selected).run before =
      (interpreter configuration created credential selected).run (project before) := by
  simp only [interpreter, RegistrationNativeStateInterpreter.interpret, RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformInterpret.state, annotated, project, StateT.run, simulateQ_bind, simulateQ_pure]
  simp only [bind_apply, bind_pure_comp]
  have read := get_run configuration created credential before.1
  simp only [StateT.run] at read
  rw [read]
  simp only [pure_bind]
  have call := RegistrationNativePlatformPublicAdapterArchivalKemSource.query configuration created credential selected before.1
  simp only [StateT.run] at call
  rw [call]
  have reads := get_run (n := n) configuration created credential
  simp only [StateT.run] at reads
  simp only [bind_map_left, map_apply, Prod.map, id_eq, reads, map_pure, bind_pure_comp, Functor.map_map]
  simp only [RegistrationNativePlatformPublicAdapterArchivalCore.interpreter,
    RegistrationNativePlatformPublicAdapterArchivalCore.advance, Functor.map_map, Prod.map, id_eq, project,
    RegistrationNativeKemServerState.project, RegistrationNativePlatformPublicAdapterArchivalKemCost.fields_mask,
    RegistrationNativePlatformPublicAdapterArchivalKemCost.ephemeral_mask,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral_native]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every adaptive current-source first phase retains its full classical archive through ordinary indexed KEM replies. -/
theorem program {Value : Type} (work : OracleComp LowSpec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential) work).run before =
      (RegistrationNativeStateInterpreter.interpret
        (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
        (simulateQ (annotated (setup := setup) (checks := checks) created) work)).run (project before) := by
  rw [RegistrationNativeStateInterpreter.simulate_interpret]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project
    (query configuration created credential) work before

noncomputable def complete {Value : Type} (before : RegistrationNativeExperiment.State n KemSK source)
    (result : Value × State (n := n) (source := source) (P := P) (KemSK := KemSK)) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created (RegistrationNativeKemServerState.project before) ++
    result.2.1 ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created result.2.2.1.1

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers in
/-- The complete normalized later-disclosure archive retains the same earlier/current classical entries without reading a private KEM row. -/
theorem complete_project {Value : Type} (before : RegistrationNativeExperiment.State n KemSK source)
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    complete created before (Prod.map id project result) =
      RegistrationNativePlatformPublicAdapterArchivalCore.complete created before result := by
  simp only [complete, project, RegistrationNativePlatformPublicAdapterArchivalKemNative.project,
    RegistrationNativePlatformPublicAdapterArchivalCore.complete, RegistrationNativeKemServerState.project,
    RegistrationNativePlatformPublicAdapterArchivalKemCost.fields_mask,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native, Prod.map, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive.complete_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive.complete_project
