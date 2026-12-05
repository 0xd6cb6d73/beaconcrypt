-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost
/-! The actual current archival first phase, exact normalized classical reveal and adaptive real post client form one executable ordinary indexed KEM program. No KEM row or private sampler-cost receipt is exposed. Counter-bearing source resource experiments remain separate from the returned Boolean observation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution
private theorem map_identity {Value : Type} (work : ProbComp Value) :
    (fun value => value) <$> work = work := id_map work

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
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal disclose)

noncomputable def client {Value : Type} (initial : Client n source) (past : Archive)
    (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    OracleComp (ServiceSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool := do
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated
    (setup := setup) (checks := checks) created) first).run past
  let terminal ← simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemPost.free setup)
    (after (.ok result.1) (disclose (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created initial ++
      result.2 ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created terminal)))

noncomputable def native {Value : Type} (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ProbComp Bool := do
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential) first).run before
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
    configuration.agreement.representation created RegistrationNativePlatformMldsaProgram.coins)
    (after (.ok result.1) (disclose (RegistrationNativePlatformPublicAdapterArchivalCore.complete created before.1.1 result)))).run
      (RegistrationNativePlatformPublicAdapterArchivalCore.backend result.2)

omit [PublicWrapperPlatform.CryptoOperations] in
private theorem first_phase {Value : Type} (first : OracleComp LowSpec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated
        (setup := setup) (checks := checks) created) first).run before.2)).run
          (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1) =
      (fun result => ((result.1, result.2.2), RegistrationNativePlatformPublicAdapterArchivalKemNative.project result.2.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential) first).run before := by
  have coupled := RegistrationNativePlatformPublicAdapterArchivalKemArchive.program configuration created credential first before
  have changed := congrArg (Functor.map (fun result => ((result.1, result.2.1), result.2.2))) coupled
  simp only [RegistrationNativeStateInterpreter.interpret, RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformInterpret.state, StateT.run, Functor.map_map,
    RegistrationNativePlatformPublicAdapterArchivalKemArchive.project, Prod.map, id_eq] at changed
  simpa only [Prod.mk.eta, map_identity, StateT.run] using changed.symm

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
/-- The actual complete current native two-phase archival observation is exactly the executable ordinary indexed KEM client, with the same normalized reveal and adaptive post value. -/
theorem compiled {Value : Type} (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    native configuration created credential first after before =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
        (client (setup := setup) (checks := checks) created (RegistrationNativeKemServerState.project before.1.1) before.2 first after)).run
          (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1) := by
  unfold native client
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  rw [first_phase]
  simp only [bind_map_left]
  apply bind_congr
  intro result
  rw [get_run configuration created credential result.2.1, pure_bind]
  simpa only [RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalCore.complete, RegistrationNativeKemServerState.project,
    RegistrationNativePlatformPublicAdapterArchivalKemCost.fields_mask,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native] using
      RegistrationNativePlatformPublicAdapterArchivalKemPost.native_post setup checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
        configuration.keyView configuration.sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
        (after (.ok result.1) (disclose (RegistrationNativePlatformPublicAdapterArchivalCore.complete created before.1.1 result))) result.2

noncomputable def sourceGame {Value : Type} (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) : ProbComp Bool := do
  let output ← RegistrationNativePlatformPublicAdapterSourceRuntime.run
    (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) first)
    (RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration created credential before log)
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
    configuration.agreement.representation created RegistrationNativePlatformMldsaProgram.coins)
    (after (Prod.fst <$> output.1) (disclose
      (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view
        (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
          (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential before.1 before.2)) output)))).run
      (output.2.1, output.2.2.1)

/-- The same actual current source first run, complete normalized reveal and adaptive post service are its internally derived native two-phase observation. -/
theorem source_native {Value : Type} (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    sourceGame configuration created credential first after before log =
      native configuration created credential first after
        (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log) := by
  have observation := RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view
    configuration created credential first before log
  let continuation (view : (RustM Value × (RegistrationNativePlatformSdkReification.Backend n KemSK × P)) × Reveal) : ProbComp Bool :=
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks
      configuration.agreement.representation created RegistrationNativePlatformMldsaProgram.coins)
      (after view.1.1 view.2)).run view.1.2
  have same := congrArg (fun computation => computation >>= continuation) observation
  simp only [bind_map_left] at same
  simpa only [sourceGame, native, continuation] using same

/-- The complete actual current source two-phase archival observation has its executable ordinary indexed KEM client, without a caller whole-runtime equality or secrecy premise. -/
theorem source_compiled {Value : Type} (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    sourceGame configuration created credential first after before log =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
        (client (setup := setup) (checks := checks) created (RegistrationNativeKemServerState.project before.1.1.1)
          (RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log) first after)).run
            (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1.1) :=
  (source_native configuration created credential first after before log).trans
    (compiled configuration created credential first after
      (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution.source_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution.source_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution.source_compiled
