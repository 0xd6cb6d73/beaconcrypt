-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent
/-! Dynamic source Init publication uses the ordinary indexed KEM service and the actual shared-platform writer. Full owner/environment state, private generated rows, source failures and writer poststates remain exact after the uniform-only analysis projection. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec old implementation current)
open RegistrationNativePlatformPublicAdapterArchivalKemNative (project)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

noncomputable def handler : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK)
    (OracleComp (Spec n source E KemSK))
  | .inl selected => simulateQ old (RegistrationNativeKemBeaconCompiler.trusted selected)
  | .inr selected => current (.writer selected)

noncomputable def program (setup : Setup base KemSK) (index : Nat) :
    OracleComp (Spec n source E KemSK) (RustM (Option Pqxdh.Bytes)) := do
  let before ← simulateQ old RegistrationNativeKemServerInterface.get
  let result ← simulateQ handler
    (((RegistrationNativePlatformGenericBundle.program E setup source index).run before.beacons).run
      (RegistrationWorldAgreementCompiler.erase before.server.world))
  let reached ← simulateQ old RegistrationNativeKemServerInterface.get
  simulateQ old (RegistrationNativeKemServerInterface.put
    { reached with
      beacons := result.1.2
      server := { reached.server with world := RegistrationWorldAgreementCompiler.join result.2 reached.server.world.world.1 } })
  pure (do let optional ← result.1.1
           .ok (optional.map TranscriptAuthParts.absSlice))

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "impl" => implementation (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

/-- Every actual trusted/writer step in Init publication retains the same current Native/platform result through ordinary indexed KEM replies. -/
theorem query_source (selected : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : Native) (previous : P) :
    (simulateQ impl (handler selected)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins setup checks
          representation created source writer selected)).run (before, previous) := by
  cases selected with
  | inl selected =>
      exact RegistrationNativePlatformPublicAdapterArchivalKemNative.trusted_source setup checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        selected before previous
  | inr selected =>
      exact RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
        created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
        (.writer selected) before previous

/-- Arbitrary adaptive trusted/writer continuations preserve the complete source/platform/private-pool result. -/
theorem tree_source (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value)
    (before : Native) (previous : P) :
    (simulateQ impl (simulateQ handler work)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (simulateQ (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins setup checks
          representation created source writer) work)).run (before, previous) := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (fun selected => RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformMldsaProgram.coins setup checks
        representation created source writer selected))
    (fun selected => simulateQ impl (handler selected)) project
    (fun selected before => (query_source setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected before.1 before.2).symm) work (before, previous)
  rw [← RegistrationNativePlatformPackedState.simulate_pack] at same
  rw [← QueryImpl.simulateQ_compose]
  exact same.symm

private theorem get_run (before : RegistrationNativeKemServerState.State n source) (previous : P)
    (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ impl (simulateQ old RegistrationNativeKemServerInterface.get)).run ((before, previous), pool) =
      pure (RegistrationNativeKemServerState.mask before, ((RegistrationNativeKemServerState.mask before, previous), pool)) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

private theorem put_run (after before : RegistrationNativeKemServerState.State n source) (previous : P)
    (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ impl (simulateQ old (RegistrationNativeKemServerInterface.put after))).run ((before, previous), pool) =
      pure ((), ((RegistrationNativeKemServerState.mask after, previous), pool)) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.put, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

/-- Actual Init publication, including every dynamic writer refusal, retains the full source/platform/private-pool poststate through the ordinary indexed client. -/
theorem program_source (index : Nat) (before : Native) (previous : P) :
    (simulateQ impl (program setup index)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.bundle RegistrationNativePlatformMldsaProgram.coins setup checks
          representation created source writer index)).run (before, previous) := by
  simp only [program, simulateQ_bind, simulateQ_pure, StateT.run_bind, project, get_run, pure_bind]
  have canonical : RegistrationNativeKemServerState.mask (RegistrationNativeKemServerState.project before) =
      RegistrationNativeKemServerState.project before := RegistrationNativeKemServerState.mask_idempotent _
  simp only [canonical]
  erw [tree_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _ before previous]
  simp only [bind_map_left, Prod.map, id_eq, project, get_run, put_run, pure_bind,
    StateT.run_pure, bind_pure_comp]
  simp only [map_pure, bind_pure_comp, RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformExperiment.bundle, StateT.run, map_apply, Functor.map_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle.tree_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle.tree_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle.program_source
