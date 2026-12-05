-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCurrent
/-! The ordinary indexed compiler's internal get/put operations retain the complete operational Native/platform state and separate private KEM pool. These operations are reduction internals, not part of the adversary's post-disclosure query interface. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec old implementation)
open RegistrationNativePlatformPublicAdapterArchivalKemNative (project)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem modify_apply {S : Type} {m : Type → Type} [Monad m] (update : S → S) (before : S) :
    (modify update : StateT S m Unit) before = pure ((), update before) := rfl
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

/-- Reading the normalized local client retains the same actual Native/platform and private pool after projection. -/
theorem get_source (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ old RegistrationNativeKemServerInterface.get)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (fun current : Native => pure (RegistrationNativeKemServerState.project current, current) :
          StateT Native (StateT P ProbComp) (RegistrationNativeKemServerState.State n source))).run (before, previous) := by
  rw [project, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, RegistrationNativePlatformPackedState.pack,
    StateT.run, pure_apply, map_pure, project, Prod.map, id_eq,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask_idempotent]

/-- Installing a locally computed client changes no private KEM row or shared platform state. -/
theorem put_source (after : RegistrationNativeKemServerState.State n source) (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ old (RegistrationNativeKemServerInterface.put after))).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (modify fun current : Native => RegistrationNativeKemServerState.toNative after current.pool :
          StateT Native (StateT P ProbComp) Unit)).run (before, previous) := by
  rw [project, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.put, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, RegistrationNativePlatformPackedState.pack,
    StateT.run, modify_apply, pure_apply, map_pure, project, Prod.map, id_eq,
    RegistrationNativeKemServerState.project,
    RegistrationNativeKemServerState.toNative]
  rfl

/-- The separate parsed-attempt counter increments before the source Accept controller, independently of the selected encapsulation index. -/
theorem increment_source (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ old (RegistrationNativeKemServerInterface.modify
        (fun current => { current with parsedAccepts := current.parsedAccepts + 1 })))).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (modify fun current : Native => { current with parsedAccepts := current.parsedAccepts + 1 } :
          StateT Native (StateT P ProbComp) Unit)).run (before, previous) := by
  rw [project, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get,
    RegistrationNativeKemServerInterface.put, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
    RegistrationNativeKemServerInterface.other, RegistrationNativePlatformPackedState.pack,
    bind_apply, StateT.run, modify_apply, pure_apply, map_pure, pure_bind, project,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
    RegistrationNativeKemServerState.ofNative, RegistrationNativeKemServerState.maskServer,
    RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState.get_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState.get_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState.put_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState.put_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState.increment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState.increment_source
