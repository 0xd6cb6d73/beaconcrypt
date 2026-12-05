-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource
/-! Parsed-counter facts are proved on actual pool-free native/platform callbacks before composing any root interpreter. This avoids transporting a real-root counter law across a random-root hop. Full callback values and native/platform poststates remain in the executable source. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open BeaconcryptCore.Refinement
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "Native" => Client × P

/-- Exact parsed-counter update requested by the actual pool-free interface. -/
def afterAmbientCounter
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain)
    (before : Native) : Nat :=
  match query with | .inl (.put after) => after.parsedAccepts | _ => before.1.parsedAccepts

private theorem counter_map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The actual packed Server-state update retains the parsed counter for every source subprogram, including arbitrary platform failure/poststate. -/
theorem packed_server_counter
    (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value)
    (before : Native) (result : Value × Native)
    (called : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.server (source := source) work)).run before)) :
    result.2.1.parsedAccepts = before.1.parsedAccepts := by
  simp only [RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, counter_map_apply, Functor.map_map] at called
  exact let ⟨_actual, _called, same⟩ := mem_support_map_peel _ _ called
    congrArg (fun result : Value × Native => result.2.1.parsedAccepts) same

/-- Actual dynamic record callbacks and their uniform-only mask retain the parsed counter, including absent owners and every writer result. -/
theorem packed_record_counter
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : Native)
    (result : (PqxdhRecordLiftInterface.RecordSpec .O).Range query × Native)
    (called : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (fun current => Prod.map id RegistrationNativeKemServerState.mask <$>
        (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route query).run current)).run before)) :
    result.2.1.parsedAccepts = before.1.parsedAccepts := by
  rcases query with serverQuery | ⟨owner, ownerQuery⟩
  case inr =>
    cases ownerQuery
    all_goals cases found : before.1.beacons[owner]?
    all_goals simp only [RegistrationNativePlatformPackedState.pack,
      RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryKemHandler.world,
      found, StateT.run, counter_map_apply, StateT.monad_pure_def, StateT.pure,
      Functor.map_map, map_pure, mem_support_pure_iff] at called
    all_goals first
      | exact congrArg (fun result : _ × Native => result.2.1.parsedAccepts) called
      | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
          congrArg (fun result : _ × Native => result.2.1.parsedAccepts) same)
  all_goals simp only [RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryKemHandler.world,
    StateT.run, counter_map_apply, Functor.map_map] at called
  exact let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
    congrArg (fun result : _ × Native => result.2.1.parsedAccepts) same


section Current
attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain
variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every actual Current callback preserves the parsed counter, including pin/authentication, reservation, native retention, Build, records and arbitrary writer poststates. -/
theorem current_counter (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : Native) (result : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Range query × Native)
    (called : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query)).run before)) :
    result.2.1.parsedAccepts = before.1.parsedAccepts := by
  cases query with
  | pin => exact packed_server_counter (RegistrationNativePlatformSourceBuild.pin RegistrationNativePlatformMldsaProgram.coins) before result called
  | authenticate pin packet =>
    exact packed_server_counter (RegistrationNativePlatformSourceAccept.authenticate
      RegistrationNativePlatformMldsaProgram.coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      route source.verify pin packet) before result called
  | retain accepted =>
    exact packed_server_counter (RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationServerNativeSource.retain created accepted)) before result called
  | build handle application =>
    exact packed_server_counter (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
      setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
      (RegistrationNativeMldsa.owned source credential) helper writer handle application) before result called
  | record query => exact packed_record_counter setup wire reserveFrame route query before result called
  | _ =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPackedState.pack, StateT.lift, StateT.run,
      bind_pure_comp, counter_map_apply, Functor.map_map] at called
    exact let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
      congrArg (fun result : _ × Native => result.2.1.parsedAccepts) same

/-- The actual native/Current service changes its parsed counter only when its explicit native Put request supplies a replacement. This per-query law precedes every root interpretation. -/
theorem ambient_counter (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain)
    (before : Native) (result : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Range query × Native)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
      setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before)) :
    result.2.1.parsedAccepts = afterAmbientCounter query before := by
  cases query with
  | inr current => exact current_counter setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer current before result called
  | inl nativeQuery =>
    cases nativeQuery
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativeKemServerInterface.other, RegistrationNativeKemServerInterface.server,
      StateT.run, map_pure, Functor.map_map, mem_support_pure_iff] at called
    all_goals first
      | exact congrArg (fun result : _ × Native => result.2.1.parsedAccepts) called
      | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
          congrArg (fun result : _ × Native => result.2.1.parsedAccepts) same)

#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService includes [
  RegistrationNativePlatformSourceAccept.authenticate, RegistrationServerNativeSource.retain,
  RegistrationNativePlatformSourceSeal.build, RegistrationNativePlatformOrdinaryKemHandler.record,
  RegistrationNativeKemServerState.mask]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService includes [
  RegistrationNativeKemServerInterface.other, RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService]
#guard_full_output_values current_counter includes [packed_server_counter, packed_record_counter]
#guard_full_output_values ambient_counter includes [current_counter]
#guard_full_output_values afterAmbientCounter includes [RegistrationNativeKemServerState.State.parsedAccepts]

end Current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.afterAmbientCounter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.afterAmbientCounter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.packed_server_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.packed_server_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.packed_record_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.packed_record_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.current_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.current_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ambient_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ambient_counter
