-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface
/-! Local actual Native birth, Finish and agreement controllers use the ordinary indexed KEM service. The same shared platform, full classical fields, caches, writer logs and private KEM pool are retained; the sole projection is the separately accounted uniform analysis counter. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec old implementation)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-- The source compiler retains all actual native and external state, with KEM rows separated from its executable client. -/
def project (before : Native × P) :
    ((RegistrationNativeKemServerState.State n source × P) × PqxdhLiveKemBirth.Pool KemSK) :=
  ((RegistrationNativeKemServerState.project before.1, before.2), before.1.pool)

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

private theorem old_native_source (work : OracleComp (RegistrationNativeKemServerInterface.Spec n source KemSK) Value)
    (native : RegistrationNativeExperiment.M n KemSK source Value)
    (same : ∀ before, Prod.map id RegistrationNativeKemAcceptCompiler.nativeProject <$> native.run before =
      (simulateQ (RegistrationNativeKemServerInterface.source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
        representation created) work).run (RegistrationNativeKemAcceptCompiler.nativeProject before))
    (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (simulateQ old work)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins native)).run (before, previous) := by
  rw [project, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
  have changed := congrArg (Functor.map (fun result => (result.1, ((result.2.1, previous), result.2.2)))) (same before)
  simpa only [RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformExperiment.liftNative,
    RegistrationNativePlatformMldsaProgram.lift_coins, StateT.run, StateT.lift, bind_pure_comp,
    map_apply, Functor.map_map, project, RegistrationNativeKemAcceptCompiler.nativeProject, Prod.map, id_eq] using changed.symm

/-- Every actual trusted native birth, decapsulation or ordinary World primitive uses the ordinary same-reply indexed service. -/
theorem trusted_source (selected : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ old (RegistrationNativeKemBeaconCompiler.trusted selected))).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
          (RegistrationNativeExperiment.trusted setup checks representation created source selected))).run (before, previous) :=
  old_native_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _ _
    (RegistrationNativeKemBeaconCompiler.trusted_source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
      representation created selected) before previous

/-- Entire actual Beacon controllers, including constructor or Finish failures, retain their complete source/platform poststate through the ordinary indexed KEM client. -/
theorem beacon_source (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ old (RegistrationNativeKemBeaconCompiler.beacon work))).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
          (RegistrationNativeExperiment.beacon setup checks representation created work))).run (before, previous) :=
  old_native_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _ _
    (RegistrationNativeKemBeaconCompiler.beacon_source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
      representation created work) before previous

omit primitive in
private theorem native_agree_source (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Native) :
    Prod.map id RegistrationNativeKemAcceptCompiler.nativeProject <$>
      (RegistrationNativeExperiment.server
        (RegistrationServerNativeSource.agree setup checks representation created packet authenticated)).run before =
      (simulateQ (RegistrationNativeKemServerInterface.source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
        representation created) (RegistrationNativeKemSdkCompiler.begin setup checks authenticated)).run
          (RegistrationNativeKemAcceptCompiler.nativeProject before) := by
  have same := RegistrationNativeKemSdkCompiler.agree_source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
    representation created packet authenticated (RegistrationNativeKemServerState.ofNative before, before.pool)
  simpa only [RegistrationNativeKemSdkCompiler.server, RegistrationNativeExperiment.server, StateT.run, Functor.map_map,
    RegistrationNativeKemServerCompiler.project, RegistrationNativeKemAcceptCompiler.nativeProject,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.ofNative,
    RegistrationNativeKemServerState.mask, Prod.map, id_eq] using same

/-- The actual generated-ephemeral Server agreement uses the ordinary same-reply indexed KEM client while retaining every reached scalar, source root and failure state. -/
theorem agree_source (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Native) (previous : P) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ old (RegistrationNativeKemSdkCompiler.begin setup checks authenticated))).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
          (RegistrationNativeExperiment.server
            (RegistrationServerNativeSource.agree setup checks representation created packet authenticated)))).run (before, previous) :=
  old_native_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _ _
    (native_agree_source setup checks wire route representation created packet authenticated) before previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.trusted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.trusted_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.agree_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemNative.agree_source
