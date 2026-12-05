-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostRealCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemArchive
/-! The actual real post query interface runs through the same ordinary indexed service while preserving its incoming shared hash cache. No post operation requests a KEM key or sampling-cost receipt, and no earlier Extract history is initialized by this real-reply projection. -/
open CoreModels Aeneas OracleComp OracleSpec beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec old implementation)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev PostSpec := RegistrationNativePlatformPublicAdapterArchivalPost.Spec
abbrev Backend := ((RegistrationNativeKemServerState.State n source × P) × PqxdhLiveKemBirth.Pool KemSK)

def project (before : Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) : CtxRomAuth.CtxRO.QueryCache :=
  before.1.1.server.world.world.1.primitive.2

noncomputable def free (setup : Setup base KemSK) : QueryImpl PostSpec (OracleComp (Spec n source E KemSK))
  | .inl coin => simulateQ old (RegistrationNativeKemBeaconCompiler.trusted (.inl (.inl coin)))
  | .inr (.hmac key message) => pure (setup.hmac.eval key message)
  | .inr (.hash bytes) => simulateQ old (RegistrationNativeKemBeaconCompiler.trusted (.inl (.inr (.hash bytes))))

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

/-- Every real post query retains its actual reply and same incoming hash cache through the ordinary indexed KEM service. -/
theorem query_source (selected : PostSpec.Domain) (before : Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$> (simulateQ impl (free setup selected)).run before =
      (RegistrationNativePlatformPublicAdapterArchivalPostRealCache.interpreter setup.hmac selected).run (project before) := by
  rcases before with ⟨⟨before, previous⟩, pool⟩
  cases selected with
  | inl coin =>
      simp only [free]
      rw [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
      simp only [RegistrationNativeKemBeaconCompiler.trusted, simulateQ_spec_query,
        RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
        RegistrationNativeKemServerInterface.other, RegistrationNativePlatformPublicAdapterArchivalPostRealCache.interpreter,
        PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.sampled, PqxdhRecordLiftWorld.countCoin,
        PqxdhRecordLiftWorld.chargeEffect, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map,
        project, RegistrationNativeKemServerState.mask, RegistrationNativeKemServerState.maskServer,
        RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq]
      rfl
  | inr selected =>
      cases selected with
      | hmac key message =>
          simp only [free, simulateQ_pure, StateT.run_pure,
            RegistrationNativePlatformPublicAdapterArchivalPostRealCache.interpreter, map_pure, Prod.map, id_eq]
      | hash bytes =>
          simp only [free]
          rw [RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program]
          simpa only [RegistrationNativeKemBeaconCompiler.trusted, simulateQ_spec_query,
            RegistrationNativeKemServerInterface.source, RegistrationNativeKemInterface.source,
            RegistrationNativeKemServerInterface.other, RegistrationNativePlatformPublicAdapterArchivalPostRealCache.interpreter,
            PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled,
            PqxdhRecordLiftWorld.chargeEffect, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map,
            project, RegistrationNativeKemServerState.mask, RegistrationNativeKemServerState.maskServer,
            RegistrationNativeKemWorldUniform.mask, Prod.map, Prod.mk.eta, id_eq] using
              RegistrationNativePlatformPublicAdapterArchivalPostCache.counted_reply
                ((CtxRomAuth.ctxRandomOracle ((), bytes)).run before.server.world.world.1.primitive.2)
                before.server.world.world.1.primitive.1.uniform

/-- Any adaptive real post client retains exactly its original replies and incoming shared hash cache. -/
theorem program_source (work : OracleComp PostSpec Value)
    (before : Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$> (simulateQ impl (simulateQ (free setup) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPostRealCache.interpreter setup.hmac) work).run (project before) := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (fun selected => simulateQ impl (free setup selected))
    (RegistrationNativePlatformPublicAdapterArchivalPostRealCache.interpreter setup.hmac) project
    (query_source setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer) work before
  rw [← QueryImpl.simulateQ_compose]
  exact same

omit primitive in
/-- The actual terminal source backend and its ordinary indexed client retain exactly the same existing hash cache. -/
theorem cache_native (before : RegistrationNativePlatformPublicAdapterArchivalCore.State
    (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    project (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1) =
      RegistrationNativePlatformPublicAdapterArchivalPostRealCache.source_project
        (RegistrationNativePlatformPublicAdapterArchivalCore.backend before) := rfl

/-- The actual adaptive post client and its ordinary indexed program return exactly the same value at each actual terminal Native state, regardless of discarded uniform accounting counters. -/
theorem native_post (work : OracleComp PostSpec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State
      (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins) work).run
        (RegistrationNativePlatformPublicAdapterArchivalCore.backend before) =
      Prod.fst <$> (simulateQ impl (simulateQ (free setup) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1) := by
  have original := congrArg (Functor.map Prod.fst)
    (RegistrationNativePlatformPublicAdapterArchivalPostRealCache.source_program setup checks representation created work
      (RegistrationNativePlatformPublicAdapterArchivalCore.backend before))
  have compiled := congrArg (Functor.map Prod.fst)
    (program_source setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer work (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1))
  simp only [Functor.map_map, Prod.map, id_eq] at original compiled
  rw [cache_native] at compiled
  exact original.trans compiled.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.cache_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.cache_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.native_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemPost.native_post
