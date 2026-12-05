-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard
/-! The original source refusal gate wraps the same partial predecessor-table World, preserving every admitted and refused request and full dynamic platform state. The executable interface contains no consumed-chain interpretation, selected input or reconstructed source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (native)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld (Backend World)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainPublicGuard (shell shell_source)
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK P E Reader Response : Type} {baseSpec : OracleSpec I}

noncomputable def guarded (n : Nat) (base : Backend P) (prior : Prior) (entry : Entry) (challenge : RatchetKdfResponse)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT World (StateT P ProbComp)) := fun query before =>
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shell before) with
  | some reply => pure (reply, before)
  | none => (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.handler base prior entry challenge route read query).run before

theorem query_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) (entry : Entry) (target : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain)
    (before : World) (previous : P) :
    ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve route (.inr (.inr query))).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.2), result.2)) <$>
        ((guarded n (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target)
          route codec.frameRead query).run before).run previous := by
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (shell before) with
  | none =>
      simpa only [guarded, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded,
        StateT.run, shell_source, refused]
        using RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentWorld.query_source
          setup codec reserve prior entry target route query before previous
  | some reply =>
      simp only [guarded, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded,
        StateT.run, shell_source, refused]
      rfl

theorem program_source {Value : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) (entry : Entry) (target : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : World) (previous : P) :
    ((simulateQ (fun query => RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.guarded
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve route (.inr (.inr query))) work).run
      (native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)).run previous =
      (fun result => ((result.1.1, native (n := n) (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.2), result.2)) <$>
        ((simulateQ (guarded n (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target)
          route codec.frameRead) work).run before).run previous := by
  induction work using OracleComp.inductionOn generalizing before previous with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [query_source setup codec reserve prior entry target route query before previous, bind_map_left]
      exact bind_congr fun result => ih result.1.1 result.1.2 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentGuard.program_source
