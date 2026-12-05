-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls
/-! The private parent row is the same canonical full76 cell used by the actual current native factory. All other cells use the supplied prior lookup, while dynamic writers, CTX replies, native counters and complete platform state retain their original behavior. This equality does not assert that the prior or marked row is independently sampled. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells
open PqxdhJointKdf
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic (nativeBackend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}

theorem native_table (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (entry : Entry) (target : RootOutput) :
    nativeBackend (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry target =
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives
        RegistrationNativePlatformMldsaProgram.coins
        (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve := by
  funext query before
  rcases query with request | (request | (request | (request | frame)))
  · simp only [nativeBackend, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives, pure_bind]
  · simp only [nativeBackend, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives,
      RegistrationNativePlatformMldsaProgram.lift_coins, RegistrationNativePlatformOrdinaryWorld.primitives]
  · simp only [nativeBackend, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives,
      RegistrationNativePlatformMldsaProgram.lift_coins, RegistrationNativePlatformOrdinaryWorld.primitives]
  · simp only [nativeBackend, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives,
      RegistrationNativePlatformMldsaProgram.lift_coins, RegistrationNativePlatformOrdinaryWorld.primitives]
  · rfl

theorem program_source {Metadata Value : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (entry : Entry) (target : RootOutput) (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec Value)
    (before : RawCtxChainOwner.State RawCtxSelectedChain.Kernel Metadata) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellOrdinary.primitives
      RegistrationNativePlatformMldsaProgram.coins
      (fun address => pure (RawCtxSelectedParentTable.lookup prior entry target address)) setup codec reserve)
      ((simulateQ (RawCtxMixedOwner.ownerImpl senderId decode) work).run
        (RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target))) <$>
        (simulateQ (RawCtxChainOwner.ownerImpl
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.calls
            (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target))
          senderId decode) work).run before := by
  have coupled := RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.program_source
    (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) prior entry target senderId decode work before
  rw [native_table] at coupled
  exact coupled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells.native_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells.native_table

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells.program_source
