-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePrefixQueries

/-! The complete original preparation and driver prefix crosses the actual Known compiler with one same joint result. Its query restriction is supplied internally, and both allocation and approved stamp counters remain verbatim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- A proved free prefix map and its local query restriction lift through the SAME original random interpreter. -/
theorem finish_prefix_compiled {Kept A B : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (post : A → B) (original : OracleComp ServiceSpec A) (erased : OracleComp ServiceSpec B)
    (same : post <$> original = erased) (safe : original.AllQueriesSatisfy RetainedServiceQuery)
    (before : Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map post (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) original)).run before =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position) erased))).run
      ((Prod.map id (Prod.map id (receiveView keep))) before) := by
  have actual := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells kdf world stop direction position) original)
    (finish_evaluate_retained kdf world stop direction position original safe) before
  have mapped := congrArg (fun work => Prod.map post id <$> work) actual
  rw [← same, simulateQ_map, simulateQ_map, simulateQ_map, StateT.run_map]
  simpa only [Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped

/-- The same free prefix lift retains the original approved stamp and both reached counters. -/
theorem finish_prefix_compiled_stamped {Kept C A B : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (post : A → B) (original : OracleComp ServiceSpec A) (erased : OracleComp ServiceSpec B)
    (same : post <$> original = erased) (safe : original.AllQueriesSatisfy RetainedServiceQuery)
    (before : Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) :
    Prod.map post (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) original)).run before =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position) erased))).run
      ((Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) before) := by
  have actual := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells kdf world stop direction position) original)
    (finish_evaluate_retained kdf world stop direction position original safe) before
  have mapped := congrArg (fun work => Prod.map post id <$> work) actual
  rw [← same, simulateQ_map, simulateQ_map, simulateQ_map, StateT.run_map]
  simpa only [Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped

/-- Complete actual preparation crosses the original random compiler from its entering kept locals alone. -/
theorem finish_prepare_compiled {Kept I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishLocals direction position) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((prepare setup index packet).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells setup.source world stop direction position)
        ((((erasedFinishPrepare setup index packet).run (projectedOwners direction position before.2.1.1 owners)).run
          environment).run (before.1, slotView direction position before.2))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto setup.source world stop _ _ _
    (finish_prepare_view setup direction position index packet owners environment before)
    (finish_prepare_queries setup direction position index packet owners environment before) (next, replay)

/-- Complete actual preparation retains the original approved stamp and all reached allocation/replay state. -/
theorem finish_prepare_compiled_stamped {Kept C I : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishLocals direction position) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((prepare setup index packet).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells setup.source world stop direction position)
        ((((erasedFinishPrepare setup index packet).run (projectedOwners direction position before.2.1.1 owners)).run
          environment).run (before.1, slotView direction position before.2))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto setup.source world stop _ _ _
    (finish_prepare_view setup direction position index packet owners environment before)
    (finish_prepare_queries setup direction position index packet owners environment before) (next, replay)

/-- The entire actual driver program crosses the original random compiler with its same full reached locals and replay state. -/
theorem finish_driver_compiled {Kept I A : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishLocals direction position) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
            owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells setup.source world stop direction position)
        ((((simulateQ (erasedFinishDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
          (projectedOwners direction position before.2.1.1 owners)).run environment).run
            (before.1, slotView direction position before.2))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto setup.source world stop _ _ _
    (finish_driver_program_view setup selected pairs publicKey challenge exposed owner oneTime rootIndex direction position work owners environment before)
    (finish_driver_queries setup selected pairs publicKey challenge exposed owner oneTime rootIndex direction position work owners environment before)
    (next, replay)

/-- The same whole driver law retains the original approved stamp and every reached counter. -/
theorem finish_driver_compiled_stamped {Kept C I A : Type} {base : OracleSpec I} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishLocals direction position) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells setup.source world stop direction position)
          ((((simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
            owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells setup.source world stop direction position)
        ((((simulateQ (erasedFinishDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
          (projectedOwners direction position before.2.1.1 owners)).run environment).run
            (before.1, slotView direction position before.2))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto setup.source world stop _ _ _
    (finish_driver_program_view setup selected pairs publicKey challenge exposed owner oneTime rootIndex direction position work owners environment before)
    (finish_driver_queries setup selected pairs publicKey challenge exposed owner oneTime rootIndex direction position work owners environment before)
    (next, replay)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prepare_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_queries]
