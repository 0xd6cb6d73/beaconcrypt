-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedAll
/-! The actual view, arbitrary-transcript read and KEM-read branches retain their full replies and original reached state under both compilers. Their concrete service query restrictions are supplied internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

noncomputable def erasedServiceWork {Kept S A : Type} (keep : Pqxdh.Bytes → Kept)
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat)
    (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
    (before : SlotViewType n source P KemSK) (replay : S) :
    ProbComp ((A × SlotViewType n source P KemSK) × S) :=
  (simulateQ handler (simulateQ (retainedKnownQuery keep)
    (simulateQ (evaluateCells kdf world stop direction position) (work.run before)))).run replay

theorem nonlow_view_queries (before : SlotViewType n source P KemSK) :
    ((erasedViewWord (source := source)).run before).AllQueriesSatisfy RetainedServiceQuery := by
  dsimp only [erasedViewWord, StateT.run]
  exact allQueriesSatisfy_pure _ _

theorem nonlow_kem_queries
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (handle : Nat) (before : SlotViewType n source P KemSK) :
    ((erasedReadKem (source := source) setup selected pairs publicKey challenge handle).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  exact typed_provider_queries _ before

theorem nonlow_read_queries {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : SlotViewType n source P KemSK) :
    ((erasedReadWord (source := source) created credential target transcript request).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  dsimp only [erasedReadWord, StateT.run]
  exact allQueriesSatisfy_bind (typed_cell_queries_retained _) (fun _ => allQueriesSatisfy_pure _ _)

theorem nonlow_view_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target .view).run before))).run (next, replay) =
      erasedServiceWork keep (erasedKnownReduction keep decode crypto) cfg.setup.source world stop direction position
        (erasedViewWord (source := source)) (slotView direction position before)
        (next, replay.1, receiveView keep replay.2) := by
  let work := (erasedViewWord (source := source)).run (slotView direction position before)
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work
    (nonlow_view_queries (slotView direction position before))
  have sourceView := view_word_view direction position before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
  exact viewed.trans compiled

theorem nonlow_view_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target .view).run before))).run (next, replay) =
      erasedServiceWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg.setup.source world stop direction position
        (erasedViewWord (source := source)) (slotView direction position before)
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  let work := (erasedViewWord (source := source)).run (slotView direction position before)
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work
    (nonlow_view_queries (slotView direction position before))
  have sourceView := view_word_view direction position before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
  exact viewed.trans compiled

theorem nonlow_kem_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (handle : Nat) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.kem handle)).run before))).run (next, replay) =
      erasedServiceWork keep (erasedKnownReduction keep decode crypto) cfg.setup.source world stop direction position
        (erasedReadKem (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle) (slotView direction position before)
        (next, replay.1, receiveView keep replay.2) := by
  let work := (erasedReadKem (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle).run (slotView direction position before)
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work
    (nonlow_kem_queries cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle (slotView direction position before))
  have sourceView := read_kem_view cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge direction position handle before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
  exact viewed.trans compiled

theorem nonlow_kem_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (handle : Nat) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.kem handle)).run before))).run (next, replay) =
      erasedServiceWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg.setup.source world stop direction position
        (erasedReadKem (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle) (slotView direction position before)
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  let work := (erasedReadKem (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle).run (slotView direction position before)
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work
    (nonlow_kem_queries cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle (slotView direction position before))
  have sourceView := read_kem_view cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge direction position handle before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
  exact viewed.trans compiled

theorem nonlow_read_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.read transcript request)).run before))).run (next, replay) =
      erasedServiceWork keep (erasedKnownReduction keep decode crypto) cfg.setup.source world stop direction position
        (erasedReadWord (source := source) cfg.created cfg.credential target transcript request) (slotView direction position before)
        (next, replay.1, receiveView keep replay.2) := by
  let work := (erasedReadWord (source := source) cfg.created cfg.credential target transcript request).run (slotView direction position before)
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work
    (nonlow_read_queries cfg.created cfg.credential target transcript request (slotView direction position before))
  have sourceView := read_word_view cfg.created cfg.credential target transcript request direction position before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
  exact viewed.trans compiled

theorem nonlow_read_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.read transcript request)).run before))).run (next, replay) =
      erasedServiceWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg.setup.source world stop direction position
        (erasedReadWord (source := source) cfg.created cfg.credential target transcript request) (slotView direction position before)
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  let work := (erasedReadWord (source := source) cfg.created cfg.credential target transcript request).run (slotView direction position before)
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work
    (nonlow_read_queries cfg.created cfg.credential target transcript request (slotView direction position before))
  have sourceView := read_word_view cfg.created cfg.credential target transcript request direction position before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
  exact viewed.trans compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServiceWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServiceWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServiceWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retainedKnownQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_queries includes [
  OracleComp.allQueriesSatisfy_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_provider_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_cell_queries_retained]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.view_word_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.view_word_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_kem_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_kem_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_word_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_word_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
