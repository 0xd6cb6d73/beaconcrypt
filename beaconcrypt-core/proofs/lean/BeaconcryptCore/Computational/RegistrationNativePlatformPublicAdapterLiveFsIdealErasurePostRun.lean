-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePostReply

/-! The actual post-opening continuation is composed on the SAME supported opening result, owner list and full reached interpreter state. The original owner-list preservation supplies the continuation lookup internally, while its entering saved address is supplied later by actual preparation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Product mapping is the same explicit full-result function, without a coordinate reassociation. -/
theorem finish_prod_map_eta {A B E F : Type} (left : A → E) (right : B → F) :
    Prod.map left right = (fun result => (left result.1, right result.2)) := by
  funext result
  cases result
  rfl

/-- An actually interpreted initial opening retains its detached owner list on the SAME supported full result. -/
theorem initial_opening_handler_owners {S : Type} (handler : QueryImpl ServiceSpec (StateT S ProbComp))
    (replay : S) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (result : (((FinishOpened × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) × S)
    (supported : result ∈ support ((simulateQ handler
      ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before)).run replay)) :
    result.1.1.1.2 = owners := by
  have actual : result.1 ∈ support ((simulateQ handler
      ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before)).run' replay) := by
    change result.1 ∈ support (Prod.fst <$> _)
    rw [support_map]
    exact Set.mem_image_of_mem Prod.fst supported
  exact initial_opening_owners kdf ready owners environment before result.1
    (support_simulateQ_run'_subset handler _ replay actual)

/-- Apply the exact original after-opening returned data to one projected opening result. -/
noncomputable def finishOpeningPost (direction : Direction) (position index owner : Nat)
    (result : (((RustM (core.result.Result
      (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat)) pqxdh.BeaconAborted)) ×
      List (OwnerViewType n source P)) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK)) :=
  controlAfterOpeningData (source := source) direction position index owner
    result.1.1.1 result.1.1.2 result.1.2 result.2

/-- One actual post opening sample supplies its own reached owners and state to installation; no independently paired witness is used. -/
theorem post_some_physical_handler {S : Type} (handler : QueryImpl ServiceSpec (StateT S ProbComp))
    (replay : S) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (direction : Direction) (position index : Nat) (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    Prod.map (projectFinishPhysical direction position saved.worldOwner) id <$>
      (simulateQ handler ((((post kdf index saved (.ok (some ready))).run owners).run environment).run before)).run replay =
      (fun result => (finishOpeningPost (source := source) direction position index saved.worldOwner
        (projectInitialLocals direction position result.1), result.2)) <$>
        (simulateQ handler ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before)).run replay := by
  simp only [post, StateT.run_bind, simulateQ_bind, map_bind]
  rw [← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro result supported
  have unchanged := initial_opening_handler_owners handler replay kdf ready owners environment before result supported
  have present : result.1.1.1.2[index]? = some current := by
    rw [unchanged]
    exact found
  simpa only [finishOpeningPost, projectInitialLocals, finish_prod_map_eta] using
    after_opening_physical_handler handler result.2 direction position index saved current result.1.1.1.2
      present address result.1.1.1.1 result.1.1.2 result.1.2

/-- Canonical actual present-ready post runs the original initial opening once, then its exact reached control data. -/
noncomputable def erasedInitialPostSome {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position index owner : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  finishOpeningPost (source := source) direction position index owner <$>
    erasedInitialOpening (source := source) keep kdf world direction position ready owners environment before

/-- The actual present-ready post retains one SAME initial opening and full reached random result. -/
theorem post_some_compiled_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishPhysical direction position saved.worldOwner) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((post kdf index saved (.ok (some ready))).run owners).run environment).run before))).run (next, replay) =
      (simulateQ (erasedKnownReduction keep decode crypto)
        (erasedInitialPostSome (source := source) keep kdf world direction position index saved.worldOwner ready
          (projectedOwners direction position before.2.1.1 owners) environment
          (before.1, slotView direction position before.2))).run (next, (replay.1, receiveView keep replay.2)) := by
  have actual := post_some_physical_handler
    ((randomKnownReduction decode crypto) ∘ₛ (evaluateCells kdf world stop direction position))
    (next, replay) kdf direction position index saved current ready owners found address environment before
  simp only [QueryImpl.simulateQ_compose] at actual
  have reached := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$> work) actual
  have opening := initial_opening_compiled_view keep decode crypto kdf world stop direction position fits
    ready owners environment before next replay
  have mapped := congrArg (fun work => Prod.map (finishOpeningPost (source := source) direction position index saved.worldOwner) id <$> work) opening
  calc
    _ = (fun result => (finishOpeningPost (source := source) direction position index saved.worldOwner
        (projectInitialLocals direction position result.1), (Prod.map id (Prod.map id (receiveView keep))) result.2)) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before))).run (next, replay) := by
      simpa only [Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using reached
    _ = _ := by
      simpa only [erasedInitialPostSome, simulateQ_map, StateT.run_map, Functor.map_map,
        finish_prod_map_eta, Function.comp_def, id_eq] using mapped

/-- The actual present-ready post retains one SAME initial opening and full reached random class-stamped result. -/
theorem post_some_compiled_stamped_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishPhysical direction position saved.worldOwner) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((post kdf index saved (.ok (some ready))).run owners).run environment).run before))).run (next, replay) =
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (erasedInitialPostSome (source := source) keep kdf world direction position index saved.worldOwner ready
          (projectedOwners direction position before.2.1.1 owners) environment
          (before.1, slotView direction position before.2))).run (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have actual := post_some_physical_handler
    ((stampedKnownReduction stamp decode crypto) ∘ₛ (evaluateCells kdf world stop direction position))
    (next, replay) kdf direction position index saved current ready owners found address environment before
  simp only [QueryImpl.simulateQ_compose] at actual
  have reached := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$> work) actual
  have opening := initial_opening_compiled_stamped_view keep stamp respects decode crypto kdf world stop direction position fits
    ready owners environment before next replay
  have mapped := congrArg (fun work => Prod.map (finishOpeningPost (source := source) direction position index saved.worldOwner) id <$> work) opening
  calc
    _ = (fun result => (finishOpeningPost (source := source) direction position index saved.worldOwner
        (projectInitialLocals direction position result.1), (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) result.2)) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before))).run (next, replay) := by
      simpa only [Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using reached
    _ = _ := by
      simpa only [erasedInitialPostSome, simulateQ_map, StateT.run_map, Functor.map_map,
        finish_prod_map_eta, Function.comp_def, id_eq] using mapped

/-- The entire canonical post retains every original absent-ready/Rust branch before the same actual present-ready opening. -/
noncomputable def erasedInitialPost {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position index owner : Nat)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (((RustM (Option (Pqxdh.Bytes ⊕ Nat)) × List (OwnerViewType n source P)) × Env) ×
        (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK)) :=
  match ready with
  | .fail error => pure (controlRejectedData (source := source) owner (.fail error : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before)
  | .div => pure (controlRejectedData (source := source) owner (.div : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before)
  | .ok none => pure (controlRejectedData (source := source) owner (.ok none : RustM (Option (Pqxdh.Bytes ⊕ Nat))) owners environment before)
  | .ok (some value) => erasedInitialPostSome (source := source) keep kdf world direction position index owner value owners environment before

/-- The ENTIRE actual post keeps all ready outcomes and SAME reached random full result; local entering address is later supplied by actual preparation. -/
theorem post_compiled_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectFinishPhysical direction position saved.worldOwner) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((post kdf index saved ready).run owners).run environment).run before))).run (next, replay) =
      (simulateQ (erasedKnownReduction keep decode crypto)
        (erasedInitialPost (source := source) keep kdf world direction position index saved.worldOwner ready
          (projectedOwners direction position before.2.1.1 owners) environment
          (before.1, slotView direction position before.2))).run (next, (replay.1, receiveView keep replay.2)) := by
  have rejected (opened : FinishOpened) := after_opening_physical_handler
    ((randomKnownReduction decode crypto) ∘ₛ (evaluateCells kdf world stop direction position))
    (next, replay) direction position index saved current owners found address opened environment before
  cases ready with
  | fail error =>
    have mapped := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$> work) (rejected (.fail error))
    simpa only [QueryImpl.simulateQ_compose, post, afterOpening, erasedInitialPost, controlAfterOpeningData, openingInstallView,
      simulateQ_pure, StateT.run_pure, map_pure, Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped
  | div =>
    have mapped := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$> work) (rejected .div)
    simpa only [QueryImpl.simulateQ_compose, post, afterOpening, erasedInitialPost, controlAfterOpeningData, openingInstallView,
      simulateQ_pure, StateT.run_pure, map_pure, Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped
  | ok result => cases result with
    | none =>
      have mapped := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$> work) (rejected (.ok (.Err ⟨0#u64⟩)))
      simpa only [QueryImpl.simulateQ_compose, post, afterOpening, erasedInitialPost, controlAfterOpeningData, openingInstallView,
        simulateQ_pure, StateT.run_pure, map_pure, Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped
    | some value =>
      exact post_some_compiled_view keep decode crypto kdf world stop direction position index fits
        saved current value owners found address environment before next replay

/-- The ENTIRE actual post keeps all ready outcomes and SAME reached random class-stamped full result; local entering address is later supplied by actual preparation. -/
theorem post_compiled_stamped_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position index : Nat) (fits : Fits keep direction position)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectFinishPhysical direction position saved.worldOwner) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((post kdf index saved ready).run owners).run environment).run before))).run (next, replay) =
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (erasedInitialPost (source := source) keep kdf world direction position index saved.worldOwner ready
          (projectedOwners direction position before.2.1.1 owners) environment
          (before.1, slotView direction position before.2))).run (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have rejected (opened : FinishOpened) := after_opening_physical_handler
    ((stampedKnownReduction stamp decode crypto) ∘ₛ (evaluateCells kdf world stop direction position))
    (next, replay) direction position index saved current owners found address opened environment before
  cases ready with
  | fail error =>
    have mapped := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$> work) (rejected (.fail error))
    simpa only [QueryImpl.simulateQ_compose, post, afterOpening, erasedInitialPost, controlAfterOpeningData, openingInstallView,
      simulateQ_pure, StateT.run_pure, map_pure, Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped
  | div =>
    have mapped := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$> work) (rejected .div)
    simpa only [QueryImpl.simulateQ_compose, post, afterOpening, erasedInitialPost, controlAfterOpeningData, openingInstallView,
      simulateQ_pure, StateT.run_pure, map_pure, Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped
  | ok result => cases result with
    | none =>
      have mapped := congrArg (fun work => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$> work) (rejected (.ok (.Err ⟨0#u64⟩)))
      simpa only [QueryImpl.simulateQ_compose, post, afterOpening, erasedInitialPost, controlAfterOpeningData, openingInstallView,
        simulateQ_pure, StateT.run_pure, map_pure, Functor.map_map, finish_prod_map_eta, Function.comp_def, id_eq] using mapped
    | some value =>
      exact post_some_compiled_stamped_view keep stamp respects decode crypto kdf world stop direction position index fits
        saved current value owners found address environment before next replay

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prod_map_eta' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prod_map_eta

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_handler_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_handler_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishOpeningPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishOpeningPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_physical_handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_physical_handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialPostSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialPostSome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_compiled_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_compiled_stamped_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_stamped_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_physical_handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_handler_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_handler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_compiled_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_compiled_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.post_some_compiled_stamped_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_stamped_view]
