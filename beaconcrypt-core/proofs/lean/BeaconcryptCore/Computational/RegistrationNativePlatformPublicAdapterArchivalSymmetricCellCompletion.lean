-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal
/-! Actual current Server completion can consume the shared full76 cell service while all native signing, sealing, hashes, platform callbacks and source counters remain in their original monad. Production cells recover the exact original record factory and dynamic source build; random/selected interpretations remain separate comparison services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion
open PqxdhJointKdf PqxdhJointKdfGame
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationWorldAgreement (State)
variable {n : Nat} {I KemSK Auxiliary Reader Response : Type} {base : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def backend (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.Spec (StateT (State n Auxiliary) m)
  | .inl query => fun before => simulateQ coins
      ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.other setup codec query).run before)
  | .inr query => StateT.lift (cells query)

noncomputable def records (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) :
    QueryImpl RegistrationRecordPrimitives.Spec (StateT (State n Auxiliary) m) := fun query =>
  simulateQ (backend coins cells setup codec)
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.compile (.inl query))

private theorem production_leaf (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.Spec.Domain) (before : State n Auxiliary) :
    simulateQ coins ((RawCtxKdfRequestTable.directImpl setup.source
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.other setup codec) query).run before) =
      (backend coins (fun address => pure (productionStream setup.source.crypto address)) setup codec query).run before := by
  cases query with
  | inl query => rfl
  | inr query => simp only [RawCtxKdfRequestTable.directImpl, backend, StateT.run_pure, simulateQ_pure,
      StateT.run_lift, pure_bind]

/-- The cell-aware record factory specializes to the exact existing source record interpreter in any original effect monad, preserving all Local/native counters and platform effects. -/
theorem records_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response) :
    records (n := n) (Auxiliary := Auxiliary) coins (fun address => pure (productionStream setup.source.crypto address)) setup codec =
      RegistrationNativePlatformServerCompletion.records coins setup codec := by
  funext query before
  change (simulateQ (backend coins (fun address => pure (productionStream setup.source.crypto address)) setup codec)
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.compile (.inl query))).run before =
      simulateQ coins ((RegistrationWorldRecords.handler setup codec query).run before)
  have same := simulateQ_StateT_compose
    (RawCtxKdfRequestTable.directImpl setup.source (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.other setup codec)) coins
    (backend coins (fun address => pure (productionStream setup.source.crypto address)) setup codec)
    (production_leaf coins setup codec) (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.compile (.inl query)) before
  rw [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.query_source] at same
  exact same.symm

open BeaconcryptCore.Refinement
open RegistrationServerRootCompiler (Local)
variable {E : Type}

noncomputable def finishSource (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m) :
    RegistrationNativePlatformCompletionSdk.Completion n m (alloc.vec.Vec U8) := fun control pending =>
  RegistrationNativePlatformSourceCompletion.fromInitialSource (records coins cells setup codec)
    sealing hash (RegistrationNativePlatformSourceBuild.write helper)
    (RegistrationNativePlatformServerCompletion.outgoing coins sign)
    (RegistrationNativePlatformServerCompletion.capability coins)
    (RegistrationNativePlatformSourceBuild.encode writer) control pending

noncomputable def buildSource (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (handle : Nat) (application : Option (Slice U8)) :
    StateT (RegistrationServerFrontendCompiler.State n) m (RustM (Option (U64 × alloc.vec.Vec U8))) :=
  RegistrationNativePlatformCompletionSdk.build (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reserve)
    (RegistrationNativePlatformCompletionSdk.nativePresent coins)
    (finishSource coins cells setup codec sealing hash sign helper writer) handle application

/-- Complete actual Server completion keeps its literal signing, hashes, allocator/helper/writer and installation; production shared cells recover the original source body exactly. -/
theorem finish_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m) :
    finishSource coins (fun address => pure (productionStream setup.source.crypto address)) setup codec sealing hash sign helper writer =
      RegistrationNativePlatformSourceBuild.finishSource coins setup codec sealing hash sign helper writer := by
  unfold finishSource RegistrationNativePlatformSourceBuild.finishSource
  rw [records_source]

/-- The current native one-use Server build, with its actual pin, reservation, consumed token and all failure paths, is the production specialization of the shared-cell build. -/
theorem build_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (handle : Nat) (application : Option (Slice U8)) :
    buildSource coins (fun address => pure (productionStream setup.source.crypto address)) setup codec
      sealing hash reserve sign helper writer handle application =
      RegistrationNativePlatformSourceBuild.buildSource coins setup codec sealing hash reserve sign helper writer handle application := by
  unfold buildSource RegistrationNativePlatformSourceBuild.buildSource
  rw [finish_source]

variable [primitive : AdapterSealPrimitive.Operations]

noncomputable def build (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m) (erased : commitment.CommitmentTranscript)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (handle : Nat) (application : Option (Slice U8)) :=
  buildSource (n := n) coins cells setup codec
    (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
    (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) reserve sign helper writer handle application

/-- The full current source build, including its actual sealed-byte allocator, hash, native signing, dynamic writers and one-use install, is recovered from production cells without a supplied body correspondence. -/
theorem native_build_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m) (erased : commitment.CommitmentTranscript)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (handle : Nat) (application : Option (Slice U8)) :
    build (n := n) coins (fun address => pure (productionStream setup.source.crypto address)) setup codec
      view failure allocation erased reserve sign helper writer handle application =
      RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reserve sign helper writer handle application := by
  unfold build RegistrationNativePlatformSourceSeal.build
  rw [build_source]

section Interpret
open RegistrationNativePlatformInterpret (state)
variable {J : Type} {spec : OracleSpec J}

omit primitive in
private theorem backend_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.Spec.Domain) (before : State n Auxiliary) :
    simulateQ implementation ((backend coins cells setup codec query).run before) =
      (backend (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query))
        setup codec query).run before := by
  cases query with
  | inl query =>
    change simulateQ implementation (simulateQ coins _) = simulateQ (fun query => simulateQ implementation (coins query)) _
    rw [← QueryImpl.simulateQ_compose]
    rfl
  | inr query => simp only [backend, StateT.run_lift, bind_pure_comp, simulateQ_map]

omit primitive in
/-- Interpreting the cell-aware record factory keeps the same original native operations and threads the identical cell service through every Local state transition. -/
theorem records_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    state implementation (records (n := n) (Auxiliary := Auxiliary) coins cells setup codec query) =
      records (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query)) setup codec query := by
  funext before
  exact simulateQ_StateT_compose (backend coins cells setup codec) implementation
    (backend (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query)) setup codec)
    (backend_interpret implementation coins cells setup codec)
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.compile (.inl query)) before

omit primitive in
/-- The complete cell-aware source completion commutes with any actual interpreter, retaining the same signing, sealing/hash requests, writer effects, installation and cell continuation jointly. -/
theorem finishSource_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) (OracleComp spec)
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) (OracleComp spec) RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (OracleComp spec))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (OracleComp spec))
    (control : pqxdh.ServerState) (pending : registration.ServerInitialKdf) :
    state implementation (finishSource coins cells setup codec sealing hash sign helper writer control pending) =
      finishSource (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query)) setup codec
        (fun request => state implementation (sealing request)) (fun transcript => state implementation (hash transcript)) sign
        (fun query => simulateQ implementation (helper query)) (fun query => simulateQ implementation (writer query)) control pending := by
  unfold finishSource
  rw [RegistrationNativePlatformSourceCompletion.fromInitialSource_map
    (RegistrationNativePlatformBuildInterpret.state_hom implementation)]
  simp only [records_interpret, RegistrationNativePlatformServerCompletion.outgoing,
    RegistrationNativePlatformServerCompletion.capability, RegistrationNativePlatformBuildInterpret.local_native,
    RegistrationNativePlatformSourceBuild.write_interpret, RegistrationNativePlatformSourceBuild.encode_interpret]
  rfl

omit primitive in
private theorem lift_interpret {S Value : Type} (implementation : QueryImpl spec m) (work : OracleComp spec Value) :
    state implementation (StateT.lift work : StateT S (OracleComp spec) Value) =
      StateT.lift (simulateQ implementation work) := by
  funext before
  change simulateQ implementation ((StateT.lift work : StateT S (OracleComp spec) Value).run before) =
    (StateT.lift (simulateQ implementation work) : StateT S m Value).run before
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure]

omit primitive in
private theorem world_interpret {Value : Type} (implementation : QueryImpl spec m)
    (work : StateT (Local n) (OracleComp spec) Value) :
    state implementation (RegistrationNativePlatformServerSdk.world work) =
      RegistrationNativePlatformServerSdk.world (state implementation work) := by
  funext before
  simp only [state, RegistrationNativePlatformServerSdk.world, StateT.run, simulateQ_map]

omit primitive in
private theorem present_interpret (implementation : QueryImpl spec m) (coins : QueryImpl unifSpec (OracleComp spec))
    (keyId : U64) :
    state implementation (RegistrationNativePlatformCompletionSdk.nativePresent (n := n) coins keyId) =
      RegistrationNativePlatformCompletionSdk.nativePresent (fun query => simulateQ implementation (coins query)) keyId := by
  unfold RegistrationNativePlatformCompletionSdk.nativePresent
  rw [world_interpret]
  simp only [RegistrationNativePlatformServerCompletion.capability, RegistrationNativePlatformBuildInterpret.local_native]

omit primitive in
/-- The actual one-use source build commutes with interpretation of its cell and native services, including pin checks, token consumption, reserve failures and installation. -/
theorem buildSource_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl JointKdfRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) (OracleComp spec)
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) (OracleComp spec) RegistrationNativePlatformCommitment.HashReply)
    (reserve : OracleComp spec Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (OracleComp spec))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (OracleComp spec))
    (handle : Nat) (application : Option (Slice U8)) :
    state implementation (buildSource coins cells setup codec sealing hash reserve sign helper writer handle application) =
      buildSource (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query)) setup codec
        (fun request => state implementation (sealing request)) (fun transcript => state implementation (hash transcript))
        (simulateQ implementation reserve) sign (fun query => simulateQ implementation (helper query))
        (fun query => simulateQ implementation (writer query)) handle application := by
  unfold buildSource
  rw [RegistrationNativePlatformCompletionSdk.build_interpret]
  simp only [RegistrationNativePlatformCompletionSdk.nativeAdHash, RegistrationNativePlatformBuildInterpret.sdk_adHash,
    RegistrationNativePlatformSourceBuild.pin_interpret, lift_interpret, present_interpret, finishSource_interpret]

end Interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.native_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.native_build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.finishSource_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.finishSource_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.buildSource_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.buildSource_interpret

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion
