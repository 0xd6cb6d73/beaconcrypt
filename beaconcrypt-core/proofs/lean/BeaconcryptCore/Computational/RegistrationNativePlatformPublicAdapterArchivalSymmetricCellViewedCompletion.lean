-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild
/-! The literal initial/typed KDF request constructor supplies its view tag before the SAME full76 address lookup. Actual source completion, one-use build, dynamic allocators/writers and every native/platform effect remain unchanged after forgetting only that tag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion
open PqxdhJointKdf PqxdhJointKdfGame
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationWorldAgreement (State)
variable {n : Nat} {I KemSK Auxiliary Reader Response : Type} {base : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable (View Request)
abbrev ViewedRO := Request →ₒ PqxdhFullSecretInputKdf.FullOutput

def viewOf : RegistrationRecordPrimitives.Spec.Domain → View
  | .initialKdf _ => .initial64
  | _ => .typed76

noncomputable def records (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) :
    QueryImpl RegistrationRecordPrimitives.Spec (StateT (State n Auxiliary) m) := fun query =>
  RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records coins
    (fun address => cells ⟨viewOf query, address⟩) setup codec query

omit [LawfulMonad m] in
/-- Forgetting the public operation-kind view recovers the SAME complete counter-bearing record factory; all views still use one literal-address cell. -/
theorem records_forget (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) :
    records (n := n) (Auxiliary := Auxiliary) coins (fun request => cells request.address) setup codec =
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records coins cells setup codec := by
  rfl

/-- Production viewed cells recover the exact original record factory, including original native and request counters. -/
theorem records_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response) :
    records (n := n) (Auxiliary := Auxiliary) coins (fun request => pure (productionStream setup.source.crypto request.address)) setup codec =
      RegistrationNativePlatformServerCompletion.records coins setup codec := by
  exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records_source coins setup codec

omit [LawfulMonad m] in
/-- The actual initializer constructor tags its lookup as initial64 before projecting the SAME full76 response. -/
theorem records_initial (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (request : ratchet.InitialRatchetKdfRequest) :
    records (n := n) (Auxiliary := Auxiliary) coins cells setup codec (.initialKdf request) =
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records coins
        (fun address => cells ⟨.initial64, address⟩) setup codec (.initialKdf request) := rfl

omit [LawfulMonad m] in
/-- The actual typed ratchet constructor tags its lookup as typed76, independently of its raw address or any future protected event. -/
theorem records_ratchet (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (request : ratchet.SymmetricRatchetKdfRequest) :
    records (n := n) (Auxiliary := Auxiliary) coins cells setup codec (.ratchetKdf request) =
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records coins
        (fun address => cells ⟨.typed76, address⟩) setup codec (.ratchetKdf request) := rfl

open BeaconcryptCore.Refinement
open RegistrationServerRootCompiler (Local)
variable {E : Type}

noncomputable def finishSource (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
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

noncomputable def buildSource (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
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
    finishSource coins (fun request => pure (productionStream setup.source.crypto request.address)) setup codec sealing hash sign helper writer =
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
    buildSource coins (fun request => pure (productionStream setup.source.crypto request.address)) setup codec
      sealing hash reserve sign helper writer handle application =
      RegistrationNativePlatformSourceBuild.buildSource coins setup codec sealing hash reserve sign helper writer handle application := by
  unfold buildSource RegistrationNativePlatformSourceBuild.buildSource
  rw [finish_source]

variable [primitive : AdapterSealPrimitive.Operations]

noncomputable def build (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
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
    build (n := n) coins (fun request => pure (productionStream setup.source.crypto request.address)) setup codec
      view failure allocation erased reserve sign helper writer handle application =
      RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reserve sign helper writer handle application := by
  unfold build RegistrationNativePlatformSourceSeal.build
  rw [build_source]

section Interpret
open RegistrationNativePlatformInterpret (state)
variable {J : Type} {spec : OracleSpec J}

omit primitive in
/-- Interpreting the literal viewed record factory retains its constructor-derived tag and SAME source cell continuation. -/
theorem records_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl ViewedRO (OracleComp spec))
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    state implementation (records (n := n) (Auxiliary := Auxiliary) coins cells setup codec query) =
      records (fun query => simulateQ implementation (coins query)) (fun query => simulateQ implementation (cells query)) setup codec query := by
  exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records_interpret implementation coins
    (fun address => cells ⟨viewOf query, address⟩) setup codec query

omit primitive in
/-- The complete cell-aware source completion commutes with any actual interpreter, retaining the same signing, sealing/hash requests, writer effects, installation and cell continuation jointly. -/
theorem finishSource_interpret (implementation : QueryImpl spec m)
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl ViewedRO (OracleComp spec))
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
    (coins : QueryImpl unifSpec (OracleComp spec)) (cells : QueryImpl ViewedRO (OracleComp spec))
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

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_ratchet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_ratchet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.native_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.native_build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.finishSource_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.finishSource_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.buildSource_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.buildSource_interpret

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion
