-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion
/-! The private reference interpreter uses the same full76 cell service for both initial64 and typed76 callbacks. The executable suffix has no root map or concrete kernel interpretation. Original source production is exact, while random-table cost, causal selection and cross-view aliases remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells
open BeaconcryptCore.Refinement
open PqxdhJointKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion (ViewedRO)
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationServerRootCompiler (Local)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
variable {n : Nat} {I KemSK E Reader Response K : Type} {base : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def source (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (roots : Roots) (represent : Kernel → K) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Spec K) (StateT (Local n) m) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.source
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records coins cells setup codec) roots represent

noncomputable def finish
    (schedule : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Spec K) (StateT (Local n) m))
    (coins : QueryImpl unifSpec m)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → StateT (Local n) m Bool) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service (StateT (Local n) m) (alloc.vec.Vec U8) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program schedule sealing hash
    (RegistrationNativePlatformSourceBuild.write helper)
    (RegistrationNativePlatformServerCompletion.outgoing coins sign)
    (RegistrationNativePlatformSourceBuild.encode writer) install

/-- Both reference KDF calls use the same cell interpreter as the complete current source completion, and all dynamic suffix effects are retained. -/
theorem finish_source
    (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (roots : Roots) (target : ratchet.RatchetChain)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.finishSource
      coins cells setup codec sealing hash sign helper writer control
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial) =
      finish (source coins cells setup codec roots (RawCtxSelectedChain.rebase target)) coins sealing hash sign helper writer
        (fun keyId binding kernel => RegistrationNativePlatformServerCompletion.capability coins
          (.installServer keyId binding (.known (RawCtxSelectedChain.nativeKernel target kernel))))
        control reference initial :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.selected_source _ sealing hash _ _ _ _ roots target control reference initial

noncomputable def build
    (schedule : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Spec K) (StateT (Local n) m))
    (coins : QueryImpl unifSpec m)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → StateT (Local n) m Bool)
    (handle : Nat) (application : Option (Slice U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash coins)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin coins)
    (StateT.lift reserve)
    (fun keyId => RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId))
    (finish schedule coins sealing hash sign helper writer install) handle application

/-- The complete one-use Build uses the same viewed cell service and exact pin, reserve, writer and source Local poststate; roots remain private to restoration and the schedule provider. -/
theorem build_source
    (coins : QueryImpl unifSpec m) (cells : QueryImpl ViewedRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (roots : Roots) (target : ratchet.RatchetChain)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (nativeWorld : Local n) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.output roots <$>
      ((build (source coins cells setup codec roots (RawCtxSelectedChain.rebase target)) coins sealing hash reserve sign helper writer
        (fun keyId binding kernel => RegistrationNativePlatformServerCompletion.capability coins
          (.installServer keyId binding (.known (RawCtxSelectedChain.nativeKernel target kernel))))
        handle application).run front).run nativeWorld =
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.buildSource
        coins cells setup codec sealing hash reserve sign helper writer handle application).run
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore roots front nativeWorld) := by
  have finished : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service roots
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.finishSource
        coins cells setup codec sealing hash sign helper writer) =
      finish (source coins cells setup codec roots (RawCtxSelectedChain.rebase target)) coins sealing hash sign helper writer
        (fun keyId binding kernel => RegistrationNativePlatformServerCompletion.capability coins
          (.installServer keyId binding (.known (RawCtxSelectedChain.nativeKernel target kernel)))) := by
    funext control reference initial
    exact finish_source coins cells setup codec sealing hash sign helper writer roots target control reference initial
  unfold build
  rw [← finished]
  exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.build_source
    coins roots reserve _ handle application front nativeWorld

omit [LawfulMonad m] in
/-- Erasing only the operation-kind tag uses one literal-address cell provider, without a second table or a cache reset. -/
theorem source_forget (coins : QueryImpl unifSpec m) (cells : QueryImpl JointKdfRO m)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (roots : Roots) (represent : Kernel → K) :
    source (n := n) coins (fun request => cells request.address) setup codec roots represent =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.source
        (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellCompletion.records coins cells setup codec) roots represent := by
  unfold source
  rw [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.records_forget]

variable [primitive : AdapterSealPrimitive.Operations]

/-- Production cells recover the entire literal source Build, including its actual sealed-byte allocation, shared hash, one-use admission and source Local/platform effects. -/
theorem native_build_source
    (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m) (erased : commitment.CommitmentTranscript)
    (reserve : m Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (roots : Roots) (target : ratchet.RatchetChain)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (nativeWorld : Local n) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.output roots <$>
      ((build (source coins (fun request => pure (productionStream setup.source.crypto request.address)) setup codec roots
          (RawCtxSelectedChain.rebase target)) coins
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) reserve sign helper writer
        (fun keyId binding kernel => RegistrationNativePlatformServerCompletion.capability coins
          (.installServer keyId binding (.known (RawCtxSelectedChain.nativeKernel target kernel))))
        handle application).run front).run nativeWorld =
      (RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reserve sign helper writer handle application).run
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore roots front nativeWorld) := by
  have same := build_source coins (fun request => pure (productionStream setup.source.crypto request.address)) setup codec
    (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
    (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) reserve sign helper writer
    roots target handle application front nativeWorld
  rw [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion.build_source] at same
  exact same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.source_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.source_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.native_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCells.native_build_source
