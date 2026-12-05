-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPublicationQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialPrivateSource

/-! The literal original private publication controller supplies its own complete signing/encoder AST. Its Rust/optional resume gates, opaque kernel, returned encoded bytes and full reached Word are retained. Concrete query source/preservation is internal; no caller method-source or AST certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E K : Type}

/-- The exact original private publication body emits only its actual signing and encoding queries. -/
def work (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    OracleComp Spec (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
    (fun query => Spec.query (.inl query)) (fun view => Spec.query (.inr view)) pending

/-- The actual private publication controller uses the unchanged concrete signing/encoder callbacks. -/
noncomputable def publish (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    ServiceM n source P KemSK (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
    (signing credential) (encodeResponse writer) pending

/-- Interpreting the internally fixed original AST retains its complete private-publication computation in any lawful callback monad. -/
theorem work_interpret {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl Spec m)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    simulateQ implementation (work pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
        (fun query => implementation (.inl query)) (fun view => implementation (.inr view)) pending := by
  unfold work RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
  rw [simulateQ_map, RegistrationNativePlatformServerPublication.program_interpret]
  simp only [simulateQ_spec_query]

/-- The actual private publication body internally supplies exactly its original callback AST. -/
theorem publish_fold (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    simulateQ (queries (n := n) (KemSK := KemSK) credential writer) (work pending) =
      publish (n := n) (KemSK := KemSK) credential writer pending := by
  simpa only [publish, queries] using
    (work_interpret (queries (n := n) (KemSK := KemSK) credential writer) pending)

private theorem native_work (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    simulateQ (nativeQueries (n := n) (KemSK := KemSK) credential writer) (work pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH
          (n := n) (P := P) (KemSK := KemSK) credential)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH
          (n := n) (source := source) (KemSK := KemSK) writer) pending := by
  simpa only [nativeQueries] using
    (work_interpret (nativeQueries (n := n) (KemSK := KemSK) credential writer) pending)

/-- The literal private publication body restores every original result and reached Word using only its local incoming prefix. -/
theorem publish_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((publish credential writer pending).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer) pending).run
            (projectState key ctx.2.cache before)) := by
  rw [← publish_fold, ← native_work]
  exact program_source real decode ctxCrypto key crypto world stop direction ordinal
    credential writer (work pending) before ctx held

/-- The actual private publication controller derives its full supported post-prefix from its own fixed original AST. -/
theorem publish_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((publish credential writer pending).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [← publish_fold] at supported
  exact program_prefix real decode ctxCrypto key crypto world stop direction ordinal
    credential writer (work pending) before ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.work_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.work_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_fold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encodeResponse]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.work_interpret includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformServerPublication.program_interpret,
  simulateQ_spec_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_fold,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.work_interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_source,
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv']

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_fold,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query]
