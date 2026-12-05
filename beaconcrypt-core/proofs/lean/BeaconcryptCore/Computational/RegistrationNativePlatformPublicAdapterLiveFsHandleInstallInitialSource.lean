-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSuffixSource
/-! The original two-KDF controller is embedded in the complete Local/platform lens. The actual root-handle schedule restores the same reached first AEAD capability; a consumed-token witness supplies its root constructor from the existing invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

section InitialMap
variable {left right : Type → Type} [Monad left] [LawfulMonad left] [Monad right] [LawfulMonad right]
variable {F : ∀ {Value : Type}, left Value → right Value}
variable (hom : Cslib.IsMonadHom left right F)
include hom
omit [LawfulMonad left] [LawfulMonad right] in
private theorem ratchet_map (records : QueryImpl RegistrationRecordPrimitives.Spec left)
    (pending : registration.ServerInitialSeal) :
    F (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.ratchet records pending) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.ratchet (fun query => F (records query)) pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.ratchet
  cases requested : pending.request with
  | fail error | div => exact hom.map_pure _
  | ok request =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueWith]
      rw [hom.map_bind]
      apply bind_congr
      intro reply
      exact hom.map_pure _
omit [LawfulMonad left] [LawfulMonad right] in
private theorem initial_map (records : QueryImpl RegistrationRecordPrimitives.Spec left)
    (pending : registration.ServerInitialKdf) :
    F (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial records pending) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial (fun query => F (records query)) pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
  cases requested : pending.request with
  | fail error | div => exact hom.map_pure _
  | ok request =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueWith]
      rw [hom.map_bind]
      apply bind_congr
      intro reply
      cases outcome : pending.resume reply with
      | fail error | div => exact hom.map_pure _
      | ok value => cases value with
        | Err previous => exact hom.map_pure _
        | Ok next => exact ratchet_map hom records next
end InitialMap

private def initialFree (pending : registration.ServerInitialKdf) :
    OracleComp RegistrationRecordPrimitives.Spec
      (RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result registration.ServerRecordAead)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
    (fun query => RegistrationRecordPrimitives.Spec.query query) pending
private theorem initial_interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl RegistrationRecordPrimitives.Spec m) (pending : registration.ServerInitialKdf) :
    simulateQ impl (initialFree pending) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial impl pending := by
  unfold initialFree
  have compared := initial_map (simulateQ_isMonadHom impl)
    (fun query => RegistrationRecordPrimitives.Spec.query query) pending
  simpa only [simulateQ_spec_query] using compared

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- Both literal original KDF callbacks retain their replies, chronological markers and full reached Local/platform/Word state. -/
theorem initial_record_source (root : PqxdhSecretInputKdf.RootOutput)
    (pending : registration.ServerInitialKdf) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
        (recordCallbacksH setup codec) pending).run before) =
      (byteLocalWork (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
        (RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins setup codec) pending)).run
          (projW setup.source root before) := by
  have localHom : Cslib.IsMonadHom
      (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
      (StateT (StateB n source P KemSK) ProbComp) byteLocalWork :=
    .mk' local_work_pure local_work_bind
  rw [initial_map localHom]
  simp only [← byte_records_native]
  have compared := record_program_source setup codec root (initialFree pending) before
  simp only [initial_interpreted] at compared
  exact compared

/-- The internal actual root schedule restores the literal source first AEAD capability and complete byte Word poststate. -/
theorem server_schedule_byte_source (root : PqxdhSecretInputKdf.RootOutput)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK) (kind : rootReferenceKind (before.1.1.roots request.1)) :
    Prod.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root)))
      (projW setup.source root) <$> simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
        ((serverScheduleH setup.source request).run before) =
      (byteLocalWork (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
        (RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins setup codec)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native
          (sourceRoots setup.source root before.1.1) request.1 request.2))).run
            (projW setup.source root before) := by
  have compared := congrArg (fun work => Prod.map id (projW setup.source root) <$> work)
    (server_schedule_source setup codec root request before kind)
  simp only [Functor.map_map, Prod.map_def, id_eq] at compared
  exact compared.trans (initial_record_source setup codec root _ before)

/-- The root constructor needed by the source schedule follows from the actual one-use take and original reachable invariant. -/
theorem server_schedule_taken_byte_source (root : PqxdhSecretInputKdf.RootOutput) (token : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (taken : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token before.1.1.server).1 = some ready) :
    Prod.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root)))
      (projW setup.source root) <$> simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
        ((serverScheduleH setup.source (ready.reference, initial)).run before) =
      (byteLocalWork (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
        (RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins setup codec)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native
          (sourceRoots setup.source root before.1.1) ready.reference initial))).run
            (projW setup.source root before) :=
  server_schedule_byte_source setup codec root (ready.reference, initial) before
    (taken_root_known setup.hmac token before prior ready taken).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.initial_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.initial_record_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.server_schedule_byte_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.server_schedule_byte_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.server_schedule_taken_byte_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.server_schedule_taken_byte_source
