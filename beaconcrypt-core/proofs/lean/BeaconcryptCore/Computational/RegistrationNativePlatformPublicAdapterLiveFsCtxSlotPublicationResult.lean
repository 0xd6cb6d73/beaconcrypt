-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPublication

/-! Publication carries the complete opaque advanced kernel without inspecting it. Pure result transport preserves every control/binding/encoded field and every Rust failure, and joins the actual initial private-source response map without an injective rendering, kernel equality or caller source condition. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E K L Encoded : Type}

/-- Map only the supplied opaque publication kernel and retain every original public result field. -/
def projectPublished (project : K → L)
    (value : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published L Encoded :=
  ⟨value.control, value.binding, project value.kernel, value.encoded⟩

private theorem unread_response (project : K → L)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse
      (fun _ : L => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)
      (Initial.projectResponse project pending) =
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse
      (fun _ : K => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) pending := rfl

/-- Arbitrary lawful publication callbacks carry a pure opaque-kernel map through all actual Rust/optional outcomes. -/
theorem program_project {m : Type → Type} [Monad m] [LawfulMonad m]
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (project : K → L) (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program sign encode
      (Initial.projectResponse project pending) =
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPublished project) <$>
        RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program sign encode pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
  rw [unread_response, Functor.map_map]
  apply congrArg (fun f => f <$> RegistrationNativePlatformServerPublication.program sign encode
    (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) pending))
  funext outcome
  cases outcome with
  | fail error | div => rfl
  | ok value => cases value <;> rfl

/-- The actual private publication body commutes with the pure opaque-kernel result map before interpretation. -/
theorem publish_project (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (project : K → L) (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    publish (n := n) (KemSK := KemSK) credential writer (Initial.projectResponse project pending) =
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPublished project) <$>
        publish (n := n) (KemSK := KemSK) credential writer pending :=
  program_project (signing credential) (encodeResponse writer) project pending

/-- The actual private-publication source retains an arbitrary complete source kernel projection and every original Word field. -/
theorem publish_project_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (project : K → L) (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result =>
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPublished project) result.1.1,
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((publish credential writer pending).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer)
          (Initial.projectResponse project pending)).run (projectState key ctx.2.cache before)) := by
  have full := publish_source real decode ctxCrypto key crypto world stop direction ordinal
    credential writer (Initial.projectResponse project pending) before ctx held
  rw [publish_project] at full
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map] using full

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.projectPublished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.projectPublished

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.projectPublished excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_project]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_project]
