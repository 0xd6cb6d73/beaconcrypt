-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram
/-! The actual first-record writer consumes a returned CTX record without selected material or native chain bytes. Only private successful-response restoration reconstructs its opaque advanced kernel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending native)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response emptyKernel response nativeResponse)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)
variable {K : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem fromRecord_kernel
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (value : registration.ServerRecordAead) (kernel : ratchet.concrete.ConcreteRatchetKernel) (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead value kernel) record =
      RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.result kernel <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer value record := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases converted : RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none => simp only [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead, map_pure]; rfl
  | some pair =>
    exact RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromWrite writer
      ⟨value.state, ⟨value.pending.seal, pair.1, pair.2, RegistrationAuthenticationShared.digestArray record.commit⟩⟩ kernel

/-- All public post-seal fields are retained; the native kernel here is a fixed unread placeholder. -/
def post (value : Pending K) : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post :=
  ⟨value.state, emptyKernel, value.context, value.logical, value.sequence⟩

private def placeholder : ratchet.RatchetMaterial :=
  RawCtxFreshChainCut.concreteMaterial (RegistrationBoundKeySchedule.zero, List.Vector.replicate 12 0)

/-- The literal stateful writer returns the opaque advanced kernel on success without evaluating its material slot. -/
def program
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (record : CtxRomRecord) :
    m (RustM (core.result.Result (Response K) pqxdh.ServerState)) :=
  rust (response value.kernel) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer ((post value).pending placeholder) record

/-- Private kernel and consumed-material restoration recover every actual writer outcome and the complete shared poststate. -/
theorem program_source
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : PqxdhSecretInputKdf.RootOutput)
    (value : Pending K) (record : CtxRomRecord) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer (native interpret key value) record =
      rust (nativeResponse interpret) <$> program writer value record := by
  have material := RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post
    writer (native interpret key value) placeholder record
  change RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer
    (RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead ((post value).pending placeholder) (interpret value.kernel)) record =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer (native interpret key value) record at material
  rw [fromRecord_kernel] at material
  have mapped : rust (nativeResponse interpret) <$> program writer value record =
      RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.result (interpret value.kernel) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer ((post value).pending placeholder) record := by
    simp only [program, Functor.map_map]
    apply congrArg (fun f => f <$> RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer ((post value).pending placeholder) record)
    funext outcome
    exact RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.result_source interpret value.kernel outcome
  exact material.symm.trans mapped.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program excludes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native, BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromWrite]
