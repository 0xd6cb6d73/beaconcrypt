-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildInv

/-! Actual Build rejoins the returned local frontend over the freshly reached complete Word. The original current-only masks preserve local cache/counter facts and leave every historical receipt, provider and root-cache coordinate intact. Actual frontend preservation supplies its post-prefix internally, without a caller body or poststate certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The literal current-only Native mask retains every prefix fact at the same authoritative CTX state. -/
theorem mask_word_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx ((maskNative before.1.1, before.1.2), before.2) :=
  ⟨held.1, held.2.1,
    ⟨mask_record_local key before.1.1.server.world.world held.2.2.1.1, held.2.2.1.2⟩, held.2.2.2⟩

/-- Committing actual returned frontend fields preserves the complete reached World and all old receipt cuts. -/
theorem commit_frontend_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx (({before.1.1 with server := withFrontend before.1.1.server frontend}, before.1.2), before.2) := held

/-- Actual post-body masks and frontend commit preserve the reached full prefix, including every historical receipt. -/
theorem frontend_rejoin_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    let current := maskNative before.1.1
    let committed := {current with server := withFrontend current.server frontend}
    PrefixInv key ctx ((maskNative committed, before.1.2), before.2) :=
  mask_word_prefix key ctx
    (({maskNative before.1.1 with server := withFrontend (maskNative before.1.1).server frontend}, before.1.2), before.2)
    (commit_frontend_prefix key ctx frontend ((maskNative before.1.1, before.1.2), before.2)
      (mask_word_prefix key ctx before held))

/-- Complete source restoration commutes with the same actual mask/commit/mask sequence, retaining all provider, receipt and root-cache fields. -/
theorem frontend_rejoin_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) :
    projectState key cache
      (let current := maskNative before.1.1
       let committed := {current with server := withFrontend current.server frontend}
       ((maskNative committed, before.1.2), before.2)) =
      (let projected := projectState key cache before
       let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH projected.1.1
       let committed := {current with server := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH current.server frontend}
       ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH committed, projected.1.2), projected.2)) := rfl

/-- The actual complete REAL Build derives its post-prefix through the same frontend and fresh reached-state merge, without a caller body or poststate certificate. -/
theorem build_prefix
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (handle : Nat) (application : Option (Slice U8))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [Build.build_run] at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨body, bodySupported, continued⟩ := supported
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
  subst result
  exact frontend_rejoin_prefix key body.2 body.1.1.2 body.1.2
    (frontend_prefix crypto decode allocation credential reservePeer helper writer ctxCrypto key world stop direction ordinal
      handle application (frontendPart (maskNative before.1.1).server)
      ((maskNative before.1.1, before.1.2), before.2) ctx
      (mask_word_prefix key ctx before held) body bodySupported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.commit_frontend_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.commit_frontend_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.build_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.build_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.build_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_record_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.commit_frontend_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]
