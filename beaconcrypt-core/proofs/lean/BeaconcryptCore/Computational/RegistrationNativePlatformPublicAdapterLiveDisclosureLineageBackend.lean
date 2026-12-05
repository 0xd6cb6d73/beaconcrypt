-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinarySourceJournal
import BeaconcryptCore.Computational.RawCtxChainInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformExtractedSdkOrdinaryDriver
/-! Private root/first/next handles execute the current dynamic source writer and shared primitive/cache backend. Both directions retain actual sequence/cache publication and every external platform state. The KDF equations are discharged for the current source backend, rather than required as whole-run premises. Root installation into the complete current adapter remains a separate source-stage obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend
open RawCtxSourceChainHandles RawCtxInterpretedOpening RawCtxChainInterpretation
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S X Y : Type}
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before
private theorem lift_apply {m : Type → Type} [Monad m] {S X : Type} (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (do let value ← work; pure (value, before)) := rfl
private theorem pure_apply {m : Type → Type} [Monad m] {S X : Type} (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl
variable {I KemSK Reader Response P E Atom Metadata A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
variable (roots : Atom → RatchetChain)
abbrev M (P : Type) := StateT RegistrationNativePlatformOrdinarySourceJournal.State (StateT P ProbComp)

noncomputable def native := RegistrationNativePlatformOrdinarySourceJournal.native setup codec reserve

noncomputable def sendNative : QueryImpl (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) (M P) :=
  (native setup codec reserve ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter

noncomputable def receiveNative : QueryImpl (RawCtxOwnerOracle.ReceiveSpec RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted) (M P) :=
  (native setup codec reserve ∘ₛ RawCtxMixedOwner.receiveAdapter) ∘ₛ RawCtxWholeOwner.adapter

noncomputable def sendLabels : QueryImpl (RawCtxChainSend.SendSpec (Chain Atom) (Chain Atom) (Chain Atom)
    RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) (M P)
  | .inl parent => (fun _ => (.next parent, parent)) <$>
      sendNative setup codec reserve (.inl (RawCtxChainSend.nativeRequest (chainOf setup.source roots parent)))
  | .inr pending => sendNative setup codec reserve (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxInterpretedSend.mapSeal (materialOf setup.source roots)
        (RawCtxChainSend.nativeSeal (chainOf setup.source roots) (chainOf setup.source roots) pending))))

noncomputable def receiveLabels : QueryImpl (RawCtxChainReceive.ReceiveSpec (Chain Atom) (Chain Atom) (Chain Atom)
    RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted) (M P)
  | .inl parent => (fun _ => (.next parent, parent)) <$>
      receiveNative setup codec reserve (.inl (RawCtxChainSend.nativeRequest (chainOf setup.source roots parent)))
  | .inr pending => receiveNative setup codec reserve (.inr (toNative
      (mapOpening (materialOf setup.source roots)
        (mapOpeningChains (chainOf setup.source roots) (chainOf setup.source roots) pending))))

/-- Any reached KDF reply from the actual dynamic backend is its same fixed-source response; counter and platform effects do not create a replacement response. -/
theorem kdf_reply (request : SymmetricRatchetKdfRequest)
    (before after : RegistrationNativePlatformOrdinarySourceJournal.State) (previous next : P)
    (reply : RatchetKdfResponse)
    (supported : ((reply, after), next) ∈ support
      (((native setup codec reserve (.inl request)).run before).run previous)) :
    reply = RawCtxSourceHkdf.response setup.source.crypto request := by
  simp only [native, RegistrationNativePlatformOrdinarySourceJournal.native,
    RegistrationNativePlatformOrdinaryLogged.logged, RegistrationNativePlatformOrdinaryWorld.primitives,
    PqxdhRecordLiftWorld.primitives, PqxdhDeploymentNative.primitives,
    RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter, QueryImpl.apply_compose,
    simulateQ_spec_query, RawCtxSharedPrimitive.nativeImpl, RawCtxSourceHkdf.kdfImpl,
    StateT.run] at supported
  simp only [map_apply, lift_apply, simulateQ_pure, pure_apply, pure_bind, map_pure,
    mem_support_pure_iff] at supported
  exact congrArg (fun result => result.1.1) supported

/-- The current backend returns its actual fixed-source complete KDF response, while retaining all counter/cache/platform effects. -/
theorem kdf (parent : Chain Atom) :
    RawCtxInterpretedReceive.decodeResponse <$>
      sendNative setup codec reserve (.inl (RawCtxChainSend.nativeRequest (chainOf setup.source roots parent))) =
    (fun reply => (chainOf setup.source roots reply.1, materialOf setup.source roots reply.2)) <$>
      sendLabels setup codec reserve roots (.inl parent) := by
  simp only [sendLabels, Functor.map_map, sendNative, QueryImpl.apply_compose,
    RawCtxSourceSend.adapter, RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter,
    RawCtxMixedOwner.sendLift, simulateQ_spec_query]
  funext before previous
  change (fun result => ((RawCtxInterpretedReceive.decodeResponse result.1.1, result.1.2), result.2)) <$>
      ((native setup codec reserve (.inl (RawCtxChainSend.nativeRequest (chainOf setup.source roots parent)))).run before).run previous =
    (fun result => (((chainOf setup.source roots (.next parent), materialOf setup.source roots parent), result.1.2), result.2)) <$>
      ((native setup codec reserve (.inl (RawCtxChainSend.nativeRequest (chainOf setup.source roots parent)))).run before).run previous
  simp only [native, RegistrationNativePlatformOrdinarySourceJournal.native,
    RegistrationNativePlatformOrdinaryLogged.logged, RegistrationNativePlatformOrdinaryWorld.primitives,
    PqxdhRecordLiftWorld.primitives, PqxdhDeploymentNative.primitives,
    RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter, QueryImpl.apply_compose,
    simulateQ_spec_query, RawCtxSharedPrimitive.nativeImpl, RawCtxSourceHkdf.kdfImpl,
    StateT.run]
  simp only [map_apply, lift_apply, simulateQ_pure, pure_apply, pure_bind, map_pure, source_step]

theorem send (entry : HandleKernel Atom) (context : RawCtxSourceSend.SealContext) :
    simulateQ (sendNative setup codec reserve) (RawCtxSourceSend.send (nativeKernel setup.source roots entry) context) =
    (fun result => (nativeKernel setup.source roots result.1, result.2)) <$>
      simulateQ (sendLabels setup codec reserve roots) (RawCtxChainSend.execute entry context) :=
  RawCtxChainRealization.send_native (chainOf setup.source roots) (chainOf setup.source roots)
    (materialOf setup.source roots) (sendLabels setup codec reserve roots) (sendNative setup codec reserve)
    (kdf setup codec reserve roots) (fun _ => rfl) entry context

theorem receive (entry : HandleKernel Atom) (sequence : U64) (context : RawCtxWholeOwner.OpenContext) :
    simulateQ (receiveNative setup codec reserve) (RawCtxOwnerOracle.receive (nativeKernel setup.source roots entry) sequence context) =
    (fun result => (nativeKernel setup.source roots result.1, result.2)) <$>
      simulateQ (receiveLabels setup codec reserve roots) (RawCtxChainReceive.execute entry sequence context) := by
  apply RawCtxChainRealization.receive_native (chainOf setup.source roots) (chainOf setup.source roots)
    (materialOf setup.source roots) (receiveLabels setup codec reserve roots) (receiveNative setup codec reserve)
    _ (fun _ => rfl) entry sequence context
  intro parent
  exact kdf setup codec reserve roots parent

noncomputable def calls : RawCtxChainOwner.Calls (HandleKernel Atom) (M P) where
  receive entry sequence context := simulateQ (receiveLabels setup codec reserve roots) (RawCtxChainReceive.execute entry sequence context)
  send entry context := simulateQ (sendLabels setup codec reserve roots) (RawCtxChainSend.execute entry context)

/-- Every actual mixed owner call retains its whole private handle kernel through optional errors, failed-send advancement, receive rollback and skipped-key publication. -/
theorem owner (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (selected : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State (HandleKernel Atom) Metadata) :
    simulateQ (native setup codec reserve)
      ((RawCtxMixedOwner.ownerImpl sender decode selected).run
        (RawCtxChainOwner.nativeState (nativeKernel setup.source roots) before)) =
    Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source roots)) <$>
      (RawCtxChainOwner.ownerImpl (calls setup codec reserve roots) sender decode selected).run before :=
  RawCtxChainOwner.owner_native (nativeKernel setup.source roots) (calls setup codec reserve roots)
    (native setup codec reserve) (receive setup codec reserve roots) (send setup codec reserve roots)
    sender decode selected before

/-- Arbitrary adaptive interleaved sends and raw receives retain the same actual dynamic writer, complete cache/backend/platform and current root/first/next handles. -/
theorem program (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec A)
    (before : RawCtxChainOwner.State (HandleKernel Atom) Metadata) :
    simulateQ (native setup codec reserve)
      ((simulateQ (RawCtxMixedOwner.ownerImpl sender decode) work).run
        (RawCtxChainOwner.nativeState (nativeKernel setup.source roots) before)) =
    Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source roots)) <$>
      (simulateQ (RawCtxChainOwner.ownerImpl (calls setup codec reserve roots) sender decode) work).run before := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  symm
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RawCtxChainOwner.ownerImpl (calls setup codec reserve roots) sender decode)
    ((native setup codec reserve).mapStateTBase (RawCtxMixedOwner.ownerImpl sender decode))
    (RawCtxChainOwner.nativeState (nativeKernel setup.source roots))
  intro query current
  exact (owner setup codec reserve roots sender decode query current).symm

/-- The literal current SDK send consumes the same rooted handle kernel; dynamic source AEAD/hash/write/refusal effects are retained jointly with its resulting shadow owner. -/
theorem sdk_send [primitives : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    [BeaconcryptCore.Refinement.FrameDispatchFallback.Operations]
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (failure : primitives.Error) (erased : commitment.CommitmentTranscript)
    (before : RawCtxChainOwner.State (HandleKernel Atom) Metadata)
    (plaintext : Slice U8) (sender : U64) (associated : Array U8 151#usize)
    (sameAD : before.associatedData = PqxdhRefinement.absBytes associated) :
    (RegistrationNativePlatformOrdinarySourceReceiptOwner.ownerResult
      (RawCtxChainOwner.nativeState (nativeKernel setup.source roots) before) ∘
      RegistrationNativePlatformOrdinarySourceReceipt.abstractOutput) <$>
      RegistrationNativePlatformExtractedSdkOrdinaryDriver.send setup codec reserve view failure erased
        (nativeKernel setup.source roots before.kernel)
        ⟨plaintext, .None, associated, before.expectedSender, sender, .Frame⟩ =
    .ok <$> (Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source roots)) <$>
      (RawCtxChainOwner.sendOwner (calls setup codec reserve roots) sender
        (TranscriptAuthParts.absSlice plaintext)).run before) := by
  refine (RegistrationNativePlatformExtractedSdkOrdinaryDriver.send_native setup codec reserve length view converted
    failure erased (RawCtxChainOwner.nativeState (nativeKernel setup.source roots) before) plaintext sender associated sameAD).trans ?_
  exact congrArg (fun work => RustM.ok <$> work)
    (owner setup codec reserve roots sender (fun _ => none) (.inl (TranscriptAuthParts.absSlice plaintext)) before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sdk_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sdk_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.kdf_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.kdf_reply
