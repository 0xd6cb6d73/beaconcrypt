-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal
/-! The complete executable selected send is compared with the literal native send under the original deployment logger. Only native kernels are interpreted; actual attempted frames, optional formatting/refusal and the platform/shared-cache poststate are retained. The selected nonce stop remains explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalNative
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
variable {P E : Type}

/-- Before the separately charged selected nonce stop, the complete opaque send executes the original logged native source with the same whole kernel, attempted frames and dynamic platform/cache state. -/
theorem source (crypto : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : RawCtxSelectedMessageReveals.Kernel) (context : RawCtxSourceSend.SealContext)
    (decode : AdaptiveCtxReceive.RawDecoder) (previous : P) (before : SourceState)
    (clear : ¬ RawCtxSelectedSendCompiler.Stops prior parent target nonce next kernel context before) :
    (fun result => (result.1.1.map (fun value =>
      (RawCtxSelectedMessageReveals.nativeKernel key value.1, value.2.1, value.2.2)), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto.crypto key)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto.crypto reserve
          prior parent target nonce next kernel context).run previous)).run before =
      (fun result => (some (result.1.1.1, result.1.1.2, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native crypto reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged (simulateQ RawCtxMixedOwner.sendAdapter
            (simulateQ RawCtxSourceSend.adapter
              (RawCtxSourceSend.send (RawCtxSelectedMessageReveals.nativeKernel key kernel) context))))).run
          (previous, before.cache) := by
  have compiled := congrArg (fun work => (fun result =>
      (result.1.map (fun value =>
        (RawCtxSelectedMessageReveals.nativeKernel key value.1, value.2.1, value.2.2)), result.2)) <$> work)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.send_source crypto.crypto reserve
      prior parent key target nonce next kernel context decode previous before clear)
  simp only [Functor.map_map, Option.map_some] at compiled
  have actual := congrArg (fun work => (work.run []).run (previous, before.cache))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.native_send crypto reserve
      prior parent key target nonce next kernel context)
  rw [StateT.run_map, StateT.run_map] at actual
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.logged] at actual
  have mapped := congrArg (fun work => (fun result =>
      (some (result.1.1.1, result.1.1.2, result.1.2), result.2)) <$> work) actual
  simp only [Functor.map_map] at mapped
  exact compiled.trans mapped.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalNative.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalNative.source
