-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog
/-! The complete current native record primitive backend retains its literal deployment frame logger while the same private response lookup is represented by opaque material. Journal transport is derived from the original injection and source leaf laws, rather than an assumed callback simulation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
variable {P E : Type}

noncomputable def native (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT Frames (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp)) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior).mapStateTBase
    PqxdhDeploymentNative.frameLog

/-- The journaled primitive interpreter is the original deployment logging wrapper at the same complete native backend state. -/
theorem logged {A : Type} (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior)
      (PqxdhDeploymentNative.logged work) = (simulateQ (native source reserve prior) work).run [] := by
  rw [PqxdhDeploymentNative.logged, QueryImpl.simulateQ_mapStateTBase_run]
  rfl

/-- The actual native KDF callback returns its complete private reply and leaves every prior writer frame unchanged. -/
theorem kdf (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (request : SymmetricRatchetKdfRequest) :
    native source reserve prior (.inl request) = pure (RawCtxFunctionalFamily.execute prior request) := by
  funext past
  change simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior)
    ((PqxdhDeploymentNative.frameLog (.inl request)).run past) = _
  simp only [PqxdhDeploymentNative.frameLog, StateT.run_lift]
  rfl

/-- Every exact actual native seal/hash/write leaf is the source's same dynamic journal; private KDF table changes cannot alter this suffix. -/
theorem sealing (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    native source reserve prior ∘ₛ RegistrationNativePlatformOrdinaryWorldSeal.inject =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source source.crypto reserve := by
  funext query past
  change (simulateQ (native source reserve prior) (RegistrationNativePlatformOrdinaryWorldSeal.inject query)).run past = _
  unfold native
  rw [← QueryImpl.simulateQ_mapStateTBase_run]
  have actual := congrArg (fun work => simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior) (work.run past))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSealFrameLog.query query)
  simp only [QueryImpl.apply_compose, QueryImpl.mapStateTBase, StateT.run_mk] at actual
  rw [actual, ← QueryImpl.simulateQ_compose,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.sealing]
  change ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source source.crypto reserve).mapStateTBase
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.frameLog query).run past = _
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_lift]
  rfl

noncomputable def sendService (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    QueryImpl (RawCtxSourceSend.SendSpec RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT Frames (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp))
  | .inl request => pure (RawCtxFunctionalFamily.execute prior request)
  | .inr pending => Option.map (RawCtxSourceSend.encrypted (RawCtxSourceSend.arguments pending)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source source.crypto reserve)
        (RawCtxSourceSeal.sealInput (RawCtxSourceSend.arguments pending))

/-- The whole original send adapter forwards the same full private response and actual logged source seal, before every optional source result. -/
theorem send (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    (native source reserve prior ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter =
      sendService source reserve prior := by
  funext selected
  cases selected with
  | inl request =>
    simp only [QueryImpl.apply_compose, RawCtxSourceSend.adapter, RawCtxMixedOwner.sendAdapter,
      RawCtxSourceSeal.nativeAdapter, RawCtxMixedOwner.sendLift, simulateQ_spec_query, sendService]
    exact kdf source reserve prior request
  | inr pending =>
    have inclusion : RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift =
        RegistrationNativePlatformOrdinaryWorldSeal.inject := by
      funext selected
      rcases selected with input | (bytes | frame)
      all_goals simp only [QueryImpl.apply_compose, RawCtxSourceSeal.sealLift, RawCtxMixedOwner.sendLift,
        RegistrationNativePlatformOrdinaryWorldSeal.inject, simulateQ_spec_query]
    simp only [QueryImpl.apply_compose, RawCtxSourceSend.adapter, bind_pure_comp, simulateQ_map,
      simulateQ_spec_query, RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter, sendService]
    rw [← QueryImpl.simulateQ_compose RawCtxMixedOwner.sendLift RawCtxSourceSeal.sealLift, inclusion,
      ← QueryImpl.simulateQ_compose, sealing]

/-- The opaque private derivation is the original full response under the actual journaled source backend, with no discarded writer state. -/
theorem derive_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (request : SymmetricRatchetKdfRequest) :
    (fun value : RatchetChain × RawCtxSelectedMessageKey.Slot => (value.1, RawCtxSelectedMessageKey.interpret key value.2)) <$>
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.original source.crypto reserve
          prior parent key target nonce next ∘ₛ sendCompiler parent target nonce next) (.inl request)) =
      pure (RawCtxInterpretedReceive.decodeResponse (RawCtxFunctionalFamily.execute
        (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)) request)) := by
  simp only [QueryImpl.compose, sendCompiler, ← QueryImpl.simulateQ_compose]
  change (fun value : RatchetChain × RawCtxSelectedMessageKey.Slot =>
    (value.1, RawCtxSelectedMessageKey.interpret key value.2)) <$>
      simulateQ (fun address => (pure (prior address) :
        StateT Frames (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp) FullOutput))
        (derive parent target nonce next request) = _
  rw [derive_evaluated, map_pure]
  cases parent <;> simp only [privateTable, RawCtxSelectedMessageKdf.step_exact, RawCtxSelectedMessageKdf.later_exact]

/-- The complete current native send, including every attempted writer frame, is the same opaque driver with actual source leaves and whole advanced kernel. -/
theorem native_send (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : RawCtxSelectedMessageReveals.Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (native source reserve (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
      (simulateQ RawCtxMixedOwner.sendAdapter
        (simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send (RawCtxSelectedMessageReveals.nativeKernel key kernel) context))) =
      (fun result => (RawCtxSelectedMessageReveals.nativeKernel key result.1, result.2)) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.original
          source.crypto reserve prior parent key target nonce next)
          (RawCtxSelectedMessageDriver.send parent target nonce next kernel context) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, send,
    RawCtxSelectedMessageDriver.send, ← QueryImpl.simulateQ_compose]
  apply RawCtxInterpretedSend.send_interpreted (RawCtxSelectedMessageKey.interpret key)
  · intro request
    exact (derive_source source reserve prior parent key target nonce next request).symm
  · intro pending
    exact (simulateQ_spec_query
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.original source.crypto reserve
        prior parent key target nonce next) (.inr pending)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.kdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.derive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.native_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeJournal.native_send
