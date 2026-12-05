-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal
/-! Complete current source sends retain their actual attempted writer frames under the opaque-material compiler. The source endpoint executes the real dynamic sealing leaves and exact retained KDF reply. No successful formatting or caller simulation equation is required; the explicit selected-nonce stop is kept separate from source refusal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
variable {P E : Type}

noncomputable def original (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (_parent : Option Entry) (key _target : RootOutput) (_nonce : NonceOutput) (_next : RootOutput) :
    QueryImpl (SendServices RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT Frames (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp))
  | .inl address => pure (prior address)
  | .inr pending => Option.map (RawCtxSourceSend.encrypted
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input key pending)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source crypto reserve)
        (RawCtxSourceSeal.sealInput
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input key pending))

/-- The literal interpreted source driver reaches its same complete response-derived pending seal before the actual fallible writer and frame journal. -/
theorem original_cases (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    simulateQ (original crypto reserve prior parent key target nonce next)
      (RawCtxSelectedMessageDriver.send parent target nonce next kernel context) =
      match RawCtxInterpretedSend.normalBegin kernel context with
      | .exhausted entry _ => pure (entry, none)
      | .requested pending =>
          let ready := RawCtxInterpretedSend.ready pending
            (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)
          (fun reply => (ready.advanced, reply)) <$>
            original crypto reserve prior parent key target nonce next (.inr ready) := by
  simp only [RawCtxSelectedMessageDriver.send, ← QueryImpl.simulateQ_compose, RawCtxInterpretedSend.send]
  cases started : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => rfl
  | requested pending =>
    simp only [RawCtxInterpretedSend.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      QueryImpl.compose, sendCompiler, ← QueryImpl.simulateQ_compose]
    change (do
      let reply ← simulateQ (fun address => (pure (prior address) :
        StateT Frames (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp) FullOutput))
        (derive parent target nonce next pending.request)
      let sealed ← original crypto reserve prior parent key target nonce next
        (.inr (RawCtxInterpretedSend.ready pending reply))
      pure ((RawCtxInterpretedSend.ready pending reply).advanced, sealed)) = _
    rw [derive_evaluated]
    simp only [pure_bind, bind_pure_comp]
    rfl

/-- Before its explicitly charged nonce stop, the complete key-free send retains the literal logged dynamic source result, whole advanced kernel, all attempted frames and actual platform/cache poststate. -/
theorem send_source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (decode : AdaptiveCtxReceive.RawDecoder)
    (previous : P) (before : SourceState)
    (clear : ¬ RawCtxSelectedSendCompiler.Stops prior parent target nonce next kernel context before) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto reserve
          prior parent target nonce next kernel context).run previous)).run before =
      (fun result => (some (result.1.1.1, result.1.1.2, result.1.2), result.2)) <$>
        ((simulateQ (original crypto reserve prior parent key target nonce next)
          (RawCtxSelectedMessageDriver.send parent target nonce next kernel context)).run []).run
          (previous, before.cache) := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send, original_cases]
  cases started : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual =>
    simp only [StateT.run_pure, simulateQ_pure, map_pure]
  | requested pending =>
    let ready := RawCtxInterpretedSend.ready pending
      (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)
    have fresh : ∀ value, ready.material = .hidden value → ready.context.associatedData.length = 151 →
        value ∉ before.selected.1.usedNonces := by
      intro value hidden width used
      apply clear
      simpa only [RawCtxSelectedSendCompiler.Stops, started] using
        (show RawCtxSelectedSendCompiler.Repeated ready before from ⟨value, hidden, width, used⟩)
    have source := congrArg (fun work => (fun result =>
      (result.1.map (fun reply => (ready.advanced, reply.1, reply.2)), result.2)) <$> work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_source
        crypto key decode reserve ready previous before fresh)
    simp only [StateT.run_map, simulateQ_map, Functor.map_map, Option.map_some,
      original] at source ⊢
    exact source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.original_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.original_cases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalSource.send_source
