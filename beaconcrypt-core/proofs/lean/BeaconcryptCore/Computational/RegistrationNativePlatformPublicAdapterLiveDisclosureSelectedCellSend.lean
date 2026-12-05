-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal
/-! The actual opaque-material send prelude now consumes a dynamic cell-derived reply, rather than receiving a selected address/prior/next/nonce tuple as executable parameters. It retains exact source exhaustion, actual allocator/format refusal, complete advanced kernel and attempted-frame journal. This does not yet choose a protected test, couple hidden table distributions or discharge stopping/alias events. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial (Spec derive)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
abbrev Base (P : Type) := StateT P (OracleComp Spec)
variable {P E : Type}

noncomputable def other : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp Spec) := fun query => Spec.query (.inr query)

noncomputable def sealing (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext) :
    Base P (Option (Option RawCtxSourceSend.Encrypted × Frames)) := fun previous =>
  simulateQ other ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing crypto reserve pending).run previous)

noncomputable def sendWith (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (cell : SymmetricRatchetKdfRequest → Base P (RatchetChain × RawCtxSelectedMessageKey.Slot))
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    Base P (Option (Kernel × Option RawCtxSourceSend.Encrypted × Frames)) :=
  match RawCtxInterpretedSend.normalBegin kernel context with
  | .exhausted entry _ => pure (some (entry, none, []))
  | .requested pending => do
      let reply ← cell pending.request
      let ready := RawCtxInterpretedSend.ready pending reply
      (fun result => result.map (fun actual => (ready.advanced, actual.1, actual.2))) <$>
        sealing crypto reserve ready

noncomputable def send (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    Base P (Option (Kernel × Option RawCtxSourceSend.Encrypted × Frames)) :=
  sendWith crypto reserve (fun request => StateT.lift (derive request)) kernel context

/-- Source exhaustion makes no cell or sealing/allocator call and retains the actual prior kernel. -/
theorem exhausted (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kernel entry : Kernel) (context : RawCtxSourceSend.SealContext) (saved : RawCtxSourceSend.SealContext)
    (began : RawCtxInterpretedSend.normalBegin kernel context = .exhausted entry saved) :
    send crypto reserve kernel context = pure (some (entry, none, [])) := by
  simp only [send, sendWith, began]

/-- The complete actual send asks its ordinary cell at the reached literal source request, then seals the same advanced source capability and retains every attempted frame. -/
theorem requested (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext)
    (pending : RawCtxInterpretedSend.Kdf RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (began : RawCtxInterpretedSend.normalBegin kernel context = .requested pending) :
    send crypto reserve kernel context = (do
      let reply ← StateT.lift (derive pending.request)
      let ready := RawCtxInterpretedSend.ready pending reply
      (fun result => result.map (fun actual => (ready.advanced, actual.1, actual.2))) <$>
        sealing crypto reserve ready) := by
  simp only [send, sendWith, began]

/-- Fixed earlier derivation specializes internally to the literal previous complete current-source send, with the SAME actual dynamic writer/allocator/P and journal. No caller callback simulation is assumed. -/
theorem fixed (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (previous : P) :
    (sendWith crypto reserve
      (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) kernel context).run previous =
      simulateQ other ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto reserve
        prior parent target nonce next kernel context).run previous) := by
  unfold sendWith RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send
  cases began : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry saved => simp only [StateT.run_pure, simulateQ_pure]
  | requested pending =>
    simp only [pure_bind, StateT.run_map, simulateQ_map]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.exhausted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.requested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.requested

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.fixed
