-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend
/-! A complete opaque-material ordinary send retains every actual attempted writer frame, including source formatting or reservation refusal, together with the advanced kernel. The selected nonce stop remains the outer option. Derivation, sequence exhaustion, material alias priority and source admission are the existing actual driver operations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
variable {P E : Type}

noncomputable def send (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    StateT P (OracleComp Spec) (Option (Kernel × Option RawCtxSourceSend.Encrypted × Frames)) :=
  match RawCtxInterpretedSend.normalBegin kernel context with
  | .exhausted entry _ => pure (some (entry, none, []))
  | .requested pending =>
      let ready := RawCtxInterpretedSend.ready pending
        (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request)
      (fun reply => reply.map (fun result => (ready.advanced, result.1, result.2))) <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing crypto reserve ready

/-- Erasing the private attempted-frame list leaves the identical complete dynamic send executable, including all derivations, source refusals, sequence exhaustion and the selected nonce stop. -/
theorem erase (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    (fun reply => reply.map (fun result => (result.1, result.2.1))) <$>
      send crypto reserve prior parent target nonce next kernel context =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send crypto reserve
        prior parent target nonce next kernel context := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_cases]
  unfold send
  cases started : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => simp only [map_pure, Option.map_some]
  | requested pending =>
      simp only [Functor.map_map, Option.map_map, Function.comp_def]
      rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_erase]
      simp only [Functor.map_map, Option.map_map, Function.comp_def]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.erase
