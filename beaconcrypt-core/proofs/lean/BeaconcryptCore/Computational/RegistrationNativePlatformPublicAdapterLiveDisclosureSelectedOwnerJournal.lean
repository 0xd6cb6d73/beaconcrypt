-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner
/-! The complete mixed record owner carries the actual private attempted-writer journal. Raw receives retain the same driver and never add a writer frame. Sends retain exact empty-input refusal, opaque derivation, advanced kernel and optional source result, while selected nonce stopping remains an outer option. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
abbrev Base (P : Type) := StateT P (OracleComp Spec)
variable {P E Metadata : Type}

noncomputable def owner (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) :
    StateT Frames (Base P) (Option (RawCtxMixedOwner.SourceSpec.Range query × RawCtxChainOwner.State Kernel Metadata)) :=
  match query with
  | .inl plaintext => if plaintext.isEmpty then pure (some (none, before)) else fun past =>
      (fun reply => match reply with
        | none => (none, past)
        | some result => (some (result.2.1, { before with kernel := result.1 }), past ++ result.2.2)) <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send source.crypto reserve
          prior parent target nonce next before.kernel ⟨plaintext, before.expectedSender, sender, before.associatedData⟩
  | .inr raw => fun past => (fun reply => (reply, past)) <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner source reserve prior parent target nonce next
        sender read (.inr raw) before

noncomputable def operation (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec
      (StateT (RawCtxChainOwner.State Kernel Metadata) (OptionT (StateT Frames (Base P)))) :=
  fun query before => OptionT.mk (owner source reserve prior parent target nonce next sender read query before)

/-- Private frame tracking erases to the identical complete mixed-owner executable, including every rejected raw input and optional source writer refusal. -/
theorem erase (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) (past : Frames) :
    Prod.fst <$> (owner source reserve prior parent target nonce next sender read query before).run past =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner source reserve prior parent target nonce next
        sender read query before := by
  cases query with
  | inr raw =>
    simp only [owner, StateT.run, Functor.map_map]
    exact id_map _
  | inl plaintext =>
    by_cases empty : plaintext.isEmpty = true
    · simp only [owner, empty, ite_true, StateT.run_pure, map_pure,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner]
    · simp only [owner, empty, Bool.false_eq_true, ite_false, StateT.run, Functor.map_map,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner]
      rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.erase]
      simp only [Functor.map_map]
      congr 1
      funext reply
      cases reply <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.erase
