-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal
/-! The complete current mixed owner consumes dynamic cell replies in both directions. Send exhaustion/empty input, raw parser/frame refusal, actual allocator/formatter effects, whole advanced kernels, stored metadata and attempted-frame journals are retained. The executable has no selected address/key/prior/future-test argument. This operational layer still needs actual initialized cell/source coupling and protected-test relevance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellOwner
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial (Spec derive)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend (Base other)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive (Cell)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
variable {P E Metadata : Type}

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT T m X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before
private theorem lift_apply {T X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : T) : (StateT.lift work : StateT T m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

noncomputable def ownerWith (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (cell : Cell)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) :
    StateT Frames (Base P) (Option (RawCtxMixedOwner.SourceSpec.Range query × RawCtxChainOwner.State Kernel Metadata)) :=
  match query with
  | .inl plaintext => if plaintext.isEmpty then pure (some (none, before)) else fun past =>
      (fun reply => match reply with
        | none => (none, past)
        | some result => (some (result.2.1, { before with kernel := result.1 }), past ++ result.2.2)) <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.sendWith crypto reserve
          (fun request => StateT.lift (cell request)) before.kernel ⟨plaintext, before.expectedSender, sender, before.associatedData⟩
  | .inr raw => fun past previous =>
      (fun reply => ((some reply, past), previous)) <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.rawWith cell read raw before

noncomputable def owner (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) := ownerWith crypto reserve derive sender read query before

noncomputable def operation (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (sender : U64) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec
      (StateT (RawCtxChainOwner.State Kernel Metadata) (OptionT (StateT Frames (Base P)))) :=
  fun query before => OptionT.mk (owner crypto reserve sender read query before)

/-- Fixed derivation internally recovers the literal complete current mixed-owner source/journal computation, with all real allocator/writer/P and raw publication branches intact. -/
theorem fixed (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) (past : Frames) (previous : P) :
    ((ownerWith source.crypto reserve
      (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) sender read query before).run past).run previous =
      simulateQ other (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source reserve
        prior parent target nonce next sender read query before).run past).run previous) := by
  cases query with
  | inr raw =>
    simp only [ownerWith, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner, StateT.run, map_apply,
      lift_apply, simulateQ_map, Functor.map_map]
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.raw_fixed]
    rfl
  | inl plaintext =>
    by_cases empty : plaintext.isEmpty = true
    · simp only [ownerWith, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner,
        empty, ite_true, StateT.run_pure, simulateQ_pure]
    · have lifted : (fun request : SymmetricRatchetKdfRequest =>
          (StateT.lift (pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request) :
            OracleComp Spec (RatchetChain × RawCtxSelectedMessageKey.Slot)) : Base P (RatchetChain × RawCtxSelectedMessageKey.Slot))) =
          (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) := by
        funext request previous
        rfl
      simp only [ownerWith, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner,
        empty, Bool.false_eq_true, ite_false, StateT.run, lifted]
      rw [map_apply, map_apply]
      rw [simulateQ_map]
      congr 1
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend.fixed source.crypto reserve prior parent target nonce next
        before.kernel ⟨plaintext, before.expectedSender, sender, before.associatedData⟩ previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellOwner.fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellOwner.fixed
