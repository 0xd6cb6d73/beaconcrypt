-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend
import BeaconcryptCore.Computational.RawCtxSelectedReceiveCompiler
/-! The complete current opaque receive now forwards dynamic ordinary-cell derivations and the literal existing selected/known opening service. Cached/skipped/future receive control, prepared raw context, optional plaintext and full owner publication remain unchanged. No selected address/prior/key tuple is an executable argument. This operational compiler does not yet establish a protected-test selection or hidden-table distribution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellMaterial (Spec derive)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellSend (other)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
abbrev Cell := SymmetricRatchetKdfRequest → OracleComp Spec (RatchetChain × RawCtxSelectedMessageKey.Slot)
abbrev ReceiveSpec := RawCtxInterpretedReceive.ReceiveSpec RawCtxSelectedMessageKey.Slot RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted

noncomputable def serviceWith (cell : Cell) (read : RawCtxReceive.FrameDecoder) (expected : U64) :
    QueryImpl ReceiveSpec (OracleComp Spec)
  | .inl request => cell request
  | .inr pending => simulateQ other (RawCtxSelectedOpenConsumer.service 0 read expected pending)

noncomputable def receiveWith (cell : Cell) (read : RawCtxReceive.FrameDecoder) (expected : U64)
    (kernel : Kernel) (sequence : U64) (context : RawCtxWholeOwner.OpenContext) :=
  simulateQ (serviceWith cell read expected) (RawCtxInterpretedReceive.receive kernel sequence context)

noncomputable def receive (read : RawCtxReceive.FrameDecoder) (expected : U64)
    (kernel : Kernel) (sequence : U64) (context : RawCtxWholeOwner.OpenContext) :=
  receiveWith derive read expected kernel sequence context

noncomputable def callsWith (cell : Cell) (read : RawCtxReceive.FrameDecoder) : RawCtxChainOwner.Calls Kernel (OracleComp Spec) where
  receive kernel sequence context := receiveWith cell read context.frame.sender kernel sequence context
  send kernel _ := pure (kernel, none)

noncomputable def rawWith {Metadata : Type} (cell : Cell) (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (before : RawCtxChainOwner.State Kernel Metadata) :=
  (RawCtxChainOwner.rawReceive (callsWith cell read) read bytes).run before

noncomputable def raw {Metadata : Type} (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (before : RawCtxChainOwner.State Kernel Metadata) := rawWith derive read bytes before

/-- Both cached/future receive branches use the same actual selected/known opening service after each opaque cell reply. -/
theorem fixed_query (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (expected : U64) (query : ReceiveSpec.Domain) :
    serviceWith (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) read expected query =
      simulateQ other (RawCtxSelectedReceiveCompiler.compiler prior parent target nonce next read expected query) := by
  cases query with
  | inr pending =>
    simp only [serviceWith, RawCtxSelectedReceiveCompiler.compiler, QueryImpl.apply_compose,
      RawCtxSelectedMessageDriver.receiveCompiler, simulateQ_spec_query, RawCtxSelectedReceiveCompiler.service]
  | inl request =>
    simp only [serviceWith, RawCtxSelectedReceiveCompiler.compiler, QueryImpl.apply_compose,
      RawCtxSelectedMessageDriver.receiveCompiler, ← QueryImpl.simulateQ_compose]
    let inclusion : QueryImpl PqxdhJointKdf.JointKdfRO
        (OracleComp (RawCtxSelectedMessageDriver.ReceiveServices RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)) :=
      fun address => (RawCtxSelectedMessageDriver.ReceiveServices RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).query (.inl address)
    have lower : other ∘ₛ (RawCtxSelectedReceiveCompiler.service prior read expected ∘ₛ inclusion) =
        ((fun address => pure (prior address)) : QueryImpl PqxdhJointKdf.JointKdfRO (OracleComp Spec)) := by
      funext address
      simp only [QueryImpl.apply_compose, inclusion, simulateQ_spec_query,
        RawCtxSelectedReceiveCompiler.service, simulateQ_pure]
    rw [lower, RawCtxSelectedMessageDriver.derive_evaluated]
    rfl

/-- The complete dynamic receive specializes to the exact previous current-source driver, preserving every cell, opening/refusal and source finish continuation. -/
theorem fixed (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (expected : U64) (kernel : Kernel) (sequence : U64) (context : RawCtxWholeOwner.OpenContext) :
    receiveWith (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) read expected kernel sequence context =
      simulateQ other (RawCtxSelectedReceiveCompiler.receive prior parent target nonce next read expected kernel sequence context) := by
  unfold receiveWith RawCtxSelectedReceiveCompiler.receive RawCtxSelectedMessageDriver.receive
  rw [← QueryImpl.simulateQ_compose
    (RawCtxSelectedReceiveCompiler.service prior read expected)
    (RawCtxSelectedMessageDriver.receiveCompiler parent target nonce next)]
  change simulateQ (serviceWith (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) read expected)
      (RawCtxInterpretedReceive.receive kernel sequence context) =
    simulateQ other (simulateQ (RawCtxSelectedReceiveCompiler.compiler prior parent target nonce next read expected)
      (RawCtxInterpretedReceive.receive kernel sequence context))
  rw [← QueryImpl.simulateQ_compose other (RawCtxSelectedReceiveCompiler.compiler prior parent target nonce next read expected)]
  congr 1
  funext query
  exact fixed_query prior parent target nonce next read expected query


/-- Whole raw delivery, including empty/parser/frame refusals, retains the literal owner attempt increment, metadata and actual optional plaintext. -/
theorem raw_fixed {Metadata : Type}
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes) (before : RawCtxChainOwner.State Kernel Metadata) :
    rawWith (fun request => pure (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request)) read bytes before =
      simulateQ other (RawCtxSelectedReceiveCompiler.raw prior parent target nonce next read bytes before) := by
  unfold rawWith RawCtxSelectedReceiveCompiler.raw RawCtxChainOwner.rawReceive
  simp only [StateT.run]
  by_cases empty : bytes.isEmpty = true
  · simp only [empty, ite_true, simulateQ_pure]
  · simp only [empty, Bool.false_eq_true, ite_false]
    cases decoded : read bytes with
    | none => simp only [simulateQ_pure]
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame before.expectedSender before.associatedData frame
      · simp only [valid, ite_true, callsWith, RawCtxSelectedReceiveCompiler.calls, bind_pure_comp, simulateQ_map]
        rw [fixed]
      · simp only [valid, ite_false, simulateQ_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.fixed_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.fixed_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.raw_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellReceive.raw_fixed
