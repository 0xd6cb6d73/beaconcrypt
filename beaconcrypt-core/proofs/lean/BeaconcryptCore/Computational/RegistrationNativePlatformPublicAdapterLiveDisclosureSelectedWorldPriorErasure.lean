-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure
/-! The saved ongoing World compiler does not inspect the selected private full76 table cell. Exact-address routing replaces that cell with an opaque material marker and retains predecessor priority. Changing the table's selected cell therefore leaves both complete record drivers and the original free frontend tree unchanged, including every writer/refusal branch; no distributional independence or byte separation is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes (Kernel State)
variable {n : Nat} {P E Metadata : Type}

/-- Selected address replacement never reaches the retained prior service, including a colliding predecessor which keeps its original priority. -/
theorem derive (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (request : SymmetricRatchetKdfRequest) :
    RawCtxSelectedSendCompiler.deriveValue
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next request =
      RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next request := by
  have step : RawCtxSelectedMessageKdf.step
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) target nonce next request =
      RawCtxSelectedMessageKdf.step prior target nonce next request := by
    unfold RawCtxSelectedMessageKdf.step
    split
    · rfl
    · rename_i different
      rw [Function.update_of_ne different]
  cases parent with
  | none => exact step
  | some entry =>
    simp only [RawCtxSelectedSendCompiler.deriveValue, RawCtxSelectedMessageKdf.later]
    split
    · rfl
    · exact step

/-- The entire free receive compiler, including cached and future derivations, ignores the selected prior cell. -/
theorem receive_compiler (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (read : RawCtxReceive.FrameDecoder) (expected : U64) :
    RawCtxSelectedReceiveCompiler.compiler
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next read expected =
      RawCtxSelectedReceiveCompiler.compiler prior parent target nonce next read expected := by
  funext query
  cases query with
  | inr pending => rfl
  | inl request =>
    simp only [RawCtxSelectedReceiveCompiler.compiler, RawCtxSelectedMessageDriver.receiveCompiler,
      QueryImpl.compose, ← QueryImpl.simulateQ_compose]
    change simulateQ (fun address => (pure ((Function.update prior
      (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) address) :
        OracleComp AdaptiveCtxDynamicKnownKeys.Spec FullOutput))
          (RawCtxSelectedMessageDriver.derive parent target nonce next request) =
      simulateQ (fun address => (pure (prior address) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec FullOutput))
        (RawCtxSelectedMessageDriver.derive parent target nonce next request)
    rw [RawCtxSelectedMessageDriver.derive_evaluated, RawCtxSelectedMessageDriver.derive_evaluated]
    congr 1
    cases parent with
    | none => exact derive prior none target nonce next replacement request
    | some entry => exact derive prior (some entry) target nonce next replacement request

/-- The complete actual receive driver ignores that cell; optional plaintexts and all original finish/kernel branches are unchanged as a free component tree. -/
theorem receive (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (read : RawCtxReceive.FrameDecoder) (expected : U64) (kernel : Kernel)
    (sequence : U64) (context : RawCtxWholeOwner.OpenContext) :
    RawCtxSelectedReceiveCompiler.receive
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next read expected kernel sequence context =
      RawCtxSelectedReceiveCompiler.receive prior parent target nonce next read expected kernel sequence context := by
  simp only [RawCtxSelectedReceiveCompiler.receive, RawCtxSelectedMessageDriver.receive, ← QueryImpl.simulateQ_compose]
  rw [← RawCtxSelectedReceiveCompiler.compiler, ← RawCtxSelectedReceiveCompiler.compiler, receive_compiler]

/-- Mutable platform allocation and attempted frame history remain identical after selected-cell replacement. -/
theorem send (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (kernel : Kernel) (context : RawCtxSourceSend.SealContext) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next kernel context =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto reserve prior parent target nonce next kernel context := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send
  cases begun : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => rfl
  | requested pending =>
    dsimp only
    rw [derive]

/-- The original raw owner prelude and full receive driver ignore the selected prior cell. -/
theorem raw (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (before : RawCtxChainOwner.State Kernel Metadata) :
    RawCtxSelectedReceiveCompiler.raw
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next read bytes before =
      RawCtxSelectedReceiveCompiler.raw prior parent target nonce next read bytes before := by
  have calls : RawCtxSelectedReceiveCompiler.calls
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next read =
      RawCtxSelectedReceiveCompiler.calls prior parent target nonce next read := by
    unfold RawCtxSelectedReceiveCompiler.calls
    congr 1
    funext kernel sequence context
    exact receive prior parent target nonce next replacement read context.frame.sender kernel sequence context
  unfold RawCtxSelectedReceiveCompiler.raw
  rw [calls]

/-- Both complete journaled mixed-owner operations ignore the selected cell as literal executable computations. -/
theorem owner (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (sender : U64) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : RawCtxChainOwner.State Kernel Metadata) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next sender read query before =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source reserve
        prior parent target nonce next sender read query before := by
  cases query with
  | inl plaintext =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner]
    split
    · rfl
    · rw [send]
  | inr bytes =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner, raw]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.derive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.receive_compiler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.receive_compiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.receive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure.owner
