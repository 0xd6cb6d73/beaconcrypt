-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
/-- The actual public Low reply allocates a session only at Accept. -/
def allocation (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low → Option Nat :=
  match low with
  | .inl (.inr (.accept _)) => fun reply => reply
  | _ => fun _ => none

private theorem allocation_nonaccept (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow low) : allocation low reply = none := by
  rcases low with (coin | command) | refused
  · rfl
  · cases command <;> first | rfl | exact False.elim allowed
  · rfl

variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))


local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "observed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The public raw Accept allocates exactly on a successful handle reply, including every malformed or failed branch. -/
theorem low_accept_length (raw : Slice U8)
    (before after : ((ModelState × Receipt) × Obs) × List Entry) (reply : Option Nat)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.accept raw)))))).run before)) :
    after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length + reply.isSome.toNat ∧
      ∀ handle, reply = some handle → handle = before.1.1.1.1.1.1.server.sessions.length := by
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter] at called
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
    simp only [parsed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    simp
  | some packet =>
    simp only [parsed, simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
    obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
    have source := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.accept_length
      configuration created credential selected pairs publicKey challenge candidate exposed packet before actual.2 actual.1 prior reached
    have stateEq : actual.2 = after := (congrArg Prod.snd same).symm
    have replyEq : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.allocation (.inr (.accept packet)) actual.1 = reply :=
      by
        cases value : actual.1 <;> simpa only [value, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.allocation,
          RegistrationNativeRawAdapter.resultOption] using (congrArg Prod.fst same).symm
    simpa only [stateEq, replyEq] using source

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual public Low call preserves the fresh session-handle allocation discipline. -/
theorem low_length (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run before)) :
    after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length + (allocation low reply).isSome.toNat ∧
      ∀ handle, allocation low reply = some handle → handle = before.1.1.1.1.1.1.server.sessions.length := by
  by_cases allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow low
  · simpa [allocation_nonaccept low reply allowed] using
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.low_nonaccept_length
        configuration created credential selected pairs publicKey challenge candidate exposed low before after reply allowed prior called).2
  · rcases low with (coin | command) | refused
    · exact False.elim (allowed trivial)
    · cases command with
      | accept raw => exact low_accept_length configuration created credential selected pairs publicKey challenge candidate exposed raw before after reply prior called
      | _ => exact False.elim (allowed trivial)
    · exact False.elim (allowed trivial)

#guard_full_output_values low_accept_length includes [RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped.accept_length]
#guard_full_output_values low_length includes [low_accept_length, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTypedProgram.low_nonaccept_length]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.allocation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.allocation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.low_accept_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.low_accept_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.low_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.low_length
