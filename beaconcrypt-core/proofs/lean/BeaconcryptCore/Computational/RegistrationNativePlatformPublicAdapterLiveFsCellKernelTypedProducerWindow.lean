-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordClientWindow
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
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


open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (PhaseWindow)

/-- The exact producer carries its actual prestate getter window and actual exposure choice. -/
def Good (selectedAccept : Nat) (entry : Entry) : Prop :=
  ∃ (exposure : Bool) (raw : Slice U8) (packet : registration.InitPacket) (before after : ((ModelState × Receipt) × Obs) × List Entry),
    RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet ∧
    entry.ordinal = before.1.1.1.1.1.1.parsedAccepts ∧ exposure = decide (entry.ordinal = selectedAccept) ∧
    PhaseWindow selectedAccept before.1.1.1 ∧
    (.ok (some entry.binding.handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposure)
      (.inr (.accept packet))).run before) ∧ after.2 = before.2 ++ [entry]

def GoodHistory (selectedAccept : Nat) (entries : List Entry) : Prop :=
  ∀ entry ∈ entries, Good (n := n) configuration created credential selected pairs publicKey challenge candidate selectedAccept entry

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual Low adapter attaches the current source window to each newly produced Accept record. -/
theorem low_good (selectedAccept : Nat) (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ((ModelState × Receipt) × Obs) × List Entry)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × (((ModelState × Receipt) × Obs) × List Entry))
    (prior : GoodHistory (n := n) configuration created credential selected pairs publicKey challenge candidate selectedAccept before.2)
    (window : PhaseWindow selectedAccept before.1.1.1)
    (route : exposed = decide (before.1.1.1.1.1.1.parsedAccepts = selectedAccept))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run before)) :
    GoodHistory (n := n) configuration created credential selected pairs publicKey challenge candidate selectedAccept result.2.2 := by
  by_cases quiet : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow low
  · rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.nonaccept_low_same configuration created credential
      selected pairs publicKey challenge candidate exposed low before result quiet called]
    exact prior
  · rcases low with (coin | command) | refused
    · exact False.elim (quiet trivial)
    · cases command with
      | accept raw =>
        rcases RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.accept_low_shape configuration created credential
          selected pairs publicKey challenge candidate exposed raw before result called with same | ⟨packet, binding, after, parsed, reached, afterEq, appended⟩
        · rw [same]; exact prior
        · unfold GoodHistory at prior ⊢
          intro entry present
          rw [appended, List.mem_append, List.mem_singleton] at present
          rcases present with old | fresh
          · exact prior entry old
          · subst entry
            refine ⟨exposed, raw, packet, before, after, parsed, rfl, route, window, reached, ?_⟩
            simpa [afterEq] using appended
      | _ => exact False.elim (quiet trivial)
    · exact False.elim (quiet trivial)

#guard_full_output_values low_good includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.nonaccept_low_same, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.accept_low_shape]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.Good
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.low_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.low_good
