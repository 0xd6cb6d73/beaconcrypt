-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptRefusal
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual typed Accept outcome preserves the private reference/native Server invariant; successful handles retain their exact chronological reference. -/
theorem typedAccept_history (packet : registration.InitPacket) (reply : RustM (Option Nat))
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before.1)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun selectedRoot => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selectedRoot.original) before.2)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered before.2.retained store)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.2.1 store)
    (initial : before.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.2.1.roots render store)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac after.1 ∧
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun selectedRoot => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selectedRoot.original) after.2 ∧
    ∃ (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
      (nextRender : RegistrationServerRootCompiler.Local n → RegistrationServerRootCompiler.Local n),
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered after.2.retained next ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.1.2.1 next ∧
      after.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore after.1.2.1.roots nextRender next ∧
      ∀ handle, reply = .ok (some handle) → ∃ (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding) (index : Nat),
        after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
        after.1.2.2[index]? = some (some binding.root.key) ∧
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference next handle = some binding.root.key := by
  have finalInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program setup ambient selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before (reply, after) prior called
  have finalDescriptors := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program
    (fun selectedRoot => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selectedRoot.original) modelService
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before descriptors
    (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted checks packet) (reply, after) called
  refine ⟨finalInv, finalDescriptors, ?_⟩
  by_cases successful : ∃ handle, reply = .ok (some handle)
  · obtain ⟨handle, same⟩ := successful
    subst reply
    obtain ⟨binding, next, index, appended, handleEq, packetEq, handleLen, nextRoster, ref, stored, nextReferenced, server⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append configuration created credential selected pairs publicKey challenge candidate exposed
        packet handle before after render store prior descriptors referenced initial called
    have coveredNext : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered after.2.retained next := by
      rw [appended]
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.append before.2.retained store next binding covered (handleEq.trans handleLen) nextRoster
    refine ⟨next, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal, coveredNext, nextReferenced, server, ?_⟩
    intro other equal
    have sameHandle : handle = other := Option.some.inj (RustM.ok.inj equal)
    subst other
    exact ⟨binding, index, appended, handleEq, packetEq, ref, stored⟩
  · have noHandle : ∀ handle, reply ≠ .ok (some handle) := by
      intro handle equal
      exact successful ⟨handle, equal⟩
    obtain ⟨next, sameRoster, nextReferenced, server⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptRefusal.typedAccept_nohandle
      configuration created credential selected pairs publicKey challenge candidate exposed packet reply before after render store prior referenced initial noHandle called
    have history : ∀ binding, binding ∈ before.2.retained → binding ∈ after.2.retained := by
      intro binding present
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps modelService
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before binding present (reply, after) called
    have coveredNext := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.keep before.2.retained after.2.retained store next covered history sameRoster
    refine ⟨next, id, coveredNext, nextReferenced, server, ?_⟩
    intro handle equal
    exact False.elim (noHandle handle equal)


#guard_full_output_values typedAccept_history includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptRefusal.typedAccept_nohandle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.append, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory.typedAccept_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptHistory.typedAccept_history
