-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory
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
/-- A concrete roster-framed and source-admitted word callback retains the private observer and exact Server restoration. -/
theorem frame_history {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) (reply : Value)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before.1)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) before.2)
    (admitted : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)))
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered before.2.retained store)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.2.1 store)
    (initial : before.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.2.1.roots render store)
    (frame : ∀ result ∈ support ((simulateQ modelService work).run before.1),
      result.2.1.1.1.server.sessions = before.1.1.1.1.server.sessions)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac after.1 ∧
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) after.2 ∧
    ∃ next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n),
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.Covered after.2.retained next ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.1.2.1 next ∧
      after.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore after.1.2.1.roots id next := by
  have inv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program setup ambient selected pairs publicKey challenge candidate exposed work before (reply, after) prior called
  have desc := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program
    (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) modelService work before descriptors admitted (reply, after) called
  have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_keeps setup ambient selected pairs publicKey challenge candidate exposed work before (reply, after) prior.1 called
  have restoreEq := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_restore setup ambient selected pairs publicKey challenge candidate exposed work before (reply, after) store render prior.1 referenced called
  have erased : (reply, after.1) ∈ support ((simulateQ modelService work).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase modelService work before, support_map, Set.mem_image]
    exact ⟨(reply, after), called, rfl⟩
  have sessions := frame (reply, after.1) erased
  have restoredSessions : after.1.1.1.1.server.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore after.1.2.1.roots render store).sessions := by
    rw [sessions, initial, restoreEq]
  obtain ⟨next, sameRoster, restored⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.reframe after.1.2.1.roots render store after.1.1.1.1.server restoredSessions
  have newPrior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.1.2.1 store := by
    intro ready found
    exact (kept.2 ready.reference (referenced ready found)).1
  have history : ∀ binding, binding ∈ before.2.retained → binding ∈ after.2.retained := by
    intro binding present
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps modelService work before binding present (reply, after) called
  exact ⟨inv, desc, next, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.keep before.2.retained after.2.retained store next covered history sameRoster,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.referenced after.1.2.1 store next newPrior sameRoster, restored.symm⟩

#guard_full_output_values frame_history includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterHistory.keep, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.reframe]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameHistory.frame_history
