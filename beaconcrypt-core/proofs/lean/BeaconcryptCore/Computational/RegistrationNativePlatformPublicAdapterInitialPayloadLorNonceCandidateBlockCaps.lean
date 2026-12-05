-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterialCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedTraceNative
/-! Actual callback metadata adds no material-service requests. The complete current native compiler retains the original Build/Finish demand allowance derived from all fourteen original adversary budget coordinates. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordCheckedFrontend (PlainSpec erase native)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (NativeBlock)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand (nativeDemands)
variable {n : Nat} {KemSK A : Type}
open PqxdhServerAuthExperiment (Setup Checks)
variable {I Platform E : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


local notation "controller" => RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection (demandEvent)
local notation "blocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
  setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

omit primitive in
private theorem coin_bound (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicMaterialCaps.IsDemand (KemSK := KemSK)) cap) :
    (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed work).IsQueryBoundP (RegistrationNativePublicCaps.IsDemand (KemSK := KemSK)) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ _ bounded
  intro query
  cases query <;> simp [RegistrationNativePlatformPublicCoinEmbedding.embed, RegistrationNativePlatformPublicMaterialCaps.IsDemand,
    RegistrationNativePlatformPublicMaterialLocal.IsDemand, RegistrationNativePublicFrontend.effect,
    RegistrationNativePublicFrontend.liftLocal, RegistrationNativePublicCaps.IsDemand, isQueryBoundP_query_iff]
  split <;> simp_all

/-- Retaining actual callback blocks consumes exactly the original native material-demand allowance, since only passive metadata is added. -/
theorem program_bound (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (cap : Nat)
    (bounded : work.IsQueryBoundP RegistrationNativePublicCaps.IsMaterial cap)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    ((simulateQ blocks work).run front).IsQueryBoundP (RegistrationNativePublicCaps.IsDemand (KemSK := KemSK)) cap := by
  have erasedRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_erases (n := n)
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work front
  have plain := coin_bound (n := n) _ cap (RegistrationNativePlatformPublicMaterialCaps.program_bound (n := n)
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    work cap bounded front.1)
  simpa only [← erasedRun, isQueryBoundP_map_iff] using plain
/-- The original fourteen-coordinate adversary budget bounds all actual material demands of the complete native compiler with retained callback blocks. -/
theorem run_bound (serverKeyId : Aeneas.Std.U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (budget : PqxdhDeploymentInterface.Budget)
    (bounded : RegistrationNativeInterface.Respects budget work)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
      setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
      (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
        serverKeyId bounds mode work)).run front).IsQueryBoundP
      (RegistrationNativePublicCaps.IsDemand (KemSK := KemSK)) (budget.cap 4 + budget.cap 5) := by
  have erasedRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_erases (n := n)
    setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds mode work) front
  have plain := coin_bound (n := n) _ (budget.cap 4 + budget.cap 5)
    (RegistrationNativePlatformPublicMaterialCaps.run_bound (n := n)
      setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      serverKeyId bounds mode work budget bounded front.1)
  simpa only [RegistrationNativePlatformPublicFrontend.run, ← erasedRun, isQueryBoundP_map_iff] using plain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps.run_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps.run_bound
