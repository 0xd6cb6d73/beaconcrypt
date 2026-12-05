-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization
import BeaconcryptCore.Computational.RegistrationNativePlatformMaterializedWhole
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedTraceNative
/-! The actual native callback tag and request-only demand sublog survive the current private seed materialization equation. The equation is derived from the literal callback source and observer commutation, retaining every reply and adaptive continuation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization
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

/-- The actual native block logger equals the literal request-only demand observer, including all replies and the full callback poststate. -/
theorem query_observed (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    (blocks query).run before =
      (fun traced => (traced.1.1,(traced.1.2,before.2 ++ [(query,traced.2)]))) <$>
        (simulateQ (traceImpl demandEvent)
          (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1))).run [] := by
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.program_project
    (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((controller query).run before.1)) RegistrationNativeG2Trace.initial
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks,
    StateT.run, Functor.map_map, Prod.map_def, id_eq, nativeDemands, RegistrationNativeG2Trace.initial, List.filterMap_nil] using
    congrArg (Functor.map (fun traced => (traced.1.1,(traced.1.2,before.2 ++ [(query,traced.2)])))) projected
open RegistrationNativeG3MaterializedLocal (translate)
open RegistrationNativeG3AuditedWorld (Seeds)
/-- The real callback's known and opaque materialization equations retain its actual demand sublog and typed tag. -/
theorem query_translation (seeds : Seeds n) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    simulateQ (translate true seeds) ((blocks query).run before) =
      simulateQ (translate false seeds) ((blocks query).run before) := by
  simp only [query_observed, simulateQ_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization.program_source]
  rw [RegistrationNativePlatformMaterializedFrontend.handler_source setup checks wire source sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer seeds query before.1]

/-- Private seed materialization preserves the actual callback-block metadata of every adaptive typed program. -/
theorem program_translation (seeds : Seeds n) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) :
    simulateQ (translate true seeds) ((simulateQ blocks work).run before) =
      simulateQ (translate false seeds) ((simulateQ blocks work).run before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [query_translation setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer seeds query before]
      exact bind_congr fun reached => ih reached.1 reached.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.query_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.query_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.query_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.query_translation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.program_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.program_translation
