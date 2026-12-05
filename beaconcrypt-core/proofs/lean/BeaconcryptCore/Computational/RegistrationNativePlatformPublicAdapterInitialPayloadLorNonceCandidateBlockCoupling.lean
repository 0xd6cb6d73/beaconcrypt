-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization
import BeaconcryptCore.Computational.RegistrationNativePlatformMaterializedWhole
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedTraceNative
/-! Passive actual callback blocks preserve the original audit flag. Generic known/hidden World coupling therefore charges the existing original audit rather than an invented source-equivalence premise. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling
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

variable {ProviderState Reader Response : Type}
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
local notation "backend" => RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider
local notation "audit" => RegistrationNativeG3GuardedCoupling.audit setup codec route

/-- Erasing passive actual callback blocks changes no genuine guarded-World audit flag; the comparison retains all original source failure behavior. -/
theorem audit_erases (seeds : RegistrationNativeG3AuditedWorld.Seeds n)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
    (frame : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun result => result.2.2) <$> audit seeds ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world =
      (fun result => result.2.2) <$> audit seeds
        ((simulateQ backend (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ controller work).run front.1))).run frame) world := by
  have erasedRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_erases (n := n)
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work front
  have sourceRun := congrArg (fun tree => (fun result => result.2.2) <$>
    audit seeds ((simulateQ backend tree).run frame) world) erasedRun
  simpa only [RegistrationNativeG3GuardedCoupling.audit, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using sourceRun
private theorem audit_probability (seeds : RegistrationNativeG3AuditedWorld.Seeds n)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
    (frame : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    Pr{let result ← (audit seeds ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world)}[result.2.2 = true] =
      Pr{let result ← (audit seeds
        ((simulateQ backend (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ controller work).run front.1))).run frame) world)}[result.2.2 = true] := by
  simpa only [prEvent_map] using congrArg (fun program : ProbComp Bool => Pr{let flag ← program}[flag = true])
    (audit_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer codec route seed scalar candidate provider seeds work front frame world)

/-- The actual hidden-side metadata event is bounded by its genuine known-side event plus the original uninstrumented guarded-World audit mass. All operational branches and adaptive observations are retained. -/
theorem event_bound (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
    (frame : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n)
    (event : (A × (RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)) → Prop) :
    Pr{let result ← (RegistrationNativeG3GuardedCoupling.hidden setup codec route
      ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world)}[event result.1] ≤
    Pr{let result ← (RegistrationNativeG3GuardedCoupling.knownGame setup codec route
      ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world)}[event result.1] +
    Pr{let flag ← (do
      let seeds ← $ᵗ RegistrationNativeG3AuditedWorld.Seeds n
      let result ← audit (RegistrationNativeG3GuardedCoupling.overlay world seeds)
        ((simulateQ backend (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ controller work).run front.1))).run frame) world
      pure result.2.2)}[flag = true] := by
  have compared := RegistrationNativeG3GuardedCoupling.bound setup codec route
    ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world
  have included := prEvent_le_prEvent_add_ofReal_discreteDistance
    (RegistrationNativeG3GuardedCoupling.hidden setup codec route ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world)
    (RegistrationNativeG3GuardedCoupling.knownGame setup codec route ((simulateQ backend ((simulateQ blocks work).run front)).run frame) world)
    (fun result => event result.1)
  simp only [prEvent_bind_eq_tsum, bind_pure_comp, prEvent_map, audit_probability] at compared
  rw [discreteDistance_comm] at compared
  simpa only [prEvent_bind_eq_tsum, bind_pure_comp, prEvent_map] using
    included.trans (add_le_add le_rfl compared)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling.audit_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling.audit_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling.event_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling.event_bound
