-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure
/-! Selected prior-cell erasure holds through both full World tables and the literal complete current free frontend. Existing aliases stay known and predecessor priority is unchanged. The resulting equality is between complete saved component trees, including optional stop states and all later adaptive callbacks; it does not assert a cryptographic distribution or authorize a hidden-valued terminal observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes (Kernel State Phase)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorErasure (owner)
open PqxdhRecordLiftInterface (WorldSpec Slot)
open RegistrationNativeHiddenInterpreter (Provider)
variable {n : Nat} {P E Metadata I KemSK ProviderState A : Type} {base : OracleSpec I}

/-- The full stopped mixed-owner handler ignores the selected prior cell. -/
theorem operation (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation (Metadata := Metadata) source reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve prior parent target nonce next := by
  funext sender read query before
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation
  rw [owner]

/-- Every actual stored-AD Server route retains the identical whole peer map and attempted-frame tree. -/
theorem server (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep source reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next route read query before =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep source reserve prior parent target nonce next route read query before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.serverStep, operation]

/-- Inactive and established Beacon phases both keep the original full optional reply and raw-attempt counter. -/
theorem phase (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep source reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next read query =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep source reserve prior parent target nonce next read query := by
  funext before
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep, operation]

/-- Internal World Beacon handles remain distinct from public owner indices; every actual table update is unchanged. -/
theorem beacon (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (read : RawCtxReceive.FrameDecoder) (index : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep source reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next read index query before =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep source reserve prior parent target nonce next read index query before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.beaconStep, phase]

/-- The complete original World interface ignores selected-cell replacement in both directions and every administrative/refusal branch. -/
theorem handler (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler (n := n) source reserve
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next route read =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler source reserve prior parent target nonce next route read := by
  funext query before
  rcases query with created | effect | (input | raw) | ⟨index, input | raw⟩
  · rfl
  · rfl
  · exact server source reserve prior parent target nonce next replacement route read (.inl input) before
  · exact server source reserve prior parent target nonce next replacement route read (.inr raw) before
  · exact beacon source reserve prior parent target nonce next replacement read index (.inl input) before
  · exact beacon source reserve prior parent target nonce next replacement read index (.inr raw) before

/-- The actual closure World handler preserves its backend and stopped state identically under private-cell replacement. -/
theorem closure_world (source : FixedHkdfSha512NoSaltSource)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.world (n := n) (KemSK := KemSK) (ProviderState := ProviderState) source
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next route read =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.world source prior parent target nonce next route read := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.world
  rw [handler]

/-- Every masked backend and original World/CTX callback of the saved frontend ignores the selected prior cell. -/
theorem closure_handler (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.handler setup wire sign seed scalar candidate provider nonces
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next route read =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.handler setup wire sign seed scalar candidate provider nonces
        prior parent target nonce next route read := by
  funext query
  rcases query with query | query | query
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.backend, closure_world]
  · exact congrFun (closure_world setup.source prior parent target nonce next replacement route read) query
  · rfl

/-- The complete adaptive original free frontend has the identical saved CTX tree for every selected-cell replacement. This statement retains the entire optional result and private state rather than scoring a hidden-valued event. -/
theorem client (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.State n KemSK ProviderState) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.client setup wire sign seed scalar candidate provider nonces
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next route read work before =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.client setup wire sign seed scalar candidate provider nonces
        prior parent target nonce next route read work before := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.client
  rw [closure_handler]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.closure_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.closure_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.closure_handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.closure_handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.client
