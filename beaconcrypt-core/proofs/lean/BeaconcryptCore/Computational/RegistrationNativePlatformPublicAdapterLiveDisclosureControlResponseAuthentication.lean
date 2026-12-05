-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase
import BeaconcryptCore.Computational.RegistrationResponseExecutor
/-! The deliberately insecure control's literal mandatory Response ML gate accepts a present source packet after its actual shared hash callback. Original owners, environment and every reached backend effect remain present. This is an explicit functional control, not ML security or successful Finish. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationResponse
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}
local notation "M" => RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary

private theorem control_verified (request : registration.MldsaVerificationRequest) :
    RegistrationAuthenticationShared.verifyMldsa source.verify request = true := rfl

/-- The actual Response controller performs both real hashes around the mandatory verification. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket) :
    ∃ (request : registration.HashRequest) (adRequest : CtxRomAuth.CtxDigest → registration.HashRequest),
      simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup source)
        (RegistrationResponseExecutor.begin pending (.Some packet)) =
      (do let digest ← (RegistrationNativeBeaconFrontend.hash request : M CtxRomAuth.CtxDigest)
          let adDigest ← (RegistrationNativeBeaconFrontend.hash (adRequest digest) : M CtxRomAuth.CtxDigest)
          pure (.ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet adDigest)))) := by
  classical
  obtain ⟨hashState, started, samePending, samePacket, parts, requested, _bytes⟩ := begin_response_some_exact pending packet
  let verifyState (digest : CtxRomAuth.CtxDigest) := (response_hash_some_exact hashState (RegistrationAuthenticationShared.digestArray digest)).choose
  let adState (digest : CtxRomAuth.CtxDigest) := (response_mldsa_gate_exact (verifyState digest) true).choose
  let adRequest (digest : CtxRomAuth.CtxDigest) := (response_ad_hash_request_exact (adState digest)).choose
  refine ⟨.Triple parts, adRequest, ?_⟩
  simp only [RegistrationResponseExecutor.begin, started, RegistrationResponseExecutor.continueRejected,
    RegistrationAuthenticationExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativeBeaconFrontend.authentication, bind_assoc, pure_bind]
  apply bind_congr
  intro digest
  have verified := (response_hash_some_exact hashState (RegistrationAuthenticationShared.digestArray digest)).choose_spec
  obtain ⟨resumed, pendingSame, packetSame, request, requestRun, _key, _signature, _context, _contextBytes, _inputBytes⟩ := verified
  have gated := (response_mldsa_gate_exact (verifyState digest) true).choose_spec
  obtain ⟨gate, adPending, adPacket, _input⟩ := gated
  have adRequested := (response_ad_hash_request_exact (adState digest)).choose_spec.1
  rw [resumed]
  simp only [requestRun, simulateQ_bind, simulateQ_spec_query, RegistrationNativeBeaconFrontend.authentication,
    control_verified, pure_bind]
  simp only [ite_true] at gate
  rw [gate]
  change simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup source)
    (RegistrationAuthenticationExecutor.continueWith (adState digest).request fun request => do
      let value ← RegistrationAuthenticationExecutor.Spec.query (.hash request)
      pure (RegistrationResponseExecutor.adResult <$> (adState digest).resume value)) = _
  rw [adRequested]
  simp only [RegistrationAuthenticationExecutor.continueWith, simulateQ_bind, simulateQ_spec_query,
    RegistrationNativeBeaconFrontend.authentication, bind_assoc, pure_bind, simulateQ_pure]
  apply bind_congr
  intro adDigest
  simp only [RegistrationResponseExecutor.ad_accept_exact]
  change (pure (.ok (.Ok (RegistrationResponseExecutor.acceptedResponse (adState digest).pending (adState digest).packet adDigest))) : M (RustM RegistrationResponseExecutor.ResponseResult)) = _
  rw [adPending, pendingSame, samePending, adPacket, packetSame, samePacket]

/-- The original native interpreter reaches the exact same authenticated pending/packet after its real hash, for every supported backend outcome. -/
theorem native (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (result : RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeExperiment.State n KemSK source)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created
      (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
        (RegistrationResponseExecutor.begin pending (.Some packet)))).run before)) :
    ∃ adDigest, result.1 = .ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet adDigest)) := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨raw, called, returned⟩ := supported
  have original : raw.1 ∈ support
      (((simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup source)
        (RegistrationResponseExecutor.begin pending (.Some packet))).run before.beacons).run
          (RegistrationWorldAgreementCompiler.erase before.server.world)) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativeExperiment.trusted setup checks representation created source) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨raw, called, rfl⟩
  obtain ⟨request, adRequest, exactProgram⟩ := program (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup pending packet
  rw [exactProgram] at original
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at original
  obtain ⟨middle, _hashed, remaining⟩ := original
  obtain ⟨last, _adHashed, normal⟩ := remaining
  exact ⟨last.1.1, (congrArg Prod.fst returned).trans (congrArg (fun value => value.1.1) normal)⟩

/-- Genuine platform lifting retains that same complete current-source authentication gate and every external poststate. -/
theorem platform {P : Type} (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (before : RegistrationNativeExperiment.State n KemSK source) (previous : P)
    (result : (RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeExperiment.State n KemSK source) × P)
    (supported : result ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks representation created
        (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
          (RegistrationResponseExecutor.begin pending (.Some packet))))).run before).run previous)) :
    ∃ adDigest, result.1.1 = .ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet adDigest)) :=
  native setup checks representation created pending packet before result.1
    (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.platform
