-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAliasOuterRepeatBound

/-! Every valid protected literal material demand is already charged to the actual initialized suffix-key recovery client, even if allocation, sealing, signing, writing or installation later fails. This strengthens the observed event to the earlier demand cut and keeps the original whole-prior budget. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordMessage (input)
open RegistrationNativeSuffixKeyPrf (Secret)
open PqxdhKemIndCca
open RegistrationNativeSecretWordAliasOuter (Profile inner client)
variable {n : Nat} {ι KemSK Value : Type} {base : OracleSpec ι}
private theorem symbolic_logged {Result : Type}
    (keySource : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (client : OracleComp Combined Result) :
    RegistrationNativeSecretWordRecoveryBound.symbolicView keySource (fun candidate result => (candidate, result.1)) client =
      (fun pair => (pair.1, pair.2.1)) <$> (do
        let candidate ← $ᵗ Secret
        let result ← RegistrationNativeSecretWordRecoveryBound.logged keySource candidate client
        pure (candidate, result)) := by
  simp only [RegistrationNativeSecretWordRecoveryBound.symbolicView, map_bind, map_pure]
  apply bind_congr
  intro candidate
  have source := RawCtxSelectedQueryTrace.complete
    (RegistrationNativeSecretWordRecoveryCompiler.closed keySource candidate)
    RegistrationNativeSecretWordRecoveryCompiler.literals client (∅, [])
  have mapped := congrArg (fun work => (fun result => (candidate, result.1)) <$> work) source
  simpa only [RegistrationNativeSecretWordRecoveryBound.logged, Functor.map_map, Prod.map_def,
    id_eq, bind_pure_comp] using mapped.symm

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
  (source : RegistrationNativeMldsa.Source) (route : RawCtxServerRouting.SenderDecoder)
  (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
  (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
  (selected selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
  (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
  (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
  (front : RegistrationNativeSecretWordMessage.State source) (ordinary : RegistrationNativePublicInterpreter.State n KemSK)
  (kem : RegistrationNativeSecretWordKemProvider.State KemSK) (prior : ProbComp (Profile KemSK))

local notation "interpret" => input setup.joint setup.dh seed scalar
local notation "inside" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
local notation "actual" => client setup checks wire source route sign seed scalar selected selectedAccept publicPrekey serverKeyId
  bounds mode work front ordinary kem prior


def Exposure (candidate : Secret) (result : RegistrationNativeSecretWordAliasClient.Result source n KemSK Value) : Prop :=
  ∃ message key, RegistrationNativeSecretWordFrontendTrace.Event.demand message ∈ result.1.2.events ∧
    interpret message = some key ∧ inside key.head = true ∧ key.word = .literal candidate

/-- An actual same-run protected literal demand is present in the actual recovery query log before any later source outcome. -/
theorem logged_hit (sessions : front.server.sessions = []) (candidate : Secret)
    (result : RegistrationNativeSecretWordAliasClient.Result source n KemSK Value × RegistrationNativeSecretWordRecoveryCompiler.State)
    (supported : result ∈ support (RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate actual))
    (exposed : Exposure setup source seed scalar candidate result.1) : candidate ∈ result.2.2 := by
  rw [RegistrationNativeSecretWordAliasOuter.logged_source] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨profile, _sampled, possible⟩ := supported
  obtain ⟨message, key, member, realized, protectedInput, literal⟩ := exposed
  exact RegistrationNativeSecretWordAliasServiceClient.demands_logged setup checks wire source route sign interpret inside
    (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected profile.pairs profile.publicKey profile.challenge)
    selected selectedAccept publicPrekey serverKeyId bounds mode work front sessions ordinary kem candidate result possible
    message key member realized protectedInput literal

/-- The entire initialized actual demand event has the original explicit build-plus-finish suffix-key recovery allowance. -/
theorem logged_bound (budget : PqxdhDeploymentInterface.Budget) (bounded : RegistrationNativeInterface.Respects budget work)
    (sessions : front.server.sessions = []) :
    Pr{let pair ← (do
      let candidate ← $ᵗ Secret
      let result ← RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate actual
      pure (candidate, result))}[Exposure setup source seed scalar pair.1 pair.2.1] ≤
      ENNReal.ofReal (RegistrationNativeSuffixKeyPrf.advantage setup.source
        (RegistrationNativeSuffixKeyRecovery.adversary setup.source
          (RegistrationNativeSecretWordRecoveryCompiler.guesses actual))) +
      (budget.cap 4 + budget.cap 5) * (256 ^ 160 : ℝ≥0∞)⁻¹ +
      (budget.cap 4 + budget.cap 5) * (256 ^ 32 : ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ (RegistrationNativeSecretWordAliasOuterRepeatBound.literal_hit_bound setup checks wire source route sign seed scalar
    selected selectedAccept publicPrekey serverKeyId bounds mode work front ordinary kem prior budget bounded)
  apply prEvent_mono_of_support
  intro pair supported exposed
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨candidate, _draw, result, possible, rfl⟩ := supported
  exact logged_hit setup checks wire source route sign seed scalar selected selectedAccept publicPrekey serverKeyId bounds mode
    work front ordinary kem prior sessions candidate result possible exposed
/-- The same earlier demand event in the byte-table view pays the explicit recovery comparison and recovery-event loss. -/
theorem bytes_bound (budget : PqxdhDeploymentInterface.Budget) (bounded : RegistrationNativeInterface.Respects budget work)
    (sessions : front.server.sessions = []) :
    Pr{let pair ← (RegistrationNativeSecretWordRecoveryBound.bytesView setup.source
      (fun candidate result => (candidate, result.1)) actual)}[
        Exposure setup source seed scalar pair.1 pair.2] ≤
      2 * (ENNReal.ofReal (RegistrationNativeSuffixKeyPrf.advantage setup.source
        (RegistrationNativeSuffixKeyRecovery.adversary setup.source
          (RegistrationNativeSecretWordRecoveryCompiler.guesses actual))) +
      (budget.cap 4 + budget.cap 5) * (256 ^ 160 : ℝ≥0∞)⁻¹ +
      (budget.cap 4 + budget.cap 5) * (256 ^ 32 : ℝ≥0∞)⁻¹) := by
  let observe := fun (candidate : Secret)
    (result : RegistrationNativeSecretWordAliasClient.Result source n KemSK Value × RegistrationNativeSecretWordSource.ByteCache) =>
      (candidate, result.1)
  let event := fun (pair : Secret × RegistrationNativeSecretWordAliasClient.Result source n KemSK Value) =>
    Exposure setup source seed scalar pair.1 pair.2
  have symbolicBound :
      Pr{let pair ← RegistrationNativeSecretWordRecoveryBound.symbolicView setup.source observe actual}[event pair] ≤
        ENNReal.ofReal (RegistrationNativeSuffixKeyPrf.advantage setup.source
          (RegistrationNativeSuffixKeyRecovery.adversary setup.source (RegistrationNativeSecretWordRecoveryCompiler.guesses actual))) +
          (budget.cap 4 + budget.cap 5) * (256 ^ 160 : ℝ≥0∞)⁻¹ +
          (budget.cap 4 + budget.cap 5) * (256 ^ 32 : ℝ≥0∞)⁻¹ := by
    rw [show observe = (fun candidate result => (candidate, result.1)) from rfl, symbolic_logged, prEvent_map]
    exact logged_bound setup checks wire source route sign seed scalar selected selectedAccept publicPrekey serverKeyId
      bounds mode work front ordinary kem prior budget bounded sessions
  have compared := prEvent_le_prEvent_add_ofReal_discreteDistance
    (RegistrationNativeSecretWordRecoveryBound.bytesView setup.source observe actual)
    (RegistrationNativeSecretWordRecoveryBound.symbolicView setup.source observe actual) event
  rw [discreteDistance_comm] at compared
  have close := RegistrationNativeSecretWordRecoveryBound.observed_close setup.source observe actual
    (budget.cap 4 + budget.cap 5) (budget.cap 4 + budget.cap 5)
    (RegistrationNativeSecretWordAliasOuter.client_bound setup checks wire source route sign seed scalar selected selectedAccept publicPrekey serverKeyId
      bounds mode work front ordinary kem prior budget bounded .suffix)
    (RegistrationNativeSecretWordAliasOuter.client_bound setup checks wire source route sign seed scalar selected selectedAccept publicPrekey serverKeyId
      bounds mode work front ordinary kem prior budget bounded .key)
  simp only [Nat.cast_add] at close
  simpa only [two_mul] using compared.trans (add_le_add symbolicBound close)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure.logged_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure.logged_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure.logged_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure.logged_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure.bytes_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure.bytes_bound
