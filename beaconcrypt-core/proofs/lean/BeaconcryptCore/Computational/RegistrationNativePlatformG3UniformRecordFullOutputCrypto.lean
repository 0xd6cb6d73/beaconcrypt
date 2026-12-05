-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordBounds
import BeaconcryptCore.Computational.RegistrationNativeRecordViewFullOutputCrypto
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets
/-! Additive full-output validation for the same source observation. One complete warm-prefix client consumes the ordered chain, integrity and privacy reductions. Each advantage names that complete client and its derived resource bill; conditional absolute advantages are not substituted for a single reduction. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicRecordOpaqueInitialized (Context prior)
variable {I KemSK Platform E Value : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) (selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
open RegistrationNativePlatformG3UniformRecordProgram (Sample sample after program)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind weighted_run)
open PqxdhRecordLiftCtxBills (effectBill worldBill)
variable (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform)
local notation "work" => program setup checks wire source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous

variable (samplerCoins : Nat) (samplerBound : (sample setup budget selected).IsTotalQueryBound samplerCoins)
    (allowance : Fin 14 → PqxdhRecordLiftInterface.EffectKind → Nat)
    (framed : ∀ (parameters : Sample KemSK (budget.cap 4 + budget.cap 5)) credential,
      RegistrationNativeEntropyFrame.Frame (RegistrationNativePlatformSelectiveEntropyQuery.environment (n := budget.cap 4 + budget.cap 5) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source credential parameters.seed parameters.scalar parameters.candidate (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val parameters.profile.pairs parameters.profile.publicKey parameters.profile.challenge parameters.candidate) selected.val selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (pure none)) 0 allowance)
    (reserveCoins : Nat) (reserveBounded : ∀ amount before, ((reserveFrame amount).run before).IsTotalQueryBound reserveCoins)
    (constructorCoins mlCoins : Nat)
    (constructorBound : ((PqxdhLiveServerConstruction.construct (P := Unit) setup.joint ensureInit identityIndex serverKeyId none).run ()).IsTotalQueryBound constructorCoins)
    (mlBound : (RegistrationNativeMldsa.generate source).IsTotalQueryBound mlCoins)

variable (observe : RegistrationNativeRecordPackage.View (budget.cap 4 + budget.cap 5)
    (RegistrationNativePlatformSelectiveEntropyEnvironment.State (budget.cap 4 + budget.cap 5) KemSK RegistrationNativeKemSwitchSource.Phase Platform source) Value → Bool)
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)

noncomputable def loss (hmac : PqxdhSecretInputKdf.HmacSha512) (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) : ℝ≥0∞ :=
  RegistrationNativeRecordViewCrypto.chainLoss setup codec route work budget observe hmac +
    RegistrationNativeRecordViewFullOutputCrypto.authLoss setup codec route work budget observe fallback
      (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash)
      (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .raw) +
    RegistrationNativeRecordViewCrypto.privacyLoss setup codec route work budget observe

include bounded samplerBound framed reserveBounded constructorBound mlBound in
/-- Whole-prefix source bills give coefficient one for each ordered record reduction. -/
theorem random_bound (hmac : PqxdhSecretInputKdf.HmacSha512)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source hmac)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    ENNReal.ofReal ((observe <$> RegistrationNativeRecordViewCrypto.real setup codec route work).boolDistance
      (observe <$> RegistrationNativeRecordPackage.ctx (fun _ => .random) setup codec route work)) ≤
      loss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous samplerCoins allowance reserveCoins constructorCoins mlCoins observe hmac fallback := by
  exact RegistrationNativeRecordViewFullOutputCrypto.random_bound setup codec route work budget observe
    (RegistrationNativePlatformG3UniformRecordBounds.record_bounded setup checks wire source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous)
    (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins)
    (RegistrationNativePlatformG3UniformRecordBounds.program_categories setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous samplerCoins samplerBound allowance framed reserveCoins reserveBounded constructorCoins mlCoins constructorBound mlBound)
    hmac correct fallback
/-- The exact old selected integrity client underlying this source observer's authentication loss. -/
noncomputable def integrityClient (step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget)) :
    OracleComp AdaptiveCtxReceive.ReceiveSpec Bool :=
  PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
    (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route (RegistrationNativeRecordPackage.client work)
      (RegistrationNativeRecordViewCrypto.decision observe) budget step)

/-- A separately scoped byte-budget companion for those actual selected clients. The original source-byte premise is a resource property; it is not inferred from query counts. -/
theorem validation_byte_bills (qBytes : Nat)
    (bytes : ∀ step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget),
      AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound
        (integrityClient setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous observe step)
        qBytes) :
    ∀ step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget),
      NonceAeadRandomQueryBounds.PlaintextBound
        (AdaptiveCtxFullOutputValidation.validationReduction (RawCtxUniversalDecoder.decoder (codec).frameRead)
          setup.source.crypto
          (integrityClient setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous observe step)
          (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash)).main
        (qBytes + 32) :=
  fun step => AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound
    (RawCtxUniversalDecoder.decoder (codec).frameRead) setup.source.crypto _ _ qBytes (bytes step)


/-- The concrete whole-prefix source client supplies a complete resource certificate for every exact selected integrity reduction. -/
def ValidationResources (qBytes : Nat) : Prop :=
  ∀ step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget),
    AdaptiveCtxFullOutputResourceBounds.ValidationResources (RawCtxUniversalDecoder.decoder (codec).frameRead) setup.source.crypto
      (integrityClient setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous observe step)
      (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .uniform +
        64 * RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash)
      (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash) 1
      (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .raw) qBytes

include bounded samplerBound framed reserveBounded constructorBound mlBound in
/-- The actual validation reductions carry both source and challenger sampling bills. The byte certificate is separately discharged from literal public source operands. -/
theorem validation_experiment_bills (qBytes : Nat)
    (bytes : ∀ step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget),
      AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound
        (integrityClient setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous observe step)
        qBytes) :
    ValidationResources setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous samplerCoins allowance reserveCoins constructorCoins mlCoins observe qBytes := by
  intro step
  have billed := RegistrationNativePlatformG3UniformRecordBounds.program_categories setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous samplerCoins samplerBound allowance framed reserveCoins reserveBounded constructorCoins mlCoins constructorBound mlBound
  have stepBills := PqxdhRecordLiftLaterCtx.step_bills_of setup codec route
    (RegistrationNativeRecordPackage.client work)
    (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins)
    billed (RegistrationNativeRecordViewCrypto.decision observe) 0 (RegistrationNativeRecordViewCrypto.decision_coins observe) budget step
  obtain ⟨qUniform, qPrivate, allowed, uniformBound, privateBound⟩ := stepBills.1
  have actual := PqxdhRecordLiftCtxModeBounds.decision_budgets setup.source.crypto
    (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route (RegistrationNativeRecordPackage.client work)
      (RegistrationNativeRecordViewCrypto.decision observe) budget step) qUniform qPrivate
    (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash)
    1 (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .raw)
    uniformBound privateBound stepBills.2.1 stepBills.2.2.1 stepBills.2.2.2
  have sourceUniform :
      (integrityClient setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous observe step).IsQueryBoundP
        AdaptiveCtxQueryBounds.SourceUniform
        (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .uniform +
          64 * RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash) :=
    actual.1.mono (by simpa only [Nat.add_zero] using allowed)
  exact AdaptiveCtxFullOutputResourceBounds.validation_resources (RawCtxUniversalDecoder.decoder (codec).frameRead) setup.source.crypto
    (integrityClient setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous observe step)
    (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .uniform +
      64 * RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash)
    (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .hash)
    1 (RegistrationNativePlatformG3UniformRecordBounds.bill bounds budget samplerCoins allowance reserveCoins constructorCoins mlCoins .raw) qBytes
    sourceUniform actual.2.1 actual.2.2.1 actual.2.2.2 (bytes step)

include samplerBound framed reserveBounded constructorBound mlBound in
/-- Literal public Slice inputs and actual fresh admission discharge the complete resource certificate for each exact selected reduction of the compiled public adversary. -/
theorem public_validation_resources
    (publicAdversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (publicBounded : ∀ publication, RegistrationNativeInterface.Respects budget
      (RegistrationNativePlatformPublicAdapterInterface.compile mode (publicAdversary publication))) :
    ValidationResources setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
      (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (publicAdversary publication))
      budget selected previous samplerCoins allowance reserveCoins constructorCoins mlCoins observe
      (RegistrationNativePlaintextPredicates.payloadCap bounds) :=
  validation_experiment_bills setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode _ budget publicBounded selected previous
    samplerCoins samplerBound allowance framed reserveCoins reserveBounded constructorCoins mlCoins constructorBound mlBound observe
    (RegistrationNativePlaintextPredicates.payloadCap bounds)
    (fun step => RegistrationNativePlatformG3PlaintextBudgets.public_selected_plaintextBound setup checks wire route source
      ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      bounds mode budget selected previous observe publicAdversary step)

end BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.random_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.random_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.validation_byte_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.validation_byte_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.validation_experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.validation_experiment_bills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.public_validation_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordFullOutputCrypto.public_validation_resources
