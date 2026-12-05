-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSelectivePlaintextPredicates
import BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformRecordProgram
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds
/-! The complete original warm G3 client has source-derived plaintext budgets. Its private sampler is retained, and each exact selected integrity client inherits the public Slice/admitted-fresh cap. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets
open PqxdhServerAuthExperiment (Setup Checks)
open BeaconcryptCore.Refinement
open RegistrationNativePlaintextPredicates
open RegistrationNativePlatformPublicAdapterPlaintextBudgets (InputBound)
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

variable (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform)
local notation "work" => RegistrationNativePlatformG3UniformRecordProgram.program setup checks wire source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous

/-- The actual warm-prefix client preserves every original public/test/fresh source message-size certificate. -/
theorem program_worldBound (maximum : Nat) (freshCap : bounds.max ≤ maximum)
    (bounded : ∀ publication, (adversary publication).AllQueriesSatisfy (InputBound maximum)) :
    (work).AllQueriesSatisfy (WorldBound maximum) := by
  unfold RegistrationNativePlatformG3UniformRecordProgram.program
  refine allQueriesSatisfy_bind (coins_worldBound maximum _) ?_
  intro parameters
  exact RegistrationNativePlatformSelectivePlaintextPredicates.referenceProgram_worldBound setup checks wire source
    parameters.seed parameters.scalar parameters.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val parameters.profile.pairs parameters.profile.publicKey parameters.profile.challenge parameters.candidate)
    selected.val selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer maximum
    ensureInit identityIndex serverKeyId previous _ bounds freshCap mode adversary bounded
/-- The exact source compiler supplies its universal cap for every public adversary, without an added caller plaintext-size premise. -/
theorem public_program_worldBound
    (publicAdversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value) :
    (RegistrationNativePlatformG3UniformRecordProgram.program setup checks wire source ensureInit identityIndex serverKeyId selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
      (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (publicAdversary publication))
      budget selected previous).AllQueriesSatisfy (WorldBound (payloadCap bounds)) :=
  program_worldBound setup checks wire source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode _ budget selected previous
    (payloadCap bounds) (Nat.le_max_right _ _) (fun publication =>
      (RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded mode (publicAdversary publication)).mono
        (fun query fits => inputBound_mono (Nat.le_max_left _ _) query fits))

local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
variable (observe : RegistrationNativeRecordPackage.View (budget.cap 4 + budget.cap 5)
    (RegistrationNativePlatformSelectiveEntropyEnvironment.State (budget.cap 4 + budget.cap 5)
      KemSK RegistrationNativeKemSwitchSource.Phase Platform source) Value → Bool)

/-- The actual selected source client in the G3 authentication loss receives the derived cap. -/
theorem selected_plaintextBound (maximum : Nat) (freshCap : bounds.max ≤ maximum)
    (bounded : ∀ publication, (adversary publication).AllQueriesSatisfy (InputBound maximum))
    (step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget)) :
    AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound
      (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
        (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route (RegistrationNativeRecordPackage.client work)
          (RegistrationNativeRecordViewCrypto.decision observe) budget step)) maximum := by
  apply PqxdhRecordLiftPlaintextPredicates.selected_plaintextBound maximum setup codec route _ _ 0
    (RegistrationNativeRecordViewCrypto.decision_coins observe) budget step
  apply PqxdhRecordLiftPlaintextPredicates.cbor_client_worldBound
  rw [AllQueriesSatisfy, isQueryBound_map_iff]
  exact program_worldBound setup checks wire source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous
    maximum freshCap bounded

/-- Public Slice admission and actual fresh-message admission discharge the byte budget of every exact selected G3 client. -/
theorem public_selected_plaintextBound
    (publicAdversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget)) :
    AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound
      (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
        (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route
          (RegistrationNativeRecordPackage.client
            (RegistrationNativePlatformG3UniformRecordProgram.program setup checks wire source ensureInit identityIndex serverKeyId selectedAccept
              view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
              (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (publicAdversary publication))
              budget selected previous))
          (RegistrationNativeRecordViewCrypto.decision observe) budget step)) (payloadCap bounds) :=
  selected_plaintextBound setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode _ budget selected previous observe
    (payloadCap bounds) (Nat.le_max_right _ _) (fun publication =>
      (RegistrationNativePlatformPublicAdapterPlaintextBudgets.compile_inputs_bounded mode (publicAdversary publication)).mono
        (fun query fits => inputBound_mono (Nat.le_max_left _ _) query fits)) step

/-- The concrete new validation adversary for a public source client pays the derived source bytes plus its fixed 32-byte validation. -/
theorem public_validation_plaintextBound (qHash : Nat)
    (publicAdversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (step : Fin (PqxdhRecordLiftIdeal.hops (budget.cap 4 + budget.cap 5) budget)) :
    NonceAeadRandomQueryBounds.PlaintextBound
      (AdaptiveCtxFullOutputValidation.validationReduction (RawCtxUniversalDecoder.decoder (codec).frameRead) setup.source.crypto
        (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
          (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route
            (RegistrationNativeRecordPackage.client
              (RegistrationNativePlatformG3UniformRecordProgram.program setup checks wire source ensureInit identityIndex serverKeyId selectedAccept
                view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
                (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (publicAdversary publication))
                budget selected previous))
            (RegistrationNativeRecordViewCrypto.decision observe) budget step)) qHash).main
      (payloadCap bounds + 32) :=
  AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound _ _ _ _ _
    (public_selected_plaintextBound setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode budget selected previous observe publicAdversary step)

end BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.program_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.program_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.public_program_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.public_program_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.selected_plaintextBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.selected_plaintextBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.public_selected_plaintextBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.public_selected_plaintextBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.public_validation_plaintextBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformG3PlaintextBudgets.public_validation_plaintextBound
