-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls
/-! Initial-payload freshness is computed from the accepted deterministic witness of the original physical output. It retains the original pre-Build J event, structurally protects the actual recipient KEM and linked Server token, and byte-protects exactly the root, both initial halves and first record key. Terminal failures retain eligibility and use the original public default guess. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note tick)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P Value : Type} {source : RegistrationNativeMldsa.Source}
/-- Private actual challenged Build/session, linked Server token, genuine Beacon owner and reached root material. -/
abbrev Witness := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness
/-- The unchanged original complete initial-payload source outcome with its retained read and source receipts. -/
abbrev Output := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Output
/-- The deterministic accepted source decoder, evaluated on the original physical output even if Build fails or diverges. -/
noncomputable def witness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) : Option (Witness budget) :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness crypto wire budget output
/-- The exact original cumulative read history; earlier successful disclosures survive later erasure and failure. -/
def history (output : Output n source KemSK R P Value) : History source KemSK :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.apiHistory output.2.2.1
private noncomputable def recordWitness {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget :=
  ⟨⟨w.session, .serverToBeacon, ⟨0, by unfold RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound; omega⟩⟩,
    w.owner, [w.token], w.blocked⟩
/-- Every returned secret must avoid the actual recipient KEM field and linked token root/input addresses. -/
def StructFresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh (recordWitness w) h
/-- Initial-payload freshness combines structural KEM/token protection with the exact four-value byte gate. -/
def InitialFresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK) : Prop :=
  StructFresh w h ∧ RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh w.blocked [] h
open Classical in
/-- Original J and actual KEM-partnered private witness plus initial-key freshness define eligibility, independently of later source success. -/
noncomputable def eligible (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) : Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto.crypto (RegistrationNativeWire.ledgerCodec wire)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1) &&
    decide (∃ w, witness crypto wire budget output = some w ∧ InitialFresh w (history output))
/-- Correct guessing uses the original finalGuess default on failure or divergence while keeping the complete eligibility event. -/
noncomputable def eligibleCorrect (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (guess : Value → Bool) (bit : Bool)
    (output : Output n source KemSK R P Value) : Bool :=
  eligible crypto wire budget output && RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.correct guess bit output.1
/-- The event is exactly original pre-Build J together with a source witness and initial freshness; no successful Build or Finish condition is added. -/
theorem eligible_iff (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) :
    eligible crypto wire budget output = true ↔
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto.crypto (RegistrationNativeWire.ledgerCodec wire)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1) = true ∧
      ∃ w, witness crypto wire budget output = some w ∧ InitialFresh w (history output) := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq]
/-- Every eligible source witness blocks exactly the reached root, actual initialization halves and the Server-to-Beacon initial record key. -/
theorem witness_blocked (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) :
    w.blocked = RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks crypto w.root :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_blocked crypto wire budget output w found
/-- Changing only the outer return constructor does not erase the frozen challenge, witness or read history. -/
theorem eligible_outcome (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (output : Output n source KemSK R P Value)
    (outcome : RustM (Value × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)) :
    eligible crypto wire budget (outcome, output.2) = eligible crypto wire budget output := rfl
/-- An outer source failure keeps eligibility and is guessed using the original fixed false default. -/
theorem eligibleCorrect_failure (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (guess : Value → Bool) (bit : Bool)
    (output : Output n source KemSK R P Value) (error : Error) :
    eligibleCorrect crypto wire budget guess bit (.fail error, output.2) =
      (eligible crypto wire budget output && decide (false = bit)) := rfl
/-- Divergence uses the same default guess and retains the frozen initial-payload eligibility event. -/
theorem eligibleCorrect_divergence (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (guess : Value → Bool) (bit : Bool)
    (output : Output n source KemSK R P Value) :
    eligibleCorrect crypto wire budget guess bit (.div, output.2) =
      (eligible crypto wire budget output && decide (false = bit)) := rfl
omit material platform ed in
/-- Public steps do not forget initial freshness. -/
theorem initialFresh_tick {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK) :
    InitialFresh w (tick h) ↔ InitialFresh w h :=
  RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_tick (recordWitness w) h
omit material platform ed in
/-- A read returning none leaves both the structural and byte gates unchanged. -/
theorem initialFresh_rejected {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget)
    (h : History source KemSK) (request : Request) : InitialFresh w (note request none h) ↔ InitialFresh w h :=
  RegistrationNativePlatformPublicAdapterLiveFsEventControls.rejected_read_fresh (recordWitness w) h request
omit material platform ed in
/-- The actual recipient's live KEM read always breaks structural freshness if a value is returned. -/
theorem initialFresh_kem_not_fresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget)
    (h : History source KemSK) (secret : Secret source KemSK) :
    ¬ InitialFresh w (note (.beacon w.owner .kem) (some secret) h) :=
  RegistrationNativePlatformPublicAdapterLiveFsEventControls.kem_read_not_fresh (recordWitness w) h secret
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.history
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.StructFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.StructFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness_blocked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_outcome
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect_failure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect_divergence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_tick
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_rejected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_kem_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_kem_not_fresh
