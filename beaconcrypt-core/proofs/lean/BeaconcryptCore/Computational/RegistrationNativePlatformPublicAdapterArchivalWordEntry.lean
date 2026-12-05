-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement
/-! Actual Server/Beacon agreement admission initializes the executable opaque-word driver with the literal zero transient slot. The source replay, identity and binding checks remain literal; no successful-admission premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement

def literal (value : Array Std.U8 32#usize) : Word := .literal ⟨absBytes value, by simp⟩

/-- A retained literal word evaluates to its complete actual source array. -/
theorem literal_eval (candidate : PqxdhKemIndCca.MlKemSharedSecret) (value : Array Std.U8 32#usize) :
    PqxdhRootTableInitialization.rootArray ((literal value).eval candidate) = value := by
  apply Subtype.ext
  exact (absBytes_inj_iff _ _).mp (PqxdhRootTableInitialization.rootArray_bytes _)

def initial : Word := literal zero

def server (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) : OracleComp Spec (RustM Frame) :=
  continueWith (advance initial (agreement.begin_server_agreement control status authenticated)) (drive 9)

def beacon (authenticated : registration.AuthenticatedResponse) : OracleComp Spec (RustM Frame) :=
  continueWith (advance initial (agreement.begin_beacon_agreement authenticated)) (drive 9)

/-- Actual Server replay admission starts with the same literal zero transient slot, including the consumed-registration rejection. -/
theorem server_initial (candidate : PqxdhKemIndCca.MlKemSharedSecret) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) :
    RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
      (PqxdhRootTableInitialization.rootArray (initial.eval candidate)) <$>
        agreement.begin_server_agreement control status authenticated =
          agreement.begin_server_agreement control status authenticated := by
  simp only [initial, literal_eval]
  cases status <;> rfl

/-- Actual Beacon binding admission retains every rejected identity/pin branch and the same zero-initialized agreement state. -/
theorem beacon_initial (candidate : PqxdhKemIndCca.MlKemSharedSecret) (authenticated : registration.AuthenticatedResponse) :
    RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
      (PqxdhRootTableInitialization.rootArray (initial.eval candidate)) <$>
        agreement.begin_beacon_agreement authenticated = agreement.begin_beacon_agreement authenticated := by
  by_cases identifier : authenticated.control.expected_server_binding.identity_key_id.val =
    authenticated.binding.server_pin.binding.identity_key_id.val
  all_goals by_cases key : absBytes authenticated.control.expected_server_binding.identity_public_key =
    absBytes authenticated.binding.server_pin.binding.identity_public_key
  all_goals simp [initial, literal_eval, agreement.begin_beacon_agreement,
    registration.AuthenticatedResponse.into_parts, pqxdh.BeaconInitSent.impl.expected_server_binding,
    session.CompletedRegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
    core.Array.Insts.CoreCmpPartialEqArray.ne, array_eq_abs, pqxdh.beacon_abort_init,
    agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, identifier, key]
  all_goals rfl

private theorem admission_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (fuel : Nat)
    (result : RustM agreement.AgreementEffect) (word : Word)
    (same : RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
      (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> result = result) :
    observe <$> (simulateQ (realize candidate)
      (RegistrationAgreementExecutor.continueWith result (RegistrationAgreementExecutor.drive fuel))).run word =
      outcome candidate <$> continueWith (advance word result) (drive fuel) := by
  cases result with
  | fail error | div => rfl
  | ok phase =>
    have evaluated : evaluate candidate ⟨phase, word⟩ = phase := RustM.ok.inj same
    change observe <$> (simulateQ (realize candidate) (RegistrationAgreementExecutor.drive fuel phase)).run word =
      outcome candidate <$> drive fuel ⟨phase, word⟩
    simpa only [evaluated] using drive_realize candidate fuel ⟨phase, word⟩

/-- Actual complete Server agreement admission and execution are represented without a candidate parameter in the executable client. -/
theorem server_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) :
    observe <$> (simulateQ (realize candidate) (RegistrationAgreementExecutor.server control status authenticated)).run initial =
      outcome candidate <$> server control status authenticated :=
  admission_realize candidate 9 _ initial (server_initial candidate control status authenticated)

/-- Actual complete Beacon agreement admission and execution retain the same source identity checks in the opaque-word representation. -/
theorem beacon_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (authenticated : registration.AuthenticatedResponse) :
    observe <$> (simulateQ (realize candidate) (RegistrationAgreementExecutor.beacon authenticated)).run initial =
      outcome candidate <$> beacon authenticated :=
  admission_realize candidate 9 _ initial (beacon_initial candidate authenticated)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.literal_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.literal_eval

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_realize
