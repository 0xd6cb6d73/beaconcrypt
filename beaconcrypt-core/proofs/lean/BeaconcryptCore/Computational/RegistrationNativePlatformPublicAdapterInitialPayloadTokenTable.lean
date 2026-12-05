-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSdkAcceptSessions
import BeaconcryptCore.Computational.RegistrationNativePlatformSdkBuildSessions
/-! Successful public acceptance and one-use Build consumption determine token availability independently of secret token contents. Actual completion failures retain the consumed table, because completion's state type cannot replace session capabilities. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable
variable {α : Type} {n : Nat} {P Encoded : Type}

def available (sessions : List (Option α)) (handle : Nat) : Bool := (sessions[handle]?).join.isSome

def accepted (reply : RustM (Option Nat)) (before : Nat → Bool) : Nat → Bool :=
  match reply with
  | .ok (some handle) => Function.update before handle true
  | _ => before

/-- Successful retention updates exactly the returned new handle; failed accepts preserve every availability bit. -/
theorem accept_shape (before after : List (Option peer.ConsumedRegistration)) (reply : RustM (Option Nat))
    (shape : RegistrationNativePlatformSdkAcceptSessions.Shape before reply after) :
    available after = accepted reply (available before) := by
  unfold accepted
  cases reply with
  | fail error | div => exact congrArg available shape
  | ok value => cases value with
    | none => exact congrArg available shape
    | some handle =>
      obtain ⟨rfl, token, rfl⟩ := shape
      funext index
      by_cases same : index = before.length
      · subst index
        simp [available]
      · by_cases below : index < before.length
        · simp only [Function.update_of_ne same, available, List.getElem?_append_left below]
        · have outside : before.length + 1 ≤ index := by omega
          simp [available, List.getElem?_eq_none (by simpa only [List.length_append, List.length_singleton] using outside : (before ++ [some token]).length ≤ index),
            List.getElem?_eq_none (by omega : before.length ≤ index), Function.update_of_ne same]

/-- Taking a live, consumed or absent slot always makes precisely the selected availability bit false. -/
theorem take (handle : Nat) (before : RegistrationServerFrontendCompiler.State n) :
    available (RegistrationServerSdkSource.take handle before).2.sessions =
      Function.update (available before.sessions) handle false := by
  unfold RegistrationServerSdkSource.take
  cases found : before.sessions[handle]? with
  | none =>
    funext index
    by_cases same : index = handle
    · subst index
      simp [available, found]
    · simp only [Function.update_of_ne same]
  | some value => cases value with
    | none =>
      funext index
      by_cases same : index = handle
      · subst index
        simp [available, found]
      · simp only [Function.update_of_ne same]
    | some token =>
      funext index
      by_cases same : index = handle
      · subst index
        have below := (List.getElem?_eq_some_iff.mp found).1
        simp [available, below]
      · simp only [Function.update_of_ne same, available]
        rw [List.getElem?_set_ne (Ne.symm same)]

/-- Every actual SDK Build consumes its public token bit before conversion, pin, sealing, signing, writer or installation failure. -/
theorem build (coins : QueryImpl unifSpec (StateT P ProbComp)) (reserve : StateT P ProbComp Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationServerFrontendCompiler.State n) (previous : P)
    (result : (RustM (Option (U64 × Encoded)) × RegistrationServerFrontendCompiler.State n) × P)
    (supported : result ∈ support
      (((RegistrationNativePlatformCompletionSdk.build
        (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reserve)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins) finish handle application).run before).run previous)) :
    available result.1.2.sessions = Function.update (available before.sessions) handle false := by
  rw [← take handle before]
  unfold RegistrationNativePlatformCompletionSdk.build at supported
  dsimp only [StateT.run] at supported
  cases selected : RegistrationServerSdkSource.take handle before with
  | mk optional current =>
    cases optional with
    | none =>
      simp only [selected] at supported
      change result ∈ support (pure ((.ok none, current), previous)) at supported
      rw [mem_support_pure_iff] at supported
      cases supported
      rfl
    | some token =>
      cases application with
      | none =>
        simp only [selected] at supported
        change result ∈ support (pure ((.ok none, current), previous)) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        rfl
      | some application =>
        simp only [selected] at supported
        have kept := RegistrationNativePlatformSdkBuildSessions.complete coins reserve finish token application current previous result supported
        exact congrArg available kept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.accept_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.accept_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.take

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable.build
