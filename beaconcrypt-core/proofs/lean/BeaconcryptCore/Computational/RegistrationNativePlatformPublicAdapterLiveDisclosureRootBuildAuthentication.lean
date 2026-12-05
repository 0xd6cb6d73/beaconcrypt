-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology
/-! Actual Build openings retain their exact source session handle, optional current consumed registration and historical authentication receipt at the unique actual source ordinal. Selection uses occurrence/handle lookup, never root equality or a postkernel inverse. Failed and absent-token Build attempts are recorded too. All data is private proof instrumentation; no captured source token or authentication object is a public live-read reply. Source installed-birth coverage is established separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

structure Captured where
  session : Nat
  token : Option peer.ConsumedRegistration
  authentication : Option RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt

structure State where
  authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.State
  builds : Nat → Option Captured

def empty : State := ⟨RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty, fun _ => none⟩

def capture (handle : Nat) (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P) (before : State) : Captured :=
  ⟨handle, (stored.tokens handle).map (·.registration), before.authentication.tokens handle⟩

noncomputable def step (event : Event n KemSK R P) (before : State) : State :=
  let updated := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.step event before.authentication
  let builds := match event with
    | .opened (.inl (.inr (.build handle _))) stored =>
        Function.update before.builds (before.authentication.position + 1) (some (capture handle stored before))
    | _ => before.builds
  ⟨updated, builds⟩

noncomputable def scan (events : Log n KemSK R P) (before : State := empty) : State :=
  events.foldl (fun current event => step event current) before

/-- Every original source event advances exactly the existing authentication fold; the private Build capture adds no source or authentication event. -/
theorem step_authentication (event : Event n KemSK R P) (before : State) :
    (step event before).authentication = RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.step event before.authentication := rfl

/-- Build metadata and source authentication chronology compose on exactly the same literal tape, with no separate clock or replay. -/
theorem scan_authentication (events : Log n KemSK R P) (before : State) :
    (scan events before).authentication = RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan events before.authentication := by
  induction events generalizing before with
  | nil => rfl
  | cons event rest ih => exact ih (step event before)

/-- The exact capture fold respects every actual chronological tape prefix. -/
theorem scan_append (first later : Log n KemSK R P) (before : State) :
    scan (first ++ later) before = scan later (scan first before) := List.foldl_append

/-- An actual Build opening records the literal source session/token and same prior Auth slot before any token consumption, source failure or publication. -/
theorem opened_build (handle : Nat) (application : Option (Slice U8))
    (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P) (before : State) :
    step (.opened (.inl (.inr (.build handle application))) stored) before =
      ⟨{before.authentication with position := before.authentication.position + 1},
        Function.update before.builds (before.authentication.position + 1) (some (capture handle stored before))⟩ := rfl

/-- The private occurrence entry retains literal optional token absence and the exact historical handle; no root/credential equality chooses an authentication. -/
theorem captured_build (handle : Nat) (application : Option (Slice U8))
    (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P) (before : State) :
    (step (.opened (.inl (.inr (.build handle application))) stored) before).builds
      (before.authentication.position + 1) = some ⟨handle, (stored.tokens handle).map (·.registration), before.authentication.tokens handle⟩ := by
  rw [opened_build]
  exact Function.update_self _ _ _

/-- Source stages preserve the entire original Build occurrence map and actual Auth fold. -/
theorem stage (actual : RegistrationNativePlatformPublicAdapterSourceTrace.Stage) (before : State) :
    step (.stage actual : Event n KemSK R P) before = before := rfl

/-- Original source closings, including failed Build/Finish and successful Accept, cannot erase any prior captured Build opening. -/
theorem close_builds (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (backend : RegistrationNativePlatformSdkReification.Backend n KemSK × P) (before : State) :
    (step (.closed query reply backend) before).builds = before.builds := rfl

private theorem close_position (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.State) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close query reply before).position = before.position := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close
  repeat' first | rfl | split

/-- Every actual source event has monotone callback position; only openings advance it. -/
theorem step_position (event : Event n KemSK R P) (before : State) :
    before.authentication.position ≤ (step event before).authentication.position := by
  cases event with
  | opened query stored => simp only [step_authentication, RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.step]; omega
  | stage actual => exact Nat.le_refl _
  | closed query reply backend =>
    change before.authentication.position ≤ (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.close query reply before.authentication).position
    rw [close_position]

/-- Later actual source openings occupy fresh callback ordinals and leave every earlier exact Build association unchanged. -/
theorem step_retained (event : Event n KemSK R P) (before : State) (ordinal : Nat)
    (earlier : ordinal ≤ before.authentication.position) : (step event before).builds ordinal = before.builds ordinal := by
  cases event with
  | stage actual => rfl
  | closed query reply backend => rfl
  | opened query stored =>
    cases query with
    | inr refused => rfl
    | inl core => cases core with
      | inl coin => rfl
      | inr command => cases command with
        | build handle application =>
          change Function.update before.builds (before.authentication.position + 1) _ ordinal = _
          exact Function.update_of_ne (by omega) _ _
        | _ => rfl

/-- The exact source registration/authentication occurrence survives an arbitrary future source schedule, including consumed tokens, root aliases and new sessions. -/
theorem scan_retained (events : Log n KemSK R P) (before : State) (ordinal : Nat)
    (earlier : ordinal ≤ before.authentication.position) : (scan events before).builds ordinal = before.builds ordinal := by
  induction events generalizing before with
  | nil => rfl
  | cons event rest ih =>
    exact (ih (step event before) (le_trans earlier (step_position event before))).trans (step_retained event before ordinal earlier)

/-- Every actual Build/Finish/publication stage list is neutral for the original captured opening and authentication state; hash/sign/firstRecord observations are all retained in the source tape. -/
theorem scan_stages (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage) (before : State) :
    scan (stages.map (Event.stage (n := n) (KemSK := KemSK) (R := R) (P := P))) before = before := by
  induction stages with
  | nil => rfl
  | cons first later ih => exact ih

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.opened_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.opened_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.captured_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.captured_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.close_builds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.close_builds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.step_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan_stages
