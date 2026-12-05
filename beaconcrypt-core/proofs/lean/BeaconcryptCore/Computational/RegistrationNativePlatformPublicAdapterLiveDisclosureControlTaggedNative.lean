-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative
/-! Exact trusted interpretation for the constructor/publication prefix: environment effects and original key generation are unaffected by the additive KEM reply tag. Encapsulation and decapsulation are intentionally outside this local prefix relation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
variable {n : Nat} {A : Type} (sharedTag : RootOutput) (hmac : HmacSha512)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
local notation "Trusted" => RegistrationNativeBeaconFrontend.Trusted n Unit

def Safe : (Trusted).Domain → Prop
  | .inl _ => True
  | .inr (.inr (.inl .create)) => True
  | _ => False

/-- Every allowed original trusted source leaf has the identical complete actual result/state tree. -/
theorem query (request : (Trusted).Domain) (safe : Safe request) :
    RegistrationNativeExperiment.trusted
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created source request =
    RegistrationNativeExperiment.trusted
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac) created source request := by
  cases request with
  | inl effect => rfl
  | inr request =>
    cases request with
    | inl request => cases safe
    | inr request =>
      cases request with
      | inr key => cases safe
      | inl request =>
        cases request with
        | create => rfl
        | decapsulate handle ciphertext => cases safe
        | reveal handle => cases safe

/-- All adaptive replies and every source state survive this exact prefix interpretation. -/
theorem program (work : OracleComp Trusted A) (safe : work.AllQueriesSatisfy Safe) :
    simulateQ (RegistrationNativeExperiment.trusted
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created source) work =
    simulateQ (RegistrationNativeExperiment.trusted
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac) created source) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind request next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query,
      query sharedTag hmac created request safe.1]
    congr 1
    funext reply
    exact ih reply (safe.2 reply)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.program
