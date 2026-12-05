-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate
import BeaconcryptCore.Computational.RegistrationNativeBundleSafety
/-! The entire actual stateful Bundle callback is unchanged by the additive KEM tag. Its complete source prefix is derived to use only unchanged environment effects, coin draws and the actual writer; every refused/failed branch remains joint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationNativePlatformFrontend (Work interpret)
variable {n : Nat} {I A : Type} {base : OracleSpec I}
def Allowed : (RegistrationNativePlatformGenericBundle.Spec Unit n Unit).Domain → Prop
  | .inl query => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.Safe query
  | .inr _ => True
private theorem legacy_work (work : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A)
    (safe : RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.Work work) :
    Work (Allowed (n := n))
      (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := Unit) (n := n) (KemSK := Unit)) work) := by
  intro owners env
  change (simulateQ (RegistrationNativePlatformGenericBundle.trustedLift (E := Unit) (n := n) (KemSK := Unit)) ((work.run owners).run env)).AllQueriesSatisfy _
  have transfer {C : Type} (program : OracleComp (Trusted n Unit) C)
      (allowed : program.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.Safe (n := n))) :
      (simulateQ (RegistrationNativePlatformGenericBundle.trustedLift (E := Unit) (n := n) (KemSK := Unit)) program).AllQueriesSatisfy (Allowed (n := n)) := by
    induction program using OracleComp.inductionOn with
    | pure value => exact allQueriesSatisfy_pure _ _
    | query_bind query next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at allowed
      rw [simulateQ_bind, simulateQ_spec_query]
      apply allQueriesSatisfy_bind
      · simpa only [RegistrationNativePlatformGenericBundle.trustedLift, allQueriesSatisfy_query_iff, Allowed] using allowed.1
      · exact fun reply => ih reply (allowed.2 reply)
  exact transfer _ (safe owners env)

private theorem publication_allowed (query : (RegistrationNativePlatformGenericBundle.Spec Unit n Unit).Domain)
    (allowed : RegistrationNativeBundleSafety.Allowed query) : Allowed query := by
  cases query with
  | inr query => trivial
  | inl query => cases query with
    | inr query => exact False.elim allowed
    | inl query => cases query with
      | inl coin => trivial
      | inr request => cases request <;> trivial

private theorem sample_work (draw : ProbComp A) :
    Work (Allowed (n := n))
      (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := Unit) (n := n) (KemSK := Unit))
        (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := Unit) (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State) draw)) := by
  apply legacy_work
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.sample_work draw

private theorem advance_work (owner : Nat) :
    Work (Allowed (n := n))
      (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := Unit) (n := n) (KemSK := Unit))
        (RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := Unit) (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State)
          (.inr (.advanceOwner owner .initSent)))) := by
  apply legacy_work
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.effect_work _ trivial

/-- The actual full bundle reaches no new-root installation request, including every failed publication and writer continuation. -/
theorem program_work (setup : PqxdhServerAuthExperiment.Setup base Unit) (index : Nat) :
    Work (Allowed (n := n))
      (RegistrationNativePlatformGenericBundle.program (Auxiliary := RegistrationServerRoleBackend.State) Unit setup source index) := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  apply RegistrationNativePlatformFrontend.bind_work _ _ _ (fun _ _ => allQueriesSatisfy_pure _ _)
  intro owners
  cases selected : owners[index]? with
  | none => exact RegistrationNativePlatformFrontend.pure_work _ _
  | some owner =>
    dsimp only
    cases owner.phase <;> dsimp only <;> try exact RegistrationNativePlatformFrontend.pure_work _ _
    all_goals
      apply RegistrationNativePlatformFrontend.bind_work _ _ _
      · first | exact RegistrationNativePlatformFrontend.pure_work _ _ | exact sample_work _
      intro scalar
      apply RegistrationNativePlatformFrontend.bind_work _ _ _
      · intro localOwners environment
        exact (RegistrationNativeBundleSafety.publication_safe setup index owner scalar localOwners environment).mono publication_allowed
      intro published
      cases published with
      | fail error | div => exact RegistrationNativePlatformFrontend.pure_work _ _
      | ok result => cases result with
        | Err error => exact RegistrationNativePlatformFrontend.pure_work _ _
        | Ok finished =>
          apply RegistrationNativePlatformFrontend.bind_work _ _ _
          · apply legacy_work
            intro localOwners environment
            exact allQueriesSatisfy_pure _ _
          intro unused
          exact RegistrationNativePlatformFrontend.bind_work _ _ _ (advance_work owner.worldOwner)
            (fun _ => RegistrationNativePlatformFrontend.pure_work _ _)


variable (sharedTag : RootOutput) (hmac : HmacSha512)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "writer" => RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets

/-- The actual stateful source Bundle interpreter agrees at every internally permitted leaf. -/
theorem query (q : (RegistrationNativePlatformGenericBundle.Spec Unit n Unit).Domain) (safe : Allowed q) :
    RegistrationNativePlatformExperiment.bundleHandler coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created source writer q =
    RegistrationNativePlatformExperiment.bundleHandler coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac) created source writer q := by
  cases q with
  | inr q => rfl
  | inl q =>
    unfold RegistrationNativePlatformExperiment.bundleHandler RegistrationNativePlatformExperiment.trusted
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedNative.query sharedTag hmac created q safe]

/-- Complete adaptive source interpretation retains actual writer refusals, platform state and native state. -/
theorem program (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec Unit n Unit) A)
    (safe : work.AllQueriesSatisfy Allowed) :
    simulateQ (RegistrationNativePlatformExperiment.bundleHandler coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created source writer) work =
    simulateQ (RegistrationNativePlatformExperiment.bundleHandler coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) checks
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac) created source writer) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind q next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query,
      query sharedTag hmac created q safe.1]
    congr 1
    funext reply
    exact ih reply (safe.2 reply)

/-- The literal configured Bundle callback preserves the whole original source tree, with no supplied run or safety equation. -/
theorem typed_bundle (owned : RegistrationNativeMldsa.Credential source) (index : Nat) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation (n := n) sharedTag hmac created owned
      (.inr (.bundle index)) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.implementation hmac created owned
      (.inr (.bundle index)) := by
  change RegistrationNativePlatformExperiment.bundle coins _ _ _ _ _ writer index =
    RegistrationNativePlatformExperiment.bundle coins _ _ _ _ _ writer index
  funext before
  unfold RegistrationNativePlatformExperiment.bundle
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.bundle_program]
  rw [program sharedTag hmac created _
    (program_work (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) index
      before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world))]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.program_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.program_work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle
