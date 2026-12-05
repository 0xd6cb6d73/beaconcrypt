-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet
import BeaconcryptCore.Computational.RegistrationNativeBundleSafety
/-! The complete current bundle publication preserves all already established root positions, including its actual signing, hash, coin and writer effects. Its successful administrative advance applies only to an inactive owner; it never assigns a new established root. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundle
open BeaconcryptCore.Refinement
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationNativePlatformFrontend (Work interpret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld (PositionedWorld)
variable {n : Nat} {I KemSK P E A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "Front" => RegistrationNativePlatformGenericBundle.M source RegistrationServerRoleBackend.State (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))

def Allowed : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain → Prop
  | .inl query => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.Safe (n := n) (KemSK := KemSK) query
  | .inr _ => True

private theorem legacy_work (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (safe : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.Work work) :
    Work (Allowed (E := E) (n := n) (KemSK := KemSK))
      (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E) (n := n) (KemSK := KemSK)) work) := by
  intro owners env
  change (simulateQ (RegistrationNativePlatformGenericBundle.trustedLift (E := E) (n := n) (KemSK := KemSK)) ((work.run owners).run env)).AllQueriesSatisfy _
  have transfer {C : Type} (program : OracleComp (Trusted n KemSK) C)
      (allowed : program.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.Safe (n := n) (KemSK := KemSK))) :
      (simulateQ (RegistrationNativePlatformGenericBundle.trustedLift (E := E) (n := n) (KemSK := KemSK)) program).AllQueriesSatisfy (Allowed (E := E) (n := n) (KemSK := KemSK)) := by
    induction program using OracleComp.inductionOn with
    | pure value => exact allQueriesSatisfy_pure _ _
    | query_bind query next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at allowed
      rw [simulateQ_bind, simulateQ_spec_query]
      apply allQueriesSatisfy_bind
      · simpa only [RegistrationNativePlatformGenericBundle.trustedLift, allQueriesSatisfy_query_iff, Allowed] using allowed.1
      · exact fun reply => ih reply (allowed.2 reply)
  exact transfer _ (safe owners env)

private theorem publication_allowed (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativeBundleSafety.Allowed query) : Allowed query := by
  cases query with
  | inr query => trivial
  | inl query => cases query with
    | inr query => exact False.elim allowed
    | inl query => cases query with
      | inl coin => trivial
      | inr request => cases request <;> trivial

private theorem sample_work (draw : ProbComp A) :
    Work (Allowed (E := E) (n := n) (KemSK := KemSK))
      (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E) (n := n) (KemSK := KemSK))
        (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State) draw)) := by
  apply legacy_work
  intro owners env
  exact (RegistrationNativeBeaconPrefixSafe.sample_safe draw owners env).mono (by
    intro query allowed
    cases query with
    | inr query => trivial
    | inl query => cases query with
      | inl coin => trivial
      | inr request => cases request <;> trivial)

private theorem advance_work (owner : Nat) :
    Work (Allowed (E := E) (n := n) (KemSK := KemSK))
      (RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (E := E) (n := n) (KemSK := KemSK))
        (RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State)
          (.inr (.advanceOwner owner .initSent)))) := by
  apply legacy_work
  intro owners env
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => allQueriesSatisfy_pure _ _

/-- The actual full bundle reaches no new-root installation request, including every failed publication and writer continuation. -/
theorem program_work (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    Work (Allowed (E := E) (n := n) (KemSK := KemSK))
      (RegistrationNativePlatformGenericBundle.program (Auxiliary := RegistrationServerRoleBackend.State) E setup source index) := by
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

variable (coins : QueryImpl unifSpec (StateT P ProbComp))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
variable (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)

private theorem query_preserved (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : Allowed query) (before : Native) (previous : P)
    (result : ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × Native) × P)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support (((RegistrationNativePlatformExperiment.bundleHandler coins setup checks representation created source writer query).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins result.1.2.server.world.world.1 := by
  cases query with
  | inl query =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet.trusted setup checks representation created
      serverOrigins beaconOrigins query allowed before result.1 invariant
      (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
  | inr query =>
    simp only [RegistrationNativePlatformExperiment.bundleHandler, RegistrationNativePlatformExperiment.writer,
      StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
    obtain ⟨inner, _, rfl⟩ := supported
    exact invariant

private theorem program_preserved (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (allowed : work.AllQueriesSatisfy (Allowed (E := E) (n := n) (KemSK := KemSK)))
    (before : Native) (previous : P) (result : (A × Native) × P)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support (((simulateQ (RegistrationNativePlatformExperiment.bundleHandler coins setup checks representation created source writer) work).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins result.1.2.server.world.world.1 := by
  induction work using OracleComp.inductionOn generalizing before previous result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact invariant
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨inner, called, continued⟩ := supported
    exact ih inner.1.1 (allowed.2 inner.1.1) inner.1.2 inner.2 result
      (query_preserved coins setup checks representation created writer serverOrigins beaconOrigins query allowed.1 before previous inner invariant called) continued

/-- Actual source bundle publication preserves every established server and beacon position on the same continuous platform state. -/
theorem bundle (index : Nat) (before : Native) (previous : P)
    (result : (RustM (Option Pqxdh.Bytes) × Native) × P)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1)
    (supported : result ∈ support (((RegistrationNativePlatformExperiment.bundle coins setup checks representation created source writer index).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins result.1.2.server.world.world.1 := by
  rw [RegistrationNativePlatformFrontend.actual_bundle, StateT.run_map, StateT.run_map, support_map] at supported
  obtain ⟨output, run, rfl⟩ := supported
  rw [RegistrationNativePlatformFrontend.run_interpret, StateT.run_map, support_map] at run
  obtain ⟨inner, called, rfl⟩ := run
  exact program_preserved coins setup checks representation created writer serverOrigins beaconOrigins _
    (program_work setup index before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world)) before previous inner invariant called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundle.program_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundle.program_work

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundle.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBundle.bundle
