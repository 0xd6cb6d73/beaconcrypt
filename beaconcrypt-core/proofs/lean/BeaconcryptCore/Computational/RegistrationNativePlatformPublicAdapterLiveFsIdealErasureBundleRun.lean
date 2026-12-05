-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBundle

/-! The actual Bundle controller internally restricts its callbacks to the original coin, hash, owner advance and writer requests. This local syntactic discharge supports the original changing Native/platform interpreter without a caller query or frame certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual Bundle publication calls exactly these callback families. -/
def BundleQueryAllowed {E : Type} : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain → Prop
  | .inl (.inl (.inl _)) => True
  | .inl (.inl (.inr (.hash _))) => True
  | .inl (.inl (.inr (.advanceOwner _ _))) => True
  | .inr _ => True
  | _ => False

/-- Lifting an actual allowed computation changes only the detached owner coordinate. -/
theorem bundle_lift_queries {E A : Type} (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (safe : work.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK))) (owners : List (OwnerViewType n source P)) :
    ((StateT.lift work : StateT (List (OwnerViewType n source P))
      (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) A).run owners).AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  simp only [StateT.run_lift, bind_pure_comp]
  exact (finish_queries_map_iff _ _ _).mpr safe

/-- The original outgoing Bundle callback emits only its literal public hash request; signature history changes are local. -/
theorem bundle_outgoing_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (identity : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationBeaconInitExecutor.Spec.Domain) (owners : List (OwnerViewType n source P)) :
    ((erasedBundleOutgoing (n := n) (source := source) (P := P) (E := E) setup index identity query).run owners).AllQueriesSatisfy
      (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl query => cases query with
    | hash request =>
        apply bundle_lift_queries
        exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | sign request payload digest => exact allQueriesSatisfy_pure _ _
  | inr request =>
      classical
      unfold erasedBundleOutgoing
      dsimp only
      split <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      all_goals exact allQueriesSatisfy_pure _ _

/-- The exact Init encoder emits only its original writer calls, retaining all writer branches. -/
theorem bundle_encoder_queries {E : Type} (view : registration.InitView) (owners : List (OwnerViewType n source P)) :
    ((erasedBundleEncoder (n := n) (source := source) (P := P) (E := E) (KemSK := KemSK) view).run owners).AllQueriesSatisfy
      (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  apply bundle_lift_queries
  apply finish_queries_simulate
  intro query
  exact (allQueriesSatisfy_query_iff _ _).mpr trivial

/-- The complete original publication obtains its callback restriction from its actual outgoing and encoder definitions. -/
theorem bundle_publication_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (identity : PqxdhJointIdentity.IdentitySeed)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin) (owners : List (OwnerViewType n source P)) :
    ((RegistrationNativePlatformBeaconPublication.begin
      (erasedBundleOutgoing (n := n) (source := source) (P := P) (E := E) setup index identity)
      erasedBundleEncoder control inputs coins pin).run owners).AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  let handler : QueryImpl BundlePublicationSpec
      (StateT (List (OwnerViewType n source P)) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)))
    | .inl query => erasedBundleOutgoing setup index identity query
    | .inr view => erasedBundleEncoder view
  have leaf (query : BundlePublicationSpec.Domain) (owners : List (OwnerViewType n source P)) :
      ((handler query).run owners).AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
    cases query with
    | inl query => exact bundle_outgoing_queries setup index identity query owners
    | inr view => exact bundle_encoder_queries view owners
  let work : OracleComp BundlePublicationSpec _ := RegistrationNativePlatformBeaconPublication.begin
    (fun query => liftM (BundlePublicationSpec.query (.inl query)))
    (fun view => liftM (BundlePublicationSpec.query (.inr view))) control inputs coins pin
  have actual := finish_queries_state (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) handler leaf work owners
  simpa only [work, RegistrationNativePlatformBeaconPublication.begin_interpret, simulateQ_spec_query, handler] using actual

/-- Every original scalar draw has the actual coin-query restriction, with its whole reached owner coordinate retained. -/
theorem bundle_coin_queries {E A : Type} (work : ProbComp A) (owners : List (OwnerViewType n source P)) :
    ((simulateQ (fun query => StateT.lift (m := OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
      (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inl (.inl (.inl query)))))) work).run owners).AllQueriesSatisfy
      (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  apply finish_queries_state
  intro query current
  apply bundle_lift_queries
  exact (allQueriesSatisfy_query_iff _ _).mpr trivial

/-- The complete kept Bundle controller internally supplies the exact restriction for every reply and phase. -/
theorem erased_bundle_program_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (owners : List (OwnerViewType n source P)) :
    ((erasedBundleProgram (n := n) (source := source) (P := P) (E := E) setup index).run owners).AllQueriesSatisfy
      (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  unfold erasedBundleProgram
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => exact allQueriesSatisfy_pure _ _
  | some owner =>
      dsimp only
      cases chosen : viewedBundleChoice (n := n) (source := source) (P := P) owner with
      | none => exact allQueriesSatisfy_pure _ _
      | some supplied =>
          cases supplied with
          | none =>
              simp only [StateT.run_bind]
              apply allQueriesSatisfy_bind (bundle_coin_queries _ owners)
              rintro ⟨oneTime, current⟩
              apply allQueriesSatisfy_bind
                (bundle_publication_queries setup index _ _ _ _ _ current)
              rintro ⟨published, reached⟩
              cases published with
              | fail error => exact allQueriesSatisfy_pure _ _
              | div => exact allQueriesSatisfy_pure _ _
              | ok result =>
                  cases result with
                  | Err previous => exact allQueriesSatisfy_pure _ _
                  | Ok finished =>
                      simp only [StateT.run_bind, StateT.run_modify, StateT.run_lift, StateT.run_pure,
                        pure_bind, bind_assoc]
                      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial)
                        (fun _ => allQueriesSatisfy_pure _ _)
          | some oneTime =>
              simp only [StateT.run_bind]
              apply allQueriesSatisfy_bind
                (bundle_publication_queries setup index _ _ _ _ _ owners)
              rintro ⟨published, reached⟩
              cases published with
              | fail error => exact allQueriesSatisfy_pure _ _
              | div => exact allQueriesSatisfy_pure _ _
              | ok result =>
                  cases result with
                  | Err previous => exact allQueriesSatisfy_pure _ _
                  | Ok finished =>
                      simp only [StateT.run_bind, StateT.run_modify, StateT.run_lift, StateT.run_pure,
                        pure_bind, bind_assoc]
                      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial)
                        (fun _ => allQueriesSatisfy_pure _ _)

/-- The actual original Bundle program gets its callback restriction internally from the proved same free computation. -/
theorem actual_bundle_program_queries {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (direction : Direction) (position : Nat)
    (before : Native n source P) (owners : RegistrationNativeBeaconFrontend.State source) :
    ((BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners).AllQueriesSatisfy
      (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)) := by
  have actual := erased_bundle_program_queries (E := E) setup index (projectedOwners direction position before owners)
  rw [← bundle_program_view setup index direction position before owners] at actual
  exact (finish_queries_map_iff _ _ _).mp actual

/-- The actual Bundle query restriction is carried by the internal query type, not a final caller certificate. -/
abbrev BundleRestrictedSpec (E : Type) (n : Nat) (KemSK : Type) :
    OracleSpec {query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain //
      BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK) query} :=
  fun query => (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query.1

/-- Execute precisely the original reachable Bundle callbacks on the entering kept Word state. -/
noncomputable def erasedBundleRestricted {E : Type}
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl (BundleRestrictedSpec E n KemSK) (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) := fun query => by
  rcases query with ⟨query, allowed⟩
  cases query with
  | inr request => exact erasedPlatformWork (source := source) (writer request)
  | inl query => cases query with
    | inr kem => exact False.elim allowed
    | inl effect => cases effect with
      | inl coin => exact erasedBeaconCoins (source := source) coin
      | inr capability => cases capability with
        | hash bytes => exact erasedHashWord (source := source) bytes
        | advanceOwner owner phase => exact erasedAdvanceWord (source := source) owner phase
        | peerPresent _ => exact False.elim allowed
        | ownerPresent _ => exact False.elim allowed
        | appendOwner _ _ _ => exact False.elim allowed
        | installServer _ _ _ => exact False.elim allowed
        | installBeacon _ _ _ => exact False.elim allowed

/-- Every internally restricted original Bundle callback retains its same reply and complete reached Word/P view. -/
theorem bundle_callback_view {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (direction : Direction) (position : Nat) (query : (BundleRestrictedSpec E n KemSK).Domain)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query.1).run before =
      (erasedBundleRestricted (source := source) writer query).run (slotView direction position before) := by
  rcases query with ⟨query, allowed⟩
  cases query with
  | inr request => exact platform_work_view direction position (writer request) before
  | inl query => cases query with
    | inr kem => exact False.elim allowed
    | inl effect => cases effect with
      | inl coin =>
          simpa only [BeaconBundle.handler, BeaconCreate.trusted, erasedBundleRestricted, BeaconFinish.beaconCoins] using
            congrFun (congrFun (beacon_coins_view (source := source) direction position) coin) before
      | inr capability => cases capability with
        | hash bytes => exact hash_word_view direction position bytes before
        | advanceOwner owner phase => exact advance_word_view direction position before owner phase
        | peerPresent _ => exact False.elim allowed
        | ownerPresent _ => exact False.elim allowed
        | appendOwner _ _ _ => exact False.elim allowed
        | installServer _ _ _ => exact False.elim allowed
        | installBeacon _ _ _ => exact False.elim allowed

/-- Re-express a locally proved original Bundle program in its exact reachable query language. -/
noncomputable def restrictBundleWork {E A : Type}
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (safe : work.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK))) :
    OracleComp (BundleRestrictedSpec E n KemSK) A := by
  revert safe
  induction work using OracleComp.construct with
  | pure value => intro _; exact pure value
  | query_bind query next ih =>
      intro safe
      have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      exact do
        let reply ← liftM ((BundleRestrictedSpec E n KemSK).query ⟨query, conditions.1⟩)
        ih reply (conditions.2 reply)

/-- The locally restricted free program preserves one original supported execution and its full reached Word view. -/
theorem bundle_restricted_program_view {E I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (direction : Direction) (position : Nat)
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (safe : work.AllQueriesSatisfy (BundleQueryAllowed (n := n) (E := E) (KemSK := KemSK)))
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer) work).run before =
      (simulateQ (erasedBundleRestricted (source := source) writer) (restrictBundleWork work safe)).run
        (slotView direction position before) := by
  revert safe before
  induction work using OracleComp.inductionOn with
  | pure value => intro _ before; rfl
  | query_bind query next ih =>
      intro safe before
      have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [restrictBundleWork, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← bundle_callback_view setup checks representation created selected pairs publicKey challenge writer
        direction position ⟨query, conditions.1⟩ before]
      simp only [bind_map_left]
      apply bind_congr
      intro result
      exact ih result.1 (conditions.2 result.1) result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BundleQueryAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BundleQueryAllowed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_lift_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_lift_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_outgoing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_outgoing_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_encoder_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_encoder_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_publication_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_publication_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_coin_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_coin_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_bundle_program_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_bundle_program_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_program_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_program_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BundleRestrictedSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BundleRestrictedSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleRestricted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleRestricted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrictBundleWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrictBundleWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_restricted_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_restricted_program_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_restricted_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_callback_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.restrictBundleWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_bundle_program_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_bundle_program_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleRestricted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPlatformWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedHashWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAdvanceWord]
