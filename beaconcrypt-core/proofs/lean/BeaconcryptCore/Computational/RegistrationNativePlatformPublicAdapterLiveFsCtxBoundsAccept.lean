-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsServer

/-! The original typed Accept enters authentication at most once. Its actual observed handler supplies all lower resource facts internally, including replay checks, stateful reservation, agreement and one-use retention. Original result/observations/reached Word stay together on every outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Only mandatory authentication can enter a CTX hash in the original Current language. -/
def acceptHash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain → Prop
  | .inr (.authenticate _ _) => True
  | _ => False

instance acceptHashDecidable : DecidablePred acceptHash := fun query => by
  rcases query with query | query
  · exact instDecidableFalse
  · cases query <;> dsimp only [acceptHash] <;> infer_instance

private theorem accept_retain_source_bound
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec A) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift work).IsQueryBoundP acceptHash 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) acceptHash work 0 (isQueryBoundP_false work 0)
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, isQueryBoundP_query_iff, acceptHash]

private theorem accept_begin_source_bound (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated).IsQueryBoundP acceptHash 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff, acceptHash]
  · intro previous _supported
    split
    · exact isQueryBoundP_pure _ _ _
    · exact accept_retain_source_bound _

private theorem accept_after_auth_source_bound (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated).IsQueryBoundP acceptHash 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff, acceptHash]
  · intro previous _supported
    split
    · exact isQueryBoundP_pure _ _ _
    · refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
      · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff, acceptHash]
      · intro admitted _supported
        cases admitted
        · exact isQueryBoundP_pure _ _ _
        · exact accept_begin_source_bound authenticated

private theorem accept_after_pin_source_bound (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin).IsQueryBoundP acceptHash 1 := by
  cases pin with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok optional =>
    cases optional with
    | none => exact isQueryBoundP_pure _ _ _
    | some pin =>
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin
      refine isQueryBoundP_bind (n := 1) (m := 0) ?_ ?_
      · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff, acceptHash]
      · intro checked _supported
        cases checked with
        | fail error => exact isQueryBoundP_pure _ _ _
        | div => exact isQueryBoundP_pure _ _ _
        | ok accepted =>
          rcases accepted with ⟨events, state⟩
          cases state <;> first
            | exact isQueryBoundP_pure _ _ _
            | exact accept_after_auth_source_bound _

/-- The original typed Accept AST has at most one authentication call, with every failure/replay/reservation branch internal. -/
theorem accept_source_class (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet).IsQueryBoundP acceptHash 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  refine isQueryBoundP_bind (n := 0) (m := 1) ?_ ?_
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff, acceptHash]
  · intro tick _supported
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
    refine isQueryBoundP_bind (n := 0) (m := 1) ?_ ?_
    · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, isQueryBoundP_query_iff, acceptHash]
    · intro pin _supported
      exact accept_after_pin_source_bound packet pin

attribute [local irreducible] Component.ServerAccept.authentication
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

section Configured
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool)

/-- Every actual side callback retains arbitrary entering observations and Word, including original reservation and parsed-Accept tick. -/
theorem accept_side_class (kind : QueryClass)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.ServerAccept.side setup reserveRegistration query).run before).IsQueryBoundP (servicePredicate kind)
      (if acceptHash (.inr query) then (match kind with | .hash => 1 | _ => 0) else 0) := by
  cases query with
  | view =>
    change (pure _ : OracleComp ServiceSpec _).IsQueryBoundP (servicePredicate kind) 0
    exact isQueryBoundP_pure _ _ _
  | tick =>
    change (pure _ : OracleComp ServiceSpec _).IsQueryBoundP (servicePredicate kind) 0
    exact isQueryBoundP_pure _ _ _
  | pin =>
    change (pure _ : OracleComp ServiceSpec _).IsQueryBoundP (servicePredicate kind) 0
    exact isQueryBoundP_pure _ _ _
  | authenticate pin packet =>
    change ((fun result => (result.1, (before.1, result.2))) <$>
      (Component.ServerAccept.authentication setup.source.crypto source.verify pin packet).run before.2).IsQueryBoundP
        (servicePredicate kind) (match kind with | .hash => 1 | _ => 0)
    rw [isQueryBoundP_map_iff]
    convert server_authentication_class kind setup.source.crypto source.verify pin packet before.2 using 1
  | reserve =>
    change ((fun result => (result.1, (before.1, result.2))) <$>
      (platformWork reserveRegistration).run before.2).IsQueryBoundP (servicePredicate kind) 0
    simpa only [isQueryBoundP_map_iff] using platform_class_bound kind reserveRegistration before.2

/-- The literal Current handler supplies its exact hash-only bound internally for root, ordinary, retention and boundary queries. -/
theorem accept_handler_class (kind : QueryClass) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration index query).run before).IsQueryBoundP
      (servicePredicate kind) (if acceptHash query then (match kind with | .hash => 1 | _ => 0) else 0) := by
  rcases query with (query | ready) | query
  · exact server_driver_class setup checks representation seed selected pairs publicKey challenge exposed kind index query before
  · change ((fun result => (result.1, (before.1, result.2))) <$> (Component.ServerAccept.retain ready).run before.2).IsQueryBoundP
      (servicePredicate kind) 0
    simpa only [isQueryBoundP_map_iff] using server_retain_class kind ready before.2
  · exact accept_side_class setup reserveRegistration kind query before

/-- Generic adaptive Current composition retains complete state; the actual endpoint supplies its source bound internally. -/
theorem accept_program_class (kind : QueryClass) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A) (count : Nat)
    (bounded : work.IsQueryBoundP acceptHash count) (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((simulateQ (Component.ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration index) work).run before).IsQueryBoundP
      (servicePredicate kind) (count * (match kind with | .hash => 1 | _ => 0)) :=
  state_class_bound acceptHash (servicePredicate kind) _ work count _ bounded
    (accept_handler_class setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration kind index) before

/-- Actual typed Accept retains arbitrary entering observations and complete Word with at most one hash and no seal/raw opening. -/
theorem accept_observed_class (kind : QueryClass) (index : Nat) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.ServerAccept.observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration index packet).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  convert accept_program_class setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration kind index _ 1
    (accept_source_class packet) before using 1
  all_goals cases kind <;> rfl

/-- The actual per-call wrapper changes only observation packaging; all original reached Word effects and results are retained. -/
theorem accept_class (kind : QueryClass) (index : Nat) (packet : registration.InitPacket) (before : State n source P KemSK) :
    ((Component.ServerAccept.accept setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration index packet).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  rw [Component.ServerAccept.accept_run]
  simpa only [isQueryBoundP_map_iff] using
    accept_observed_class setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration kind index packet ([], before)

/-- Actual Accept never submits selected encryption plaintext, independently of any size, admission or state invariant. -/
theorem accept_fits (maximum : Nat) (index : Nat) (packet : registration.InitPacket) (before : State n source P KemSK) :
    ((Component.ServerAccept.accept setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration index packet).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) :=
  no_seals_plaintext_fits _ maximum
    (accept_class setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration .seal index packet before)
end Configured
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.acceptHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.acceptHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.acceptHashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.acceptHashDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_side_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_side_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_handler_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_handler_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_side_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_handler_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_driver_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_retain_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_side_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_source_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits]
