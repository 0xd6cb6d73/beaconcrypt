-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
/-! The actual source constructor has only literal World effects and one indexed KEM create. Its every-reply certificate is derived from the constructor AST, so the Word compiler requires no source policy from its caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate
open RegistrationNativeBeaconFrontend (M Trusted)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Literal : (Trusted n KemSK).Domain → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl .create)) => True
  | .inr (.inr (.inl (.reveal _))) => True
  | .inr (.inr (.inl (.decapsulate _ _))) => False
  | .inr (.inr (.inr _)) => False

def Quiet (work : M n KemSK source Auxiliary Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy (Literal (KemSK := KemSK))

private theorem pure_quiet (value : Value) : Quiet (pure value : M n KemSK source Auxiliary Value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

private theorem bind_quiet (work : M n KemSK source Auxiliary Value) (next : Value → M n KemSK source Auxiliary Next)
    (first : Quiet work) (later : ∀ value, Quiet (next value)) : Quiet (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

/-- Actual pure Server-pin selection and classical identity/prekey draws before creation use only World calls on every possible reply. -/
theorem prepare_world (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet
      (RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) source edPin mlPin keyId) := by
  simp only [RegistrationNativeBeaconFrontend.prepare, registration.begin_server_pin]
  exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet _)
    (fun identity => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet _)
      (fun prekey => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet _))

/-- A literal World-only source certificate remains valid when indexed public creation/reveal operations are also allowed. -/
theorem world_literal (work : M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) : Quiet work := by
  intro owners environment
  apply (quiet owners environment).mono
  intro query allowed
  cases query with
  | inl query => trivial
  | inr query => exact False.elim allowed

/-- The complete actual owner-construction suffix contains only its one indexed create and literal World allocation/state operations. -/
theorem append_literal (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (keyId : U64) (pin : session.ServerAuthenticationPin)
    (identity : PqxdhJointIdentity.IdentitySeed) (prekey : PqxdhJointGapDh.ScalarBytes) :
    Quiet (RegistrationNativeBeaconFrontend.appendBorn (n := n) (Auxiliary := Auxiliary) setup source edPin keyId pin identity prekey) := by
  intro owners environment
  simp [RegistrationNativeBeaconFrontend.appendBorn, RegistrationNativeBeaconFrontend.kem,
    RegistrationNativeBeaconFrontend.effect, StateT.run_bind, StateT.run_lift, StateT.run_map,
    StateT.run_get, StateT.run_set, allQueriesSatisfy_query_bind_iff, Literal]
  intro born
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- Every actual constructor branch has an internally derived literal capability certificate. -/
theorem create_literal (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Quiet (RegistrationNativeBeaconFrontend.create (n := n) (Auxiliary := Auxiliary) setup source edPin mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.create
  apply bind_quiet _ _ (world_literal _ (prepare_world edPin mlPin keyId))
  intro prepared
  cases prepared with
  | fail error | div => exact pure_quiet _
  | ok prepared => cases prepared with
    | none => exact pure_quiet _
    | some prepared => exact append_literal setup edPin keyId prepared.pin prepared.identity prepared.prekey

private theorem trusted_query
    (query : (Trusted n KemSK).Domain) (allowed : Literal (KemSK := KemSK) query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E) query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)) := by
  rcases query with worldQuery | (otherQuery | (poolQuery | key))
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
      QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
      QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativeKemServerInterface.lift,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  · cases poolQuery with
    | create | reveal handle =>
      simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
        QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativeKemServerInterface.lift,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
    | decapsulate handle ciphertext => exact False.elim allowed
  · exact False.elim allowed

/-- The actual native trusted embedding retains the derived literal query certificate through arbitrary adaptive continuations. -/
theorem trusted_literal (work : OracleComp (Trusted n KemSK) Value)
    (allowed : work.AllQueriesSatisfy (Literal (KemSK := KemSK))) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E)) work).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
    exact allQueriesSatisfy_bind (trusted_query query conditions.1) (fun reply => ih reply (conditions.2 reply))

/-- The complete original native get/body/get/put constructor wrapper also has only the derived literal capabilities. -/
theorem beacon_literal (work : M n KemSK source RegistrationServerRoleBackend.State Value) (quiet : Quiet work) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemBeaconCompiler.beacon work))).AllQueriesSatisfy
          (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind]
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativeKemServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  · intro before
    apply allQueriesSatisfy_bind
    · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
        QueryImpl.simulateQ_compose] using
        trusted_literal ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world))
          (quiet before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world))
    · intro result
      apply allQueriesSatisfy_bind
      · simp [RegistrationNativeKemServerInterface.get,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
      · intro current
        apply allQueriesSatisfy_bind
        · simp [RegistrationNativeKemServerInterface.put,
            RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
            RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
            RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
        · intro written
          exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.prepare_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.prepare_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.world_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.world_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.append_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.append_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.trusted_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.trusted_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal
