-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeEntropy
import BeaconcryptCore.Computational.RegistrationNativeHiddenStartup
/-! Stateful output reservation and genuine source startup introduce no record-send operands. Literal message-size certificates pass through the actual gated native program. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates
open RegistrationNativePlaintextPredicates
open RegistrationNativePlatformPublicAdapterPlaintextBudgets (InputBound)
open PqxdhRecordLiftInterface (WorldSpec)

/-- Actual stateful frame reservation introduces only public coins. -/
theorem post_worldBound {n : Nat} {E Failure : Type} (maximum : Nat)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (before : E) :
    ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserve query reply).run before).AllQueriesSatisfy
      (WorldBound maximum) := by
  rcases query with coin | command
  · trivial
  · cases command <;> first
      | exact coins_worldBound maximum _
      | exact allQueriesSatisfy_pure _ _

/-- Literal native message sizes survive the post-send reservation callback and its reached state. -/
theorem native_worldBound {n : Nat} {E Failure : Type} (maximum : Nat)
    (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (before : E) (bounded : CoreBound maximum query) :
    ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run before).AllQueriesSatisfy
      (WorldBound maximum) := by
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, StateT.run_bind]
  exact allQueriesSatisfy_bind (RegistrationNativePlaintextPredicates.native_worldBound maximum env query before bounded)
    (fun result => post_worldBound maximum reserve query result.1 result.2)

/-- The complete initialized gated source program preserves every original test/fresh message bound. -/
theorem program_worldBound {n : Nat} {E Failure Reader Response Value : Type} (maximum : Nat)
    (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (freshCap : bounds.max ≤ maximum)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (bounded : work.AllQueriesSatisfy (InputBound maximum)) :
    (RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec serverKeyId bounds mode work created initial).AllQueriesSatisfy
      (WorldBound maximum) := by
  rw [RegistrationNativePlatformGatedNativeEntropy.program, AllQueriesSatisfy, isQueryBound_map_iff]
  exact simulate_run_queries (RegistrationNativePlatformGatedNativeEntropy.native env reserve)
    (CoreBound maximum) (WorldBound maximum) _
    (wrap_coreBound maximum crypto codec serverKeyId bounds freshCap _ (asModeO_bounded maximum mode work bounded))
    (fun query before fits => native_worldBound maximum env reserve query before fits) initial

/-- Genuine runtime/classical construction, Server ML generation, public import and pure pin selection submit no ordinary record-send plaintext. -/
theorem start_worldBound {n : Nat} {I KemSK : Type} {base : OracleSpec I} (maximum : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) :
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity).AllQueriesSatisfy
      (WorldBound maximum) := by
  unfold RegistrationNativeHiddenStartup.start
  refine allQueriesSatisfy_bind (coins_worldBound maximum _) ?_
  intro constructed
  split
  · trivial
  · refine allQueriesSatisfy_bind (coins_worldBound maximum _) ?_
    intro generated
    cases generated with
    | none => trivial
    | some credential => exact ⟨trivial, fun _ => trivial⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.post_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.post_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.native_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.native_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.program_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.program_worldBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.start_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformGatedPlaintextPredicates.start_worldBound
