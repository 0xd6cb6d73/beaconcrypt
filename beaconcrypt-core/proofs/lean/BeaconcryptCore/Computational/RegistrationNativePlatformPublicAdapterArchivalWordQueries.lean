-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQueries
/-! Root-query shape and call budgets are transported from the actual source agreement into the executable candidate-free word controller. The predicate retains the literal FF32 prefix and PQXDH label; the count concerns actual honest root callbacks, separately from their primitive and byte costs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Spec realize observe outcome)

def Admitted (query : Spec.Domain) : Prop :=
  RegistrationNativePlatformPublicAdapterArchivalRootQueries.Admitted query.1

def Root (query : Spec.Domain) : Prop := RegistrationAgreementRootBounds.counted query.1
instance (query : Spec.Domain) : Decidable (Root query) := inferInstanceAs (Decidable (RegistrationAgreementRootBounds.counted query.1))

/-- Word evaluation changes only the final32 bytes and preserves the complete actual source FF32 first block. -/
theorem replace_prefix (input : Array Std.U8 192#usize) (word : Array Std.U8 32#usize) :
    (absBytes (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace input word)).take 32 =
      (absBytes input).take 32 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes, List.take_append, List.take_take]

/-- Each literal realization callback preserves source-root admission and changes only its private word marker. -/
theorem realize_admitted (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : Word)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootQueries.Admitted query) :
    ((realize candidate query).run marker).AllQueriesSatisfy Admitted := by
  cases query <;> simp only [realize, StateT.run, allQueriesSatisfy_def,
    isQueryBound_map_iff, isQueryBound_query_iff]
  all_goals first
    | exact valid
    | simpa only [Admitted, RegistrationNativePlatformPublicAdapterArchivalRootQueries.Admitted, replace_prefix] using valid

/-- Source root admission is preserved through arbitrary adaptive controller realization and its complete private marker state. -/
theorem program_admitted {Value : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) (marker : Word)
    (valid : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootQueries.Admitted) :
    ((simulateQ (realize candidate) work).run marker).AllQueriesSatisfy Admitted := by
  refine IsQueryBound.simulateQ_run_of_step (combine := fun (_ _ : Unit) => ())
    (mapBudget := fun (_ : Unit) => ()) (stepBudget := fun _ (_ : Unit) => ()) valid ?_ ?_ ?_ marker
  · exact fun first rest => allQueriesSatisfy_bind first rest
  · exact fun query _ state admitted => realize_admitted candidate query state admitted
  · exact fun _ _ _ => rfl

private theorem map_admitted {A B : Type} (work : OracleComp Spec A) (function : A → B) :
    (function <$> work).AllQueriesSatisfy Admitted ↔ work.AllQueriesSatisfy Admitted :=
  isQueryBound_map_iff work function () (fun query _ => Admitted query) (fun _ _ => ())

private theorem admitted_of_eq {A B C : Type} (left : OracleComp Spec A) (right : OracleComp Spec B)
    (first : A → C) (second : B → C) (same : first <$> left = second <$> right)
    (valid : left.AllQueriesSatisfy Admitted) : right.AllQueriesSatisfy Admitted :=
  (map_admitted right second).1 (same ▸ (map_admitted left first).2 valid)

/-- The executable Server word controller admits the same actual source root shape and label, with no candidate argument or source-safety premise. -/
theorem server_admitted (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated).AllQueriesSatisfy Admitted := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  exact admitted_of_eq _ _ observe (outcome candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize candidate control status authenticated)
    (program_admitted candidate (RegistrationAgreementExecutor.server control status authenticated)
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (RegistrationNativePlatformPublicAdapterArchivalRootQueries.server_admitted control status authenticated))

/-- The executable Beacon word controller retains every actual source identity rejection and issues only the derived source-root shape. -/
theorem beacon_admitted (authenticated : registration.AuthenticatedResponse) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated).AllQueriesSatisfy Admitted := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  exact admitted_of_eq _ _ observe (outcome candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_realize candidate authenticated)
    (program_admitted candidate (RegistrationAgreementExecutor.beacon authenticated)
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (RegistrationNativePlatformPublicAdapterArchivalRootQueries.beacon_admitted authenticated))

/-- The root-call bill of a realized primitive retains its original0/1 upper bound for every word reply. -/
theorem query_roots (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : Word) :
    ((realize candidate query).run marker).IsQueryBoundP Root
      (if RegistrationAgreementRootBounds.counted query then 1 else 0) := by
  cases query <;> simp [realize, StateT.run, isQueryBoundP_map_iff, isQueryBoundP_query_iff,
    Root, RegistrationAgreementRootBounds.counted]

/-- The complete adaptive realization retains the actual source root-call cap for every private marker. -/
theorem program_roots {Value : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) (cap : Nat) (marker : Word)
    (bounded : work.IsQueryBoundP RegistrationAgreementRootBounds.counted cap) :
    ((simulateQ (realize candidate) work).run marker).IsQueryBoundP Root cap := by
  exact bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_roots candidate query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_roots candidate query state) marker

private theorem roots_of_eq {A B C : Type} (left : OracleComp Spec A) (right : OracleComp Spec B)
    (first : A → C) (second : B → C) (same : first <$> left = second <$> right) (cap : Nat)
    (bounded : left.IsQueryBoundP Root cap) : right.IsQueryBoundP Root cap :=
  (isQueryBoundP_map_iff right second cap).1 ((isQueryBoundP_iff_of_map_eq (p := Root) same).1 bounded)

/-- Complete executable Server agreement makes at most one honest root callback on every path. -/
theorem server_roots (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated).IsQueryBoundP Root 1 := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  exact roots_of_eq _ _ observe (outcome candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize candidate control status authenticated) 1
    (program_roots candidate (RegistrationAgreementExecutor.server control status authenticated) 1
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (RegistrationAgreementRootBounds.server control status authenticated))

/-- Complete executable Beacon agreement retains the same one-root cap through every source rejection and failure. -/
theorem beacon_roots (authenticated : registration.AuthenticatedResponse) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated).IsQueryBoundP Root 1 := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  exact roots_of_eq _ _ observe (outcome candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_realize candidate authenticated) 1
    (program_roots candidate (RegistrationAgreementExecutor.beacon authenticated) 1
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (RegistrationAgreementRootBounds.beacon authenticated))

/-- The actual executable Server controller carries both source-root admission and its one-call bill. -/
theorem server_bills (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated).AllQueriesSatisfy Admitted ∧
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated).IsQueryBoundP Root 1 :=
  ⟨server_admitted control status authenticated, server_roots control status authenticated⟩

/-- The actual executable Beacon controller carries both source-root admission and its one-call bill. -/
theorem beacon_bills (authenticated : registration.AuthenticatedResponse) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated).AllQueriesSatisfy Admitted ∧
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated).IsQueryBoundP Root 1 :=
  ⟨beacon_admitted authenticated, beacon_roots authenticated⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.replace_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.replace_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.realize_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.realize_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.program_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.query_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.query_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.program_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.program_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_bills
