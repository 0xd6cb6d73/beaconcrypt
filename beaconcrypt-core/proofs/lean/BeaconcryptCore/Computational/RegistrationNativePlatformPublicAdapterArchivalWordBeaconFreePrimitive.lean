-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon
/-! Candidate-free Beacon primitive AST uses the actual owner-specific classical sampler and the existing private Word KEM/root interface. Its real interpretation is exactly the previous concrete provider, retaining all operational effects and private root history. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev WordState := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

def coins : QueryImpl unifSpec (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.world (.inl query))))

noncomputable def primitive (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => simulateQ coins (Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)
  | .inl (.inr query) => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel (.inl (.inr query))
  | .inr request => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel (.inr request)

private theorem coin_service (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ coins) =
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient
      (Pool := RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.WordPool (n := n) (source := source) (P := P) (KemSK := KemSK)) ambient ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.coinQuery) := by
  funext query
  simp only [QueryImpl.compose, coins, RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.coinQuery,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic]

/-- The candidate-free classical sampler executes the same actual Native/platform coin effects and leaves the complete private provider/root history unchanged. -/
theorem coins_interpreted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (work : ProbComp Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      (simulateQ coins work)).run before =
      (fun result => (result.1, (result.2, before.2))) <$>
        (simulateQ (ambient ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.coinQuery) work).run before.1 := by
  rw [← QueryImpl.simulateQ_compose, coin_service, QueryImpl.simulateQ_compose]
  simpa only [QueryImpl.simulateQ_compose] using
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.ambient_run ambient
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.coinQuery work) before.1 before.2

/-- The candidate-free primitive AST has exactly the concrete owner-specific real provider interpretation, including complete native/private poststate. -/
theorem query_interpreted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      (primitive setup owner oneTime query)).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other setup ambient owner oneTime)
        selected pairs publicKey challenge candidate query).run before := by
  rcases query with (otherQuery | kemQuery) | request
  · rw [primitive, coins_interpreted]
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other, StateT.run, Functor.map_map]
    rfl
  · simp only [primitive, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration]
    rfl
  · simp only [primitive, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration]
    rfl

/-- Arbitrary adaptive candidate-free primitive continuations retain the entire original concrete provider execution. -/
theorem program_interpreted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      (simulateQ (primitive setup owner oneTime) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other setup ambient owner oneTime)
        selected pairs publicKey challenge candidate) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    have same : simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (primitive setup owner oneTime query) =
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.other setup ambient owner oneTime)
          selected pairs publicKey challenge candidate query := by
      funext before
      exact query_interpreted setup ambient selected pairs publicKey challenge candidate owner oneTime query before
    rw [same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.query_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.query_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.program_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.program_interpreted
