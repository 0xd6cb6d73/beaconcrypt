-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily
import BeaconcryptCore.Computational.PqxdhCorrelatedExtractQueryBounds
/-! One concrete family client runs a complete candidate-free word program, its full private operational state and its actual ordinary sampler. Public HMAC stays fixed. The real branch is compared only through the functional SourceRootCorrect equation, and the random branch is precisely the existing correlated Extract family game. The remaining whole-source provider correspondence is a separate implementation obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient
open RegistrationNativeSecretWord (Word)
open PqxdhSecretInputKdf
open PqxdhCorrelatedExtractFamily (FamilySpec)
variable {n : Nat} {KemSK E S Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev LocalSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Ambient (n := n) (source := source) (E := E) +
  (RegistrationNativeKemInterface.OtherSpec +
    (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK + RegistrationNativeSecretWordKemInterface.WordEncapSpec))

noncomputable def implementation (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S (OracleComp FamilySpec))
  | .inl query => fun before => PqxdhCorrelatedExtractFamily.coins ((ordinary (.inl query)).run before)
  | .inr (.inl (.inl query)) => fun before => PqxdhCorrelatedExtractFamily.coins ((ordinary (.inr query)).run before)
  | .inr (.inl (.inr selected)) => fun before => (fun reply => (reply, before)) <$>
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root hmac selected.1 selected.2
  | .inr (.inr selected) => pure (hmac.eval selected.1 selected.2)

noncomputable def real (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)
  | .inl query => ordinary (.inl query)
  | .inr (.inl (.inl query)) => ordinary (.inr query)
  | .inr (.inl (.inr selected)) =>
      if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selected.1 then
        pure (.Some (RegistrationAgreementShared.rootResponse parameters.crypto
          (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request selected.1 selected.2 candidate)))
      else pure .None
  | .inr (.inr selected) => pure (hmac.eval selected.1 selected.2)

/-- The ordinary operational sampler and public HMAC retain all state, while the one family real branch returns the exact admitted source root. -/
theorem query_real (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect parameters hmac)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate) ((implementation hmac ordinary query).run before) =
      (real parameters hmac ordinary candidate query).run before := by
  rcases query with query | ((query | selected) | publicQuery)
  · exact PqxdhCorrelatedExtractFamily.coins_real hmac candidate _
  · exact PqxdhCorrelatedExtractFamily.coins_real hmac candidate _
  · by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selected.1
    · simp only [implementation, StateT.run, simulateQ_map,
        RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_real parameters hmac correct _ _ admitted,
        map_pure, real, admitted, ite_true]
      rfl
    · simp only [implementation, StateT.run, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root,
        admitted, ite_false, map_pure, simulateQ_pure, real]
      rfl
  · rfl

/-- The family simulation retains the complete result and operational state of an arbitrary adaptive candidate-free word program. -/
theorem program_real (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect parameters hmac)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate)
      ((simulateQ (implementation hmac ordinary) work).run before) =
      (simulateQ (real parameters hmac ordinary candidate) work).run before :=
  simulateQ_StateT_compose (implementation hmac ordinary) (PqxdhCorrelatedExtractFamily.realImpl hmac candidate)
    (real parameters hmac ordinary candidate) (query_real parameters hmac correct ordinary candidate) work before

noncomputable def client (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (observe : Value → S → Bool) : OracleComp FamilySpec Bool := do
  let before ← PqxdhCorrelatedExtractFamily.coins initial
  let result ← (simulateQ (implementation hmac ordinary) work).run before
  pure (observe result.1 result.2)

/-- The reduction runs its own actual preparation sampler and retains the observer's complete operational state; the family challenge secret stays in the challenger. -/
theorem client_real (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect parameters hmac)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (observe : Value → S → Bool) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate) (client hmac ordinary initial work observe) = (do
      let before ← initial
      let result ← (simulateQ (real parameters hmac ordinary candidate) work).run before
      pure (observe result.1 result.2)) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real,
    program_real parameters hmac correct, simulateQ_pure]

noncomputable def suppliedGame (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (observe : Value → S → Bool) : ProbComp Bool := do
  let candidate ← $ᵗ PqxdhKemIndCca.MlKemSharedSecret
  let before ← initial
  let result ← (simulateQ (real parameters hmac ordinary candidate) work).run before
  pure (observe result.1 result.2)

/-- The complete supplied-word game differs from its consistent random-family game by exactly the existing explicit correlated Extract primitive advantage. -/
theorem client_advantage (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect parameters hmac)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (observe : Value → S → Bool) :
    (suppliedGame parameters hmac ordinary initial work observe).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client hmac ordinary initial work observe)) =
      PqxdhCorrelatedExtractFamily.advantage hmac (client hmac ordinary initial work observe) := by
  simp only [PqxdhCorrelatedExtractFamily.advantage, PqxdhCorrelatedExtractFamily.realGame,
    client_real parameters hmac correct, suppliedGame]

def RootQuery : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl (.inr _)) => True
  | _ => False
instance : DecidablePred (RootQuery (n := n) (source := source) (E := E) (KemSK := KemSK)) := fun query =>
  match query with
  | .inr (.inl (.inr _)) => inferInstanceAs (Decidable True)
  | .inl _ | .inr (.inl (.inl _)) | .inr (.inr _) => inferInstanceAs (Decidable False)

/-- Only an honest symbolic root can invoke the family oracle; every ordinary callback keeps its own sampler and contributes zero family calls. -/
theorem query_family (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S) :
    ((implementation hmac ordinary query).run before).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsFamily
      (if RootQuery query then 1 else 0) := by
  rcases query with query | ((query | selected) | publicQuery)
  · exact PqxdhCorrelatedExtractQueryBounds.coins_family _
  · exact PqxdhCorrelatedExtractQueryBounds.coins_family _
  · exact (isQueryBoundP_map_iff _ _ 1).2
      (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root_queries hmac selected.1 selected.2)
  · trivial

/-- The complete interpreted client preserves the root-call cap for every possible ordinary reply and private operational state. -/
theorem program_family (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (cap : Nat) (before : S)
    (bounded : work.IsQueryBoundP (RootQuery (KemSK := KemSK)) cap) :
    ((simulateQ (implementation hmac ordinary) work).run before).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsFamily cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_family hmac ordinary query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_family hmac ordinary query state) before

/-- Preparation sampling adds no family calls; the actual full-state observer keeps the interpreted root-call allowance. -/
theorem client_family (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (observe : Value → S → Bool) (cap : Nat) (bounded : work.IsQueryBoundP (RootQuery (KemSK := KemSK)) cap) :
    (client hmac ordinary initial work observe).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsFamily cap := by
  simpa only [client, Nat.zero_add, bind_pure_comp] using
    isQueryBoundP_bind (PqxdhCorrelatedExtractQueryBounds.coins_family initial)
      (fun before _ => (isQueryBoundP_map_iff _ (fun result : Value × S => observe result.1 result.2) cap).2
        (program_family hmac ordinary work cap before bounded))

/-- The exact client carries explicit challenger and operand bills. The ordinary coin certificate remains a separate source-sampler obligation. -/
theorem experiment_bills (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (observe : Value → S → Bool) (qCoins cap : Nat)
    (coins : (client hmac ordinary initial work observe).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins)
    (roots : work.IsQueryBoundP (RootQuery (KemSK := KemSK)) cap) :
    (PqxdhCorrelatedExtractFamily.realGame hmac (client hmac ordinary initial work observe)).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame (client hmac ordinary initial work observe)).IsTotalQueryBound (qCoins + 64 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0)
      (client hmac ordinary initial work observe) (128 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0)
      (client hmac ordinary initial work observe) (64 * cap) := by
  have family := client_family hmac ordinary initial work observe cap roots
  exact ⟨PqxdhCorrelatedExtractQueryBounds.realGame_uniform_bound hmac _ qCoins coins,
    PqxdhCorrelatedExtractQueryBounds.randomGame_uniform_bound _ qCoins cap coins family,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 128 _ cap family,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 _ cap family⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_advantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.query_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.program_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.program_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.experiment_bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient
