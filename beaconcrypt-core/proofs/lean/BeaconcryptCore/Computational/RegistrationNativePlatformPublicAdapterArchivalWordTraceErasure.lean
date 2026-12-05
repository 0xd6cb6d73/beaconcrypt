-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/-! The executable source Word service does not read its private root-history list. A trace-free dictionary retains the complete native/platform and Early KEM state, while actual query and whole-program projections erase only the historical valued snapshots and root replies. The root-valued oracle remains arbitrary; no root or chain secrecy is inferred from this operational projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native liftAmbient)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (LocalSpec Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

abbrev State := Native (n := n) (source := source) (P := P) × RegistrationNativeSecretWordKemProvider.State KemSK

def project (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    State (n := n) (source := source) (P := P) (KemSK := KemSK) := (before.1, before.2.1)

noncomputable def ordinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) :
    QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl query => liftAmbient ambient query
  | .inr (.inl query) => liftAmbient ambient (.inl (.primitive query))
  | .inr (.inr query) => fun before => (fun outcome => (outcome.1, (before.1, outcome.2))) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr query)).run before.2

noncomputable def modeOrdinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inr (.inr (.inr key)) => if exposed then ordinary setup ambient selected pairs publicKey challenge (.inr (.inr (.inr key)))
    else StateT.lift (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | query => ordinary setup ambient selected pairs publicKey challenge query

/-- Every source ordinary callback retains its exact reply and genuine native/Early state while dropping only the private history. -/
theorem ordinary_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary setup ambient selected pairs publicKey challenge query).run before =
      (ordinary setup ambient selected pairs publicKey challenge query).run (project before) := by
  rcases query with query | (query | query)
  all_goals simp only [ordinary, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
    liftAmbient, StateT.run, Functor.map_map, project, Prod.map_def, id_eq]

/-- Genuine and selected encapsulation modes both omit the private historical snapshots. -/
theorem mode_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed query).run before =
      (modeOrdinary setup ambient selected pairs publicKey challenge exposed query).run (project before) := by
  rcases query with query | (query | (query | key))
  · exact ordinary_query setup ambient selected pairs publicKey challenge _ before
  · exact ordinary_query setup ambient selected pairs publicKey challenge _ before
  · exact ordinary_query setup ambient selected pairs publicKey challenge _ before
  · cases exposed
    · simp only [modeOrdinary, RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
        Bool.false_eq_true, ite_false, StateT.run, StateT.lift, project, Prod.map_def, id_eq, map_bind, map_pure]
    · exact ordinary_query setup ambient selected pairs publicKey challenge _ before

/-- Instrumentation updates only the omitted history for every request and every reply. -/
theorem update_project
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before after : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query) :
    project (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update query before reply after) = project after := by
  rcases query with query | ((query | request) | query) <;> rfl

noncomputable def family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :=
  RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation setup.hmac
    (modeOrdinary setup ambient selected pairs publicKey challenge exposed)

private theorem coins_map {A B : Type} (change : A → B) (work : ProbComp A) :
    change <$> PqxdhCorrelatedExpand.rootCoins work = PqxdhCorrelatedExpand.rootCoins (change <$> work) := by
  exact (OracleComp.liftComp_map PqxdhCorrelatedExpand.RootSpec work change).symm

/-- Every actual root-valued source callback erases its history without changing any executable request or retained state. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (request : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed request).run before =
      (family setup ambient selected pairs publicKey challenge exposed request).run (project before) := by
  change Prod.map id project <$> ((fun outcome => (outcome.1,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update request before outcome.1 outcome.2)) <$>
    (RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed) request).run before) = _
  rw [Functor.map_map]
  have forget : (fun outcome => Prod.map id project (outcome.1,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update request before outcome.1 outcome.2)) = Prod.map id project := by
    funext outcome
    change (outcome.1, project (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update request before outcome.1 outcome.2)) =
      (outcome.1, project outcome.2)
    rw [update_project]
  rw [forget]
  rcases request with ambientQuery | ((primitive | rootRequest) | publicQuery)
  · change Prod.map id project <$> PqxdhCorrelatedExpand.rootCoins
        ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inl ambientQuery)).run before) =
      PqxdhCorrelatedExpand.rootCoins ((modeOrdinary setup ambient selected pairs publicKey challenge exposed (.inl ambientQuery)).run (project before))
    rw [coins_map, mode_query]
  · change Prod.map id project <$> PqxdhCorrelatedExpand.rootCoins
        ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inr primitive)).run before) =
      PqxdhCorrelatedExpand.rootCoins ((modeOrdinary setup ambient selected pairs publicKey challenge exposed (.inr primitive)).run (project before))
    rw [coins_map, mode_query]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, family, StateT.run,
      Functor.map_map, project, Prod.map_def, id_eq]
  · rfl

/-- All adaptive source continuations preserve the full native/platform and Early KEM state while erasing only the private root trace. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) work).run before =
      (simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project
    (query setup ambient selected pairs publicKey challenge exposed) work before

/-- Any lawful root implementation, including a stateful uniform-root service, retains exactly the same projected source execution. -/
theorem interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (rootImpl : QueryImpl PqxdhCorrelatedExpand.RootSpec m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$> simulateQ rootImpl
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) work).run before) =
      simulateQ rootImpl ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run (project before)) := by
  rw [← simulateQ_map, program]

/-- The complete actual observer needs no private historical snapshot or root reply; it sees the same native state. -/
theorem observed {Output : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (rootImpl : QueryImpl PqxdhCorrelatedExpand.RootSpec m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (observe : Value → Native (n := n) (source := source) (P := P) → m Output) :
    (do let outcome ← simulateQ rootImpl
          ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) work).run before)
        observe outcome.1 outcome.2.1) =
      (do let outcome ← simulateQ rootImpl
            ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run (project before))
          observe outcome.1 outcome.2.1) := by
  have same := congrArg (fun computation => computation >>= fun outcome => observe outcome.1 outcome.2.1)
    (interpreted rootImpl setup ambient selected pairs publicKey challenge exposed work before)
  simpa only [bind_map_left, Prod.map_def, id_eq, project] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.ordinary_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.ordinary_query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.mode_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.mode_query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.update_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.update_project
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.interpreted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.observed
