-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconLogged
/-! Source continuations proved to issue only World calls are retyped structurally to that exact interface. The compiler has no dummy KEM replies or new capability; impossible non-World nodes are eliminated using their all-reply source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev Trusted := RegistrationNativeBeaconFrontend.Trusted n KemSK
abbrev World := PqxdhRecordLiftInterface.EnvEffects n
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def OnlyWorld : (Trusted (n := n) (KemSK := KemSK)).Domain → Prop
  | .inl _ => True
  | .inr _ => False

noncomputable def restrict : (work : OracleComp (Trusted (n := n) (KemSK := KemSK)) Value) →
    work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)) → OracleComp (World (n := n)) Value
  | .pure value, _ => pure value
  | .queryBind (.inl request) next, allowed => liftM ((World (n := n)).query request) >>= fun reply =>
      restrict (next reply) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)
  | .queryBind (.inr _) _, allowed => False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)

private theorem restrict_query (request : (World (n := n)).Domain)
    (next : (World (n := n)).Range request → OracleComp (Trusted (n := n) (KemSK := KemSK)) Value)
    (allowed : (liftM ((Trusted (n := n) (KemSK := KemSK)).query (.inl request)) >>= next).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (liftM ((Trusted (n := n) (KemSK := KemSK)).query (.inl request)) >>= next) allowed =
      liftM ((World (n := n)).query request) >>= fun reply => restrict (next reply)
        (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

noncomputable def actualOld : QueryImpl (Trusted (n := n) (KemSK := KemSK))
    (OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.embed ∘ₛ
    (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old ∘ₛ RegistrationNativeKemBeaconCompiler.trusted)

def actualWorld : QueryImpl (World (n := n)) (OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.inl (.world query))))

def wordWorld : QueryImpl (World (n := n)) (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.world query)))

private theorem old_world (query : (World (n := n)).Domain) :
    actualOld (source := source) (E := E) (KemSK := KemSK) (.inl query) = actualWorld query := by
  simp only [actualOld, QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, actualWorld]

/-- The proof-directed World-only compiler retains the complete source program on every possible World reply. -/
theorem restrict_source (work : OracleComp (Trusted (n := n) (KemSK := KemSK)) Value) (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    simulateQ (actualOld (source := source) (E := E)) work = simulateQ actualWorld (restrict work allowed) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind request next ih =>
    rcases request with worldQuery | kemQuery
    · simp only [restrict_query, simulateQ_bind, simulateQ_spec_query, old_world]
      exact bind_congr fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I P : Type} {base : OracleSpec I}

/-- Every actual World effect retains its literal reply and full Native/platform state under the private Word/provider/root-trace projection. -/
theorem world_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (query : (World (n := n)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (wordWorld query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (actualWorld query)).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simp only [actualWorld, wordWorld, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project, StateT.run, Functor.map_map, Prod.map_def, id_eq]

/-- Arbitrary adaptive World continuations retain the same full actual reply and operational poststate, including cache, record, signing and uniform effects. -/
theorem world_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (work : OracleComp (World (n := n)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (simulateQ wordWorld work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (simulateQ actualWorld work)).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ wordWorld)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ actualWorld)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
      (world_query setup ambient selected pairs publicKey challenge candidate) work before

variable {Auxiliary : Type}
abbrev WordM (Value : Type) := StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))) Value

def Quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) : Prop :=
  ∀ owners environment, (((work.run owners).run environment)).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))

noncomputable def frontend (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (quiet : Quiet work) :
    WordM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value := fun owners environment =>
  simulateQ wordWorld (restrict ((work.run owners).run environment) (quiet owners environment))

/-- A proved World-only literal frontend continuation preserves its entire actual result, owners/environment and Native/platform/provider state, with no added KEM operation or caller source equality. -/
theorem frontend_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (quiet : Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (((frontend work quiet).run owners).run environment)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld work).run owners).run environment)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := world_program setup ambient selected pairs publicKey challenge candidate
    (restrict ((work.run owners).run environment) (quiet owners environment)) before
  rw [← restrict_source] at same
  simpa only [frontend, StateT.run, RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld, actualOld, QueryImpl.simulateQ_compose] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.world_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.world_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.world_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.world_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend_source
