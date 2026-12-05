-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet
/-! Selected/ordinary Server modes interpret the same complete candidate-free typed callback AST. Actual non-Accept source and Word callbacks exclude the getter internally, so their stateful behavior is independent of this private mode. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent (ActualQuiet WordQuiet)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet (NonAccept Getter)
open RegistrationNativePlatformPublicAdapterArchivalWordTyped (handler free)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem literal_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (ActualQuiet (KemSK := KemSK)) := by
  apply (RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.callback_no_getter setup checks wire query allowed).mono
  intro selected valid
  rcases selected with (ambient | (pool | key)) | (root | hash)
  all_goals simp_all [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.SourceGetter, ActualQuiet]

/-- Every complete actual non-Accept source callback excludes the getter on every reply, including corrected full Beacon Finish. -/
theorem source_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : NonAccept query) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (ActualQuiet (KemSK := KemSK)) := by
  cases query with
  | inl coin => exact literal_quiet setup checks wire (.inl coin) trivial
  | inr command =>
    cases command with
    | accept packet => exact False.elim allowed
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.finish_source_quiet setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
    | _ => exact literal_quiet setup checks wire _ trivial


private theorem source_substitution {m : Type → Type} [Monad m] [LawfulMonad m]
    (left right : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) m)
    (agree : ∀ query, ActualQuiet query → left query = right query)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (ActualQuiet (KemSK := KemSK))) :
    simulateQ left work = simulateQ right work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    have safe := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
    simp only [simulateQ_bind, simulateQ_spec_query, agree query safe.1]
    exact bind_congr (fun reply => ih reply (safe.2 reply))

private theorem nonAccept_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : NonAccept query)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have sameWord := RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    (fun selected valid => by
      apply RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic_quiet
      rcases selected with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
      all_goals simp_all [Getter, WordQuiet]) setup checks wire query allowed
  have sameActual := source_substitution
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual_quiet setup ambient selected pairs publicKey challenge candidate exposed)
    _ (source_quiet setup checks wire query allowed)
  rw [sameWord, sameActual]
  exact RegistrationNativePlatformPublicAdapterArchivalWordTyped.query_source setup ambient selected pairs publicKey challenge candidate checks wire query before

theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (handler setup checks wire query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  cases query with
  | inl coin => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inl coin) trivial before
  | inr command =>
    cases command with
    | accept packet => exact RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.typedAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks packet before
    | finish index packet => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.finish index packet)) trivial before
    | create edPin mlPin keyId => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.create edPin mlPin keyId)) trivial before
    | bundle index => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.bundle index)) trivial before
    | build handle application => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.build handle application)) trivial before
    | hmac key message => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.hmac key message)) trivial before
    | hash message => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.hash message)) trivial before
    | serverSend key plaintext => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.serverSend key plaintext)) trivial before
    | serverRaw raw => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.serverRaw raw)) trivial before
    | beaconSend owner plaintext => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.beaconSend owner plaintext)) trivial before
    | beaconRaw owner raw => exact nonAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks wire (.inr (.beaconRaw owner raw)) trivial before

/-- Arbitrary adaptive sequences of actual typed callbacks retain their complete joint operational execution under the constructed candidate-free compiler. -/
theorem program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (simulateQ (handler setup checks wire) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed ∘ₛ handler setup checks wire)
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
      (query_source setup ambient selected pairs publicKey challenge candidate exposed checks wire) work before


/-- Every actual raw low callback uses the existing parser/adapter and its constructed candidate-free higher compiler, with exact full operational/private state. -/
theorem low_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (free setup checks query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) :=
  program_source setup ambient selected pairs publicKey challenge candidate exposed checks RegistrationNativeConcreteCodec.wire _ before

/-- The complete adaptive admitted low program is represented by its actual candidate-free Word AST, retaining every literal output, native/platform effect and private original root receipt. -/
theorem low_program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (simulateQ (free setup checks) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed ∘ₛ free setup checks)
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient selected pairs publicKey challenge candidate exposed ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
      (low_source setup ambient selected pairs publicKey challenge candidate exposed checks) work before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.source_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_program_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeTyped
