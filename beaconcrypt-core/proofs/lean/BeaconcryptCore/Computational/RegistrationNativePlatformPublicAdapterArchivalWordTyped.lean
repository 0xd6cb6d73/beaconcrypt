-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative
/-! Every current typed callback compiles to a candidate-free Word AST. Actual Accept and full corrected Finish retain their private descriptors; all other callbacks use internally derived literal source certificates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def LiteralCallback : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.accept _) => False
  | .inr (.finish _ _) => False
  | _ => True

/-- Every callback outside the two agreement controllers has an all-reply source-derived literal capability certificate. -/
theorem callback_literal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : LiteralCallback query) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler,
      RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  | inr command =>
    cases command with
    | accept packet | finish index packet => exact False.elim allowed
    | create edPin mlPin keyId =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal _
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal setup edPin mlPin keyId)
    | bundle index => exact RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal setup index
    | _ =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler,
        RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal, map_eq_bind_pure_comp]

private noncomputable def literal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : LiteralCallback query) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RegistrationNativeRawAdapter.TypedSpec.Range query) :=
  RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)
    (callback_literal setup checks wire query allowed)

noncomputable def handler (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inr (.accept packet) => RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet
  | .inr (.finish index packet) => RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
  | .inl coin => literal setup checks wire (.inl coin) trivial
  | .inr (.create edPin mlPin keyId) => literal setup checks wire (.inr (.create edPin mlPin keyId)) trivial
  | .inr (.bundle index) => literal setup checks wire (.inr (.bundle index)) trivial
  | .inr (.build handle application) => literal setup checks wire (.inr (.build handle application)) trivial
  | .inr (.hmac key message) => literal setup checks wire (.inr (.hmac key message)) trivial
  | .inr (.hash message) => literal setup checks wire (.inr (.hash message)) trivial
  | .inr (.serverSend key plaintext) => literal setup checks wire (.inr (.serverSend key plaintext)) trivial
  | .inr (.serverRaw raw) => literal setup checks wire (.inr (.serverRaw raw)) trivial
  | .inr (.beaconSend owner plaintext) => literal setup checks wire (.inr (.beaconSend owner plaintext)) trivial
  | .inr (.beaconRaw owner raw) => literal setup checks wire (.inr (.beaconRaw owner raw)) trivial

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)

private theorem literal_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : LiteralCallback query)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (literal setup checks wire query allowed)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordLiteral.program_source setup ambient selected pairs publicKey challenge candidate
    _ (callback_literal setup checks wire query allowed) before

/-- Every complete actual typed callback is the real interpretation of the constructed candidate-free Word AST, with its literal reply and complete Native/platform/provider/root history. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (handler setup checks wire query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  cases query with
  | inl coin => exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inl coin) trivial before
  | inr command =>
    cases command with
    | accept packet =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.typedAccept_source setup ambient
        selected pairs publicKey challenge candidate checks packet before
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish_source setup ambient
        selected pairs publicKey challenge candidate (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet before
    | create edPin mlPin keyId =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.create edPin mlPin keyId)) trivial before
    | bundle index =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.bundle index)) trivial before
    | build handle application =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.build handle application)) trivial before
    | hmac key message =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.hmac key message)) trivial before
    | hash message =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.hash message)) trivial before
    | serverSend key plaintext =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.serverSend key plaintext)) trivial before
    | serverRaw raw =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.serverRaw raw)) trivial before
    | beaconSend owner plaintext =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.beaconSend owner plaintext)) trivial before
    | beaconRaw owner raw =>
      exact literal_source setup ambient selected pairs publicKey challenge candidate checks wire (.inr (.beaconRaw owner raw)) trivial before

/-- Arbitrary adaptive sequences of actual typed callbacks retain their complete joint operational execution under the constructed candidate-free compiler. -/
theorem program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (handler setup checks wire) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ handler setup checks wire)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
      (query_source setup ambient selected pairs publicKey challenge candidate checks wire) work before

noncomputable def free (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query =>
  simulateQ (handler setup checks RegistrationNativeConcreteCodec.wire)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))

/-- Every actual raw low callback uses the existing parser/adapter and its constructed candidate-free higher compiler, with exact full operational/private state. -/
theorem low_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (free setup checks query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) :=
  program_source setup ambient selected pairs publicKey challenge candidate checks RegistrationNativeConcreteCodec.wire _ before

/-- The complete adaptive admitted low program is represented by its actual candidate-free Word AST, retaining every literal output, native/platform effect and private original root receipt. -/
theorem low_program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (free setup checks) work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  simpa only [QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ free setup checks)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks)
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
      (low_source setup ambient selected pairs publicKey challenge candidate checks) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.low_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.low_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped.low_program_source
