-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey
/-! Private receipts preserve the original symbolic root descriptor before root clearing and pair it with the actual successful Current.retain reply. Authentication context includes the literal packet and authenticated registration. The observer forwards every original oracle call and reply, and adds no capability to read cleared native fields. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

structure Context where
  packet : registration.InitPacket
  authenticated : registration.AuthenticatedInit

structure Root where
  original : agreement.RootKdfRequest
  word : Word

def Root.key (root : Root) : Key :=
  RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key root.original root.word

structure Binding where
  context : Context
  root : Root
  accepted : agreement.ServerAgreement
  handle : Nat

def Binding.registrationId (entry : Binding) : Pqxdh.Bytes :=
  RegistrationReplaySchedule.identifier entry.context.authenticated

structure State where
  context : Option Context
  pending : Option Root
  retained : List Binding

def step (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query → State → State :=
  match query with
  | .inl (.inr (.authenticate _ packet)) => fun reply before => match reply with
    | .ok (_, .Accepted authenticated) => {before with context := some ⟨packet, authenticated⟩, pending := none}
    | _ => {before with context := none, pending := none}
  | .inl (.inr (.retain accepted)) => fun reply before => match reply, before.context, before.pending with
    | .ok (some handle), some context, some root =>
        {before with pending := none, retained := before.retained ++ [⟨context, root, accepted, handle⟩]}
    | _, _, _ => before
  | .inr (.inl (.inr selected)) => fun _ before => {before with pending := some ⟨selected.1, selected.2⟩}
  | _ => fun _ before => before

def instrument : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT State (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))) := fun query before =>
  (fun reply => (reply, step query reply before)) <$> (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query

/-- Private source receipts forward the same complete original query and reply without any additional source call. -/
theorem query_erase (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : State) :
    Prod.fst <$> (instrument query).run before = (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query := by
  simp only [instrument, StateT.run, Functor.map_map, id_map']

/-- Arbitrary adaptive source continuations keep their complete result when the private receipt coordinate is erased. -/
theorem program_erase (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : State) :
    Prod.fst <$> (simulateQ instrument work).run before = work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    change Prod.fst <$> ((fun reply => (reply, step query reply before)) <$> (liftM (Spec.query query) : OracleComp Spec _) >>=
      fun reply => (simulateQ instrument (next reply.1)).run reply.2) = _
    simp only [map_bind, bind_map_left, ih]

/-- The original symbolic192-byte root descriptor is retained directly at the root callback, including a failed root reply. -/
theorem root_recorded (original : agreement.RootKdfRequest) (word : Word)
    (reply : core.option.Option (Array Std.U8 32#usize)) (before : State) :
    step (n := n) (source := source) (E := E) (KemSK := KemSK) (.inr (.inl (.inr (original, word)))) reply before =
      {before with pending := some ⟨original, word⟩} := rfl

/-- An actual successful one-use retention reply consumes the captured descriptor and binds it to exactly that native handle and accepted agreement. -/
theorem retained_recorded (context : Context) (root : Root) (accepted : agreement.ServerAgreement)
    (handle : Nat) (past : List Binding) :
    step (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl (.inr (.retain accepted))) (.ok (some handle))
      ⟨some context, some root, past⟩ =
      ⟨some context, none, past ++ [⟨context, root, accepted, handle⟩]⟩ := rfl

/-- Authentication records the literal packet and authenticated registration and clears any earlier unmatched root descriptor. -/
theorem authenticated_recorded (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (events : List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event) (before : State) :
    step (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl (.inr (.authenticate pin packet)))
      (.ok (events, .Accepted authenticated)) before =
      {before with context := some ⟨packet, authenticated⟩, pending := none} := rfl

/-- Actual typed Accept realizes the receipt-collecting client with the same complete operational result; only its new private receipt coordinate is erased. -/
theorem typedAccept_source (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.realize (n := n) (source := source) (E := E) (KemSK := KemSK) candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial =
      Prod.fst <$> (simulateQ instrument (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before := by
  rw [program_erase]
  exact RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept_realize candidate checks packet

/-- The retained token's private key descriptor evaluates to the original complete192-byte root request and retains its authenticated registration identity. -/
theorem binding_key (candidate : PqxdhKemIndCca.MlKemSharedSecret) (entry : Binding) :
    RegistrationNativeSecretWord.eval candidate entry.root.key =
      absBytes (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request entry.root.original entry.root.word candidate).input ∧
    entry.registrationId = RegistrationReplaySchedule.identifier entry.context.authenticated :=
  ⟨RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key_eval _ _ _, rfl⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.root_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.root_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.retained_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.retained_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.authenticated_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.authenticated_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.typedAccept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.binding_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.binding_key

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts
