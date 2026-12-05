-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemInterface
/-! The actual agreement primitive routing retains native conversion/DH requests and opaque indexed KEM handles. Shared-secret replies carry words; honest root callbacks retain the exact request and word descriptor. The routing is executable without a candidate and uses the actual key check and ciphertext conversion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives
open RegistrationNativeSecretWord (Word)
variable {KemSK : Type}
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

abbrev RootSpec := (agreement.RootKdfRequest × Word) →ₒ core.option.Option (Array Std.U8 32#usize)
abbrev Spec (KemSK : Type) := (RegistrationNativeKemInterface.OtherSpec +
  (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK + RegistrationNativeSecretWordKemInterface.WordEncapSpec)) + RootSpec
abbrev ActualRootSpec := agreement.RootKdfRequest →ₒ core.option.Option (Array Std.U8 32#usize)
abbrev ActualSpec (KemSK : Type) := RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK + ActualRootSpec

def other (query : RegistrationNativeKemInterface.OtherSpec.Domain) : OracleComp (Spec KemSK)
    (RegistrationNativeKemInterface.OtherSpec.Range query) := (Spec KemSK).query (.inl (.inl query))

def encapsulate (key : PqxdhKemIndCca.MlKem768PublicKey) : OracleComp (Spec KemSK)
    (core.option.Option (Array Std.U8 1088#usize × Word)) :=
  (fun result => .Some (PqxdhAcceptedRegistration.ciphertextArray result.1, result.2)) <$>
    (Spec KemSK).query (.inl (.inr (.inr key)))

noncomputable def server (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (OracleComp (Spec KemSK))
  | (.convertPublic key, _) => other (.convertPublic key)
  | (.convertSecret role, _) => other (.convertSecret role)
  | (.generate role, _) => other (.generate role)
  | (.dh request, _) => other (.dh request)
  | (.root request, word) => (Spec KemSK).query (.inr (request, word))
  | (.encapsulate .None, _) => pure .None
  | (.encapsulate (.Some key), _) => if checks.kemKey (RegistrationRootInput.pqKey key)
      then encapsulate (RegistrationRootInput.pqKey key) else pure .None
  | (.decapsulate _, _) => pure .None

noncomputable def beacon (handle : Option Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (OracleComp (Spec KemSK))
  | (.convertPublic key, _) => other (.convertPublic key)
  | (.convertSecret role, _) => other (.convertSecret role)
  | (.generate role, _) => other (.generate role)
  | (.dh request, _) => other (.dh request)
  | (.root request, word) => (Spec KemSK).query (.inr (request, word))
  | (.encapsulate _, _) => pure .None
  | (.decapsulate .None, _) => pure .None
  | (.decapsulate (.Some ciphertext), _) => match handle with
    | none => pure .None
    | some handle => RegistrationAgreementRoot.nativeOption <$>
      (Spec KemSK).query (.inl (.inr (.inl (.decapsulate handle (PqxdhPhase2InputBytes.ciphertext ciphertext)))))

def old : QueryImpl (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK)
    (OracleComp (ActualSpec KemSK))
  | .inl query => (ActualSpec KemSK).query (.inl (.inl query))
  | .inr query => (ActualSpec KemSK).query (.inl (.inr query))

noncomputable def actualServer (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl RegistrationAgreementExecutor.Spec (OracleComp (ActualSpec KemSK))
  | .root request => (ActualSpec KemSK).query (.inr request)
  | .convertPublic key => simulateQ old (RegistrationNativeKemInterface.server checks (.convertPublic key))
  | .convertSecret role => simulateQ old (RegistrationNativeKemInterface.server checks (.convertSecret role))
  | .generate role => simulateQ old (RegistrationNativeKemInterface.server checks (.generate role))
  | .encapsulate key => simulateQ old (RegistrationNativeKemInterface.server checks (.encapsulate key))
  | .decapsulate ciphertext => simulateQ old (RegistrationNativeKemInterface.server checks (.decapsulate ciphertext))
  | .dh request => simulateQ old (RegistrationNativeKemInterface.server checks (.dh request))

noncomputable def actualBeacon (handle : Option Nat) :
    QueryImpl RegistrationAgreementExecutor.Spec (OracleComp (ActualSpec KemSK))
  | .root request => (ActualSpec KemSK).query (.inr request)
  | .convertPublic key => simulateQ old (RegistrationNativeKemInterface.beacon handle (.convertPublic key))
  | .convertSecret role => simulateQ old (RegistrationNativeKemInterface.beacon handle (.convertSecret role))
  | .generate role => simulateQ old (RegistrationNativeKemInterface.beacon handle (.generate role))
  | .encapsulate key => simulateQ old (RegistrationNativeKemInterface.beacon handle (.encapsulate key))
  | .decapsulate ciphertext => simulateQ old (RegistrationNativeKemInterface.beacon handle (.decapsulate ciphertext))
  | .dh request => simulateQ old (RegistrationNativeKemInterface.beacon handle (.dh request))

def realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) : QueryImpl (ActualSpec KemSK)
    (StateT Word (OracleComp (Spec KemSK))) := fun query marker => match query with
  | .inl (.inl query) => (fun reply => (reply, marker)) <$> (Spec KemSK).query (.inl (.inl query))
  | .inl (.inr (.inr key)) => (fun reply => ((reply.1, reply.2.eval candidate), reply.2)) <$>
      (Spec KemSK).query (.inl (.inr (.inr key)))
  | .inl (.inr (.inl .create)) => (fun reply => (reply, marker)) <$> (Spec KemSK).query (.inl (.inr (.inl .create)))
  | .inl (.inr (.inl (.reveal handle))) => (fun reply => (reply, marker)) <$>
      (Spec KemSK).query (.inl (.inr (.inl (.reveal handle))))
  | .inl (.inr (.inl (.decapsulate handle ciphertext))) => (fun reply => match reply with
      | none => (none, marker)
      | some word => (some (word.eval candidate), word)) <$>
        (Spec KemSK).query (.inl (.inr (.inl (.decapsulate handle ciphertext))))
  | .inr request => (fun reply => (reply, marker)) <$> (Spec KemSK).query
      (.inr ({request with input := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace request.input RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero}, marker))

private theorem server_encapsulate (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (checks : PqxdhServerAuthExperiment.Checks) (key : core.option.Option (Array Std.U8 1184#usize)) (marker : Word) :
    (simulateQ (realize candidate) (actualServer (KemSK := KemSK) checks (.encapsulate key))).run marker =
      simulateQ (server checks) ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate (.encapsulate key)).run marker) := by
  cases key <;> simp only [actualServer, RegistrationNativeKemInterface.server, simulateQ_pure, map_pure,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize, StateT.run, simulateQ_map, simulateQ_spec_query, server]
  all_goals first | rfl | split
  all_goals simp only [RegistrationNativeKemInterface.encapsulate, encapsulate, simulateQ_map,
    simulateQ_spec_query, old, map_apply, simulateQ_pure, pure_apply, map_pure]
  all_goals rfl

/-- The actual admitted Server primitive callback realizes the executable word routing with the same key check, typed ciphertext and optional failures. -/
theorem server_query (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : Word) :
    (simulateQ (realize candidate) (actualServer (KemSK := KemSK) checks query)).run marker =
      simulateQ (server checks) ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate query).run marker) := by
  cases query <;> first
    | exact server_encapsulate candidate checks _ marker
    | simp only [actualServer, RegistrationNativeKemInterface.server, RegistrationNativeKemInterface.other,
      simulateQ_spec_query, simulateQ_pure, old, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize,
      StateT.run, simulateQ_map, server, other]
  all_goals rfl

private theorem beacon_decapsulate (candidate : PqxdhKemIndCca.MlKemSharedSecret) (handle : Option Nat)
    (ciphertext : core.option.Option (Array Std.U8 1088#usize)) (marker : Word) :
    (simulateQ (realize candidate) (actualBeacon (KemSK := KemSK) handle (.decapsulate ciphertext))).run marker =
      simulateQ (beacon handle) ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate (.decapsulate ciphertext)).run marker) := by
  cases ciphertext <;> simp only [actualBeacon, RegistrationNativeKemInterface.beacon, simulateQ_pure, map_pure,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize, StateT.run, simulateQ_map, simulateQ_spec_query, beacon]
  all_goals first | rfl | cases handle
  all_goals simp only [simulateQ_map, simulateQ_spec_query, old, map_apply, simulateQ_pure, pure_apply, map_pure,
    Functor.map_map]
  simp only [realize, Functor.map_map]
  congr 1
  funext reply
  cases reply <;> rfl

/-- The actual Beacon primitive routing retains its opaque generated handle, exact ciphertext, optional failure and unchanged classical operands. -/
theorem beacon_query (candidate : PqxdhKemIndCca.MlKemSharedSecret) (handle : Option Nat)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : Word) :
    (simulateQ (realize candidate) (actualBeacon (KemSK := KemSK) handle query)).run marker =
      simulateQ (beacon handle) ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate query).run marker) := by
  cases query <;> first
    | exact beacon_decapsulate candidate handle _ marker
    | simp only [actualBeacon, RegistrationNativeKemInterface.beacon, RegistrationNativeKemInterface.other,
      simulateQ_spec_query, simulateQ_pure, old, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize,
      StateT.run, simulateQ_map, beacon, other]
  all_goals rfl

/-- The exact Server primitive routing correspondence composes through arbitrary adaptive agreement continuations and the whole word marker state. -/
theorem server_program {Value : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (checks : PqxdhServerAuthExperiment.Checks) (work : OracleComp RegistrationAgreementExecutor.Spec Value) (marker : Word) :
    (simulateQ (realize candidate) (simulateQ (actualServer (KemSK := KemSK) checks) work)).run marker =
      simulateQ (server checks) ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) work).run marker) := by
  simpa only [QueryImpl.simulateQ_compose] using
    (simulateQ_StateT_compose (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate)
      (server (KemSK := KemSK) checks) (realize candidate ∘ₛ actualServer checks)
      (fun query state => (server_query candidate checks query state).symm) work marker).symm

/-- The exact indexed Beacon routing correspondence retains complete adaptive agreement results and the same word marker state. -/
theorem beacon_program {Value : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (handle : Option Nat) (work : OracleComp RegistrationAgreementExecutor.Spec Value) (marker : Word) :
    (simulateQ (realize candidate) (simulateQ (actualBeacon (KemSK := KemSK) handle) work)).run marker =
      simulateQ (beacon handle) ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) work).run marker) := by
  simpa only [QueryImpl.simulateQ_compose] using
    (simulateQ_StateT_compose (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate)
      (beacon (KemSK := KemSK) handle) (realize candidate ∘ₛ actualBeacon handle)
      (fun query state => (beacon_query candidate handle query state).symm) work marker).symm

/-- Complete actual Server agreement, including source admission, executes the candidate-free word controller through the same primitive routing. -/
theorem server_execution (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe <$>
      (simulateQ (realize candidate) (simulateQ (actualServer (KemSK := KemSK) checks)
        (RegistrationAgreementExecutor.server control status authenticated))).run
          RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial =
      simulateQ (server checks) (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate <$>
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated) := by
  rw [server_program, ← simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize]

/-- Complete actual Beacon agreement uses the candidate-free controller with the same indexed decapsulation handle and every source admission branch. -/
theorem beacon_execution (candidate : PqxdhKemIndCca.MlKemSharedSecret) (handle : Option Nat)
    (authenticated : registration.AuthenticatedResponse) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe <$>
      (simulateQ (realize candidate) (simulateQ (actualBeacon (KemSK := KemSK) handle)
        (RegistrationAgreementExecutor.beacon authenticated))).run
          RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial =
      simulateQ (beacon handle) (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate <$>
        RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated) := by
  rw [beacon_program, ← simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_realize]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server_execution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon_execution
