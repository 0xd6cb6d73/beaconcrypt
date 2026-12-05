-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps
/-! The actual Server agreement is reified with explicit private root callbacks. Real callback erasure recovers the existing complete indexed-KEM agreement, including its native generation state. The root instrumentation remains private and survives every ordinary callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Old := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK
abbrev PublicHmacSpec := (PqxdhSecretInputKdf.HmacBlock × Pqxdh.Bytes) →ₒ PqxdhSecretInputKdf.HmacBlock
abbrev Spec := Old (n := n) (source := source) (E := E) (KemSK := KemSK) +
  (RegistrationNativePlatformPublicAdapterArchivalRootService.Spec + PublicHmacSpec)

def embed : QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)

noncomputable def erase (setup : Setup base KemSK) : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (Old (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => (Old (n := n) (source := source) (E := E) (KemSK := KemSK)).query query
  | .inr (.inl request) => pure (.Some (RegistrationAgreementShared.rootResponse setup.source.crypto request))
  | .inr (.inr query) => pure (setup.hmac.eval query.1 query.2)

/-- The unchanged ordinary KEM client embeds with its same complete reply, rather than a replacement source assumption. -/
theorem embed_real (setup : Setup base KemSK) (work : OracleComp (Old (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) :
    simulateQ (erase setup) (simulateQ embed work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, embed, erase, ih]

noncomputable def agreementCore (checks : Checks) : QueryImpl RegistrationAgreementExecutor.Spec
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .root request => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request))
  | .convertPublic key => simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemServerInterface.primitive checks (.convertPublic key)))
  | .convertSecret role => simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemServerInterface.primitive checks (.convertSecret role)))
  | .generate role => simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemServerInterface.primitive checks (.generate role)))
  | .encapsulate key => simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemServerInterface.primitive checks (.encapsulate key)))
  | .decapsulate ciphertext => simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemServerInterface.primitive checks (.decapsulate ciphertext)))
  | .dh request => simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemServerInterface.primitive checks (.dh request)))

noncomputable def agreement (checks : Checks) : QueryImpl RegistrationAgreementExecutor.Spec
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query => do
  simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
    (RegistrationNativeKemServerInterface.modify fun state => {state with server := {state.server with world :=
      {state.server.world with requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded query}}}))
  agreementCore checks query

/-- Real root erasure keeps every actual primitive callback and returns the same typed root response. -/
theorem agreementCore_real (setup : Setup base KemSK) (checks : Checks) (query : RegistrationAgreementExecutor.Spec.Domain) :
    simulateQ (erase setup) (agreementCore (n := n) (source := source) (E := E) checks query) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemServerInterface.agreementCore setup checks query) := by
  cases query <;> simp [agreementCore, embed_real, erase, RegistrationNativeKemServerInterface.agreementCore]

/-- Reifying the honest root retains the exact native request log and all ordinary agreement state effects. -/
theorem agreement_real (setup : Setup base KemSK) (checks : Checks) (query : RegistrationAgreementExecutor.Spec.Domain) :
    simulateQ (erase setup) (agreement (n := n) (source := source) (E := E) checks query) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemServerInterface.agreement setup checks query) := by
  simp only [agreement, RegistrationNativeKemServerInterface.agreement, simulateQ_bind, embed_real, agreementCore_real]

/-- An arbitrary extracted agreement continuation retains its exact old ordinary-KEM program after erasing the private root callback. -/
theorem agreement_program (setup : Setup base KemSK) (checks : Checks)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) :
    simulateQ (erase setup) (simulateQ (agreement (n := n) (source := source) (E := E) checks) work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ (RegistrationNativeKemServerInterface.agreement setup checks) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, agreement_real, ih]

noncomputable def begin (checks : Checks) (authenticated : registration.AuthenticatedInit) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM agreement.AgreementEffect) := do
  let before ← simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)
  simulateQ (agreement checks) (RegistrationReplaySchedule.begin before.server.control authenticated before.server.consumed)

/-- The complete actual generated Server agreement is preserved, including its original control/replay state, with no whole-run equation supplied. -/
theorem begin_real (setup : Setup base KemSK) (checks : Checks) (authenticated : registration.AuthenticatedInit) :
    simulateQ (erase setup) (begin (n := n) (source := source) (E := E) checks authenticated) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemSdkCompiler.begin setup checks authenticated) := by
  simp only [begin, RegistrationNativeKemSdkCompiler.begin, simulateQ_bind, embed_real, agreement_program]

noncomputable def current (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Range query) :=
  simulateQ embed (RegistrationNativePlatformPublicAdapterArchivalKemInterface.current query)

noncomputable def afterAuthentication (checks : Checks) (authenticated : registration.AuthenticatedInit) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) := do
  let before ← simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)
  if before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
  else do
    let admitted ← current .reserve
    if admitted then do
      let completed ← begin checks authenticated
      match completed with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.ServerComplete accepted) => current (.retain accepted)
      | .ok _ => pure (.ok none)
    else pure (.ok none)

/-- The corrected mandatory-authentication continuation retains its actual replay test, stateful reservation and one-use retention after honest-root reification. -/
theorem afterAuthentication_real (setup : Setup base KemSK) (checks : Checks)
    (authenticated : registration.AuthenticatedInit) :
    simulateQ (erase setup) (afterAuthentication (n := n) (source := source) (E := E) checks authenticated) =
      RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterAuthentication setup checks authenticated := by
  simp only [afterAuthentication, RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterAuthentication,
    simulateQ_bind, embed_real]
  congr 1
  funext before
  split
  · rfl
  · simp only [current, simulateQ_bind, embed_real]
    congr 1
    funext admitted
    split
    · simp only [simulateQ_bind, begin_real]
      congr 1
      funext completed
      cases completed with
      | fail error | div => rfl
      | ok outcome => cases outcome <;> simp only [embed_real, simulateQ_pure]
    · rfl

noncomputable def afterPin (checks : Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) :=
  match pin with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok .None => pure (.ok none)
  | .ok (.Some pin) => do
      let checked ← current (.authenticate pin packet)
      match checked with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (_events, .Accepted authenticated) => afterAuthentication checks authenticated
      | .ok _ => pure (.ok none)

/-- Recomputed pin and mandatory authentication retain all failure branches around the exact instrumented agreement. -/
theorem afterPin_real (setup : Setup base KemSK) (checks : Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    simulateQ (erase setup) (afterPin (n := n) (source := source) (E := E) checks packet pin) =
      RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterPin setup checks packet pin := by
  cases pin with
  | fail error | div => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some pin =>
      simp only [afterPin, RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterPin,
        current, simulateQ_bind, embed_real]
      congr 1
      funext checked
      cases checked with
      | fail error | div => rfl
      | ok output =>
        rcases output with ⟨events, outcome⟩
        cases outcome <;> first | rfl | exact afterAuthentication_real setup checks _

noncomputable def accept (checks : Checks) (packet : registration.InitPacket) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) := do
  let pin ← current .pin
  afterPin checks packet pin

/-- Actual complete Accept retains the same source control and pin semantics under private-root erasure. -/
theorem accept_real (setup : Setup base KemSK) (checks : Checks) (packet : registration.InitPacket) :
    simulateQ (erase setup) (accept (n := n) (source := source) (E := E) checks packet) =
      RegistrationNativePlatformPublicAdapterArchivalKemAccept.accept setup checks packet := by
  simp only [accept, RegistrationNativePlatformPublicAdapterArchivalKemAccept.accept,
    current, simulateQ_bind, embed_real, afterPin_real]

noncomputable def typedAccept (checks : Checks) (packet : registration.InitPacket) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option Nat)) := do
  simulateQ embed (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
    (RegistrationNativeKemServerInterface.modify fun before => { before with parsedAccepts := before.parsedAccepts + 1 }))
  accept checks packet

/-- The current typed parsed-attempt counter precedes the complete unchanged source acceptance path. -/
theorem typedAccept_real (setup : Setup base KemSK) (checks : Checks) (packet : registration.InitPacket) :
    simulateQ (erase setup) (typedAccept (n := n) (source := source) (E := E) checks packet) =
      RegistrationNativePlatformPublicAdapterArchivalKemAccept.typedAccept setup checks packet := by
  simp only [typedAccept, RegistrationNativePlatformPublicAdapterArchivalKemAccept.typedAccept,
    simulateQ_bind, embed_real, accept_real]

section Instrumentation
variable {S : Type}
variable (ordinary : QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
variable (setup : Setup base KemSK)
variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
  (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))

/-- Ordinary source callbacks and honest root derivations share one persistent private Book; ordinary callbacks cannot reset it. -/
noncomputable def implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (StateT (S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, before.2))) <$> (ordinary query).run before.1
  | .inr (.inl request) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter setup.source setup.hmac extractImpl request).run before.2
  | .inr (.inr query) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootService.publicHmac setup.hmac extractImpl query.1 query.2).run before.2

/-- Real instrumentation erases locally to the same ordinary callback or actual fixed source root on every input state. -/
theorem query_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id Prod.fst <$>
      (implementation ordinary setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac) query).run before =
      (simulateQ ordinary (erase setup query)).run before.1 := by
  cases query with
  | inl query =>
      simp only [implementation, erase, StateT.run, simulateQ_spec_query, Functor.map_map, Prod.map, id_eq]
      exact id_map _
  | inr selected =>
    cases selected with
    | inl request =>
      have same := congrArg (Functor.map (fun reply => (reply, before.1)))
        (RegistrationNativePlatformPublicAdapterArchivalRootService.real_reply setup.source setup.hmac correct request before.2)
      simpa only [implementation, erase, StateT.run, simulateQ_pure, StateT.run_pure,
        Functor.map_map, Prod.map, id_eq, map_pure, StateT.monad_pure_def, StateT.pure] using same
    | inr query =>
      have same := congrArg (Functor.map (fun reply => (reply, before.1)))
        (RegistrationNativePlatformPublicAdapterArchivalRootService.public_real setup.hmac query.1 query.2 before.2)
      simpa only [implementation, erase, StateT.run, simulateQ_pure, StateT.run_pure,
        Functor.map_map, Prod.map, id_eq, map_pure, StateT.monad_pure_def, StateT.pure] using same

/-- Real honest-root instrumentation preserves every adaptive ordinary continuation and operational poststate, for arbitrary earlier honest and public cache history. -/
theorem program_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id Prod.fst <$>
      (simulateQ (implementation ordinary setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) work).run before =
      (simulateQ ordinary (simulateQ (erase setup) work)).run before.1 := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_real ordinary setup correct) work before

/-- Reifying the complete actual Server agreement neither alters its generated scalar nor forgets any ordinary state or private KEM pool. -/
theorem begin_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (checks : Checks) (authenticated : registration.AuthenticatedInit)
    (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id Prod.fst <$>
      (simulateQ (implementation ordinary setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
        (begin checks authenticated)).run before =
      (simulateQ ordinary (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemSdkCompiler.begin setup checks authenticated))).run before.1 := by
  rw [program_real ordinary setup correct, begin_real]

/-- The actual corrected full typed acceptance can accumulate private root receipts while preserving every native and platform source poststate. -/
theorem typedAccept_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (checks : Checks) (packet : registration.InitPacket)
    (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id Prod.fst <$>
      (simulateQ (implementation ordinary setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
        (typedAccept checks packet)).run before =
      (simulateQ ordinary (RegistrationNativePlatformPublicAdapterArchivalKemAccept.typedAccept setup checks packet)).run before.1 := by
  rw [program_real ordinary setup correct, typedAccept_real]

end Instrumentation

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.begin_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.begin_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.accept_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.accept_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept_source
