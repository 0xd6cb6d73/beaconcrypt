-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds
/-! Every root descriptor reached by the complete typed Server word callback is source-admitted: its literal first32 bytes are FF and its label is PQXDH. This removes malformed-root fallback at this actual controller, without a caller source-normality or successful-run premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (Spec RootQuery)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}

def Admitted : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl (.inr selected)) => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selected.1
  | _ => True

private theorem zero_admitted (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (bounded : work.IsQueryBoundP (RootQuery (KemSK := KemSK)) 0) :
    work.AllQueriesSatisfy (Admitted (KemSK := KemSK)) := by
  have noRoot : work.AllQueriesSatisfy (fun query => ¬ RootQuery (KemSK := KemSK) query) :=
    (isQueryBoundP_zero_iff work _).1 (by simpa only [not_not] using bounded)
  apply noRoot.mono
  intro query absent
  rcases query with query | ((query | selected) | publicQuery)
  · trivial
  · trivial
  · exact False.elim (absent True.intro)
  · trivial

/-- The actual native logging/primitive compiler preserves the source FF32 prefix and PQXDH label on every admitted word request. -/
theorem agreement_admitted (checks : PqxdhServerAuthExperiment.Checks)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (valid : RegistrationNativePlatformPublicAdapterArchivalWordQueries.Admitted selected) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks selected).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  by_cases isRoot : RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root selected
  · rcases selected with ⟨query, word⟩
    cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root, RegistrationAgreementRootBounds.counted] at isRoot
    simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, Admitted]
    intro _
    exact valid
  · exact zero_admitted _ (by simpa only [isRoot, ite_false] using
      RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.agreement_roots (n := n) (source := source) (E := E) (KemSK := KemSK) checks selected)

/-- Native callback compilation retains admission through arbitrary adaptive word agreement continuations. -/
theorem program_admitted (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (valid : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalWordQueries.Admitted) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks) work).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at valid
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (agreement_admitted checks query valid.1) (fun reply => ih reply (valid.2 reply))

private theorem get_admitted :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get (n := n) (source := source) (E := E) (KemSK := KemSK)).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, Admitted]

private theorem current_admitted (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (n := n) (source := source) (KemSK := KemSK) query).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, Admitted]

/-- Actual replay-controlled Server entry submits only fixed-label source roots, even on failed and rejected continuations. -/
theorem begin_admitted (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.begin
  apply allQueriesSatisfy_bind get_admitted
  intro before
  split
  · trivial
  · exact program_admitted checks _ (RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_admitted _ _ _)

private theorem finish_admitted (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord (n := n) (source := source) (E := E) (KemSK := KemSK) result).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  cases result with
  | fail error | div => trivial
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> first | trivial | exact current_admitted _

/-- Actual stateful reservation and one-use retention retain source-root admission on every callback branch. -/
theorem afterAuthentication_admitted (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication
  apply allQueriesSatisfy_bind get_admitted
  intro before
  split
  · trivial
  · apply allQueriesSatisfy_bind (current_admitted _)
    intro admitted
    split
    · exact allQueriesSatisfy_bind (begin_admitted checks authenticated) finish_admitted
    · trivial

/-- Mandatory source authentication, its actual events and pin failures preserve admission around the complete word agreement. -/
theorem afterPin_admitted (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet pin).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  cases pin with
  | fail error | div => trivial
  | ok optional =>
    cases optional with
    | none => trivial
    | some pin =>
      unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin
      apply allQueriesSatisfy_bind (current_admitted _)
      intro checked
      cases checked with
      | fail error | div => trivial
      | ok output =>
        rcases output with ⟨events, result⟩
        cases result <;> first | trivial | exact afterAuthentication_admitted checks _

/-- Complete actual word Accept submits only the source-shaped fixed-label root descriptors. -/
theorem accept_admitted (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.accept
  exact allQueriesSatisfy_bind (current_admitted .pin) (afterPin_admitted checks packet)

/-- Complete typed source admission is derived internally from the actual controller and every native callback, with no supplied normality or successful-root premise. -/
theorem typedAccept_admitted (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put, Admitted]
  · intro _
    exact accept_admitted checks packet

noncomputable def sourceReal {S : Type} (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)
  | .inl query => ordinary (.inl query)
  | .inr (.inl (.inl query)) => ordinary (.inr query)
  | .inr (.inl (.inr selected)) => pure (.Some (RegistrationAgreementShared.rootResponse parameters.crypto
      (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request selected.1 selected.2 candidate)))
  | .inr (.inr selected) => pure (hmac.eval selected.1 selected.2)

private theorem query_source {S : Type} (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (admitted : Admitted (KemSK := KemSK) query) :
    RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real parameters hmac ordinary candidate query =
      sourceReal parameters hmac ordinary candidate query := by
  rcases query with query | ((query | selected) | publicQuery)
  · rfl
  · rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real,
      (show RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selected.1 from admitted), ite_true, sourceReal]
  · rfl

/-- Admitted adaptive word programs use the literal actual source-root service on every reached branch, so malformed-request fallback is unnecessary. -/
theorem program_source {S : Type} (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (valid : work.AllQueriesSatisfy (Admitted (KemSK := KemSK))) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.real parameters hmac ordinary candidate) work =
      simulateQ (sourceReal parameters hmac ordinary candidate) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at valid
    simp only [simulateQ_bind, simulateQ_spec_query, query_source parameters hmac ordinary candidate query valid.1,
      fun reply => ih reply (valid.2 reply)]

/-- Complete typed Server family-real interpretation keeps the literal source HKDF root, actual ordinary callbacks and whole operational poststate, with admission discharged internally. -/
theorem typedAccept_family_real {S : Type} (parameters : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (correct : PqxdhSecretInputKdf.SourceRootCorrect parameters hmac)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : S) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl hmac candidate)
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation hmac ordinary)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before) =
      (simulateQ (sourceReal parameters hmac ordinary candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.program_real parameters hmac correct,
    program_source parameters hmac ordinary candidate _ (typedAccept_admitted checks packet)]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.agreement_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.agreement_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.program_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.begin_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.begin_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.afterAuthentication_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.afterAuthentication_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.afterPin_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.afterPin_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.accept_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.accept_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_family_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_family_real

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission
