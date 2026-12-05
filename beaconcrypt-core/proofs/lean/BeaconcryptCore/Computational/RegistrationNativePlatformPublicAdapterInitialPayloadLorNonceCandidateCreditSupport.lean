-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAtomServerCredit
/-! The actual open corrected-platform frontend spends its one selected Server capability at most once, including attempts that fail after the capability is moved and before AD hashing or publication. A constructed full-support interpretation transfers operational reachability to the existing current-source callback invariant. This is only a support argument: the actual game probabilities are unchanged. The private attempt counter erases from every adaptive execution with the full source state retained. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport
open RegistrationNativeSecretWordService (Combined)
private instance sampleRange (query : Combined.Domain) : SampleableType (Combined.Range query) := by
  cases query with
  | inl query => cases query <;> infer_instance
  | inr head => infer_instance
private noncomputable def fullOuter : QueryImpl Combined ProbComp := uniformSampleImpl
private theorem full_support {A : Type} (work : OracleComp Combined A) :
    support (simulateQ fullOuter work) = support work :=
  uniformSampleImpl.support_simulateQ work

open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordAtomServerCredit (credit cost)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit (State core typed charged)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (route : RawCtxServerRouting.SenderDecoder) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
local notation "controller" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks canonical source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "native" => RegistrationNativeSecretWordInterpreter.handler setup canonical route sign input inside provider
local notation "runTyped" => typed setup checks wire source route sign input inside selected pairs publicKey challenge
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "closedTyped" => RegistrationNativePlatformSecretWordExecution.typed setup canonical route sign input inside provider fullOuter controller

private theorem close_typed (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State n KemSK Platform source) :
    simulateQ fullOuter ((runTyped query).run before) = (closedTyped query).run before := by
  rw [RegistrationNativePlatformSecretWordExecution.typed_run]
  change simulateQ fullOuter ((fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ native ((controller query).run before.1)).run before.2) =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (fullOuter.mapStateTBase native) ((controller query).run before.1)).run before.2
  rw [simulateQ_map, QueryImpl.simulateQ_mapStateTBase_run]


private theorem inherited_credit (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × State n KemSK Platform source)
    (supported : result ∈ support ((runTyped query).run before)) :
    credit selectedAccept (core source result.2) + cost query (core source before) ≤
      credit selectedAccept (core source before) := by
  have closed : result ∈ support ((closedTyped query).run before) := by
    rw [← close_typed setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before, full_support]
    exact supported
  have conserved := RegistrationNativePlatformSecretWordAtomServerCredit.query_credit setup checks canonical source sign
    selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route input inside selected pairs publicKey challenge fullOuter query before result closed
  cases query with
  | inl coin =>
    simpa only [core, credit, cost, RegistrationNativePlatformSecretWordAtomServerCredit.credit,
      RegistrationNativePlatformSecretWordAtomServerCredit.cost] using conserved
  | inr command =>
    cases command <;> simpa only [core, credit, cost, RegistrationNativePlatformSecretWordAtomServerCredit.credit,
      RegistrationNativePlatformSecretWordAtomServerCredit.cost] using conserved


/-- Every actual open typed callback conserves atom credit, with all current Build failure branches retained. -/
theorem query_credit (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × State n KemSK Platform source)
    (supported : result ∈ support ((runTyped query).run before)) :
    credit selectedAccept (core source result.2) + cost query (core source before) ≤
      credit selectedAccept (core source before) := by
  exact inherited_credit setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before result supported


local notation "chargedTyped" => charged setup checks wire source route sign input inside selected pairs publicKey challenge
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- The actual private counter spends only source-owned credit, even when callbacks fail after take. -/
theorem charged_credit (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source × Nat)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (State n KemSK Platform source × Nat))
    (supported : result ∈ support ((chargedTyped query).run before)) :
    result.2.2 + credit selectedAccept (core source result.2.1) ≤
      before.2 + credit selectedAccept (core source before.1) := by
  simp only [charged, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have conserved := query_credit setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before.1 actual called
  dsimp only
  omega


/-- Every adaptive actual typed continuation conserves the same spent and retained/future credit. -/
theorem program_credit {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source × Nat) (result : A × (State n KemSK Platform source × Nat))
    (supported : result ∈ support ((simulateQ chargedTyped work).run before)) :
    result.2.2 + credit selectedAccept (core source result.2.1) ≤
      before.2 + credit selectedAccept (core source before.1) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Nat.le_refl _
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact (ih middle.1 middle.2 continued).trans (charged_credit setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before middle called)

/-- A cold actual frontend spends atom-bearing moved tokens at most once, even across adaptive failures. -/
theorem initialized {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source)
    (sessions : before.1.1.server.sessions = []) (parsed : before.1.1.parsedAccepts = 0)
    (result : A × (State n KemSK Platform source × Nat))
    (supported : result ∈ support ((simulateQ chargedTyped work).run (before, 0))) : result.2.2 ≤ 1 := by
  have conserved := program_credit setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work (before, 0) result supported
  simp only [core, credit, sessions, parsed, RegistrationNativeSecretWordAtomSessionCredit.count,
    RegistrationNativeSecretWordLifecycleCounter.available, Nat.zero_le, ite_true, Nat.zero_add] at conserved
  omega

/-- Erasing the charge retains the entire actual adaptive source state and every source query. -/
theorem program_erases {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source) (spent : Nat) :
    Prod.map id Prod.fst <$> (simulateQ chargedTyped work).run (before, spent) =
      (simulateQ runTyped work).run before := by
  exact map_run_simulateQ_eq_of_query_map_eq chargedTyped runTyped Prod.fst
    (fun query state => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.charged_erases setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query state.1 state.2) work (before, spent)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.query_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.query_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.charged_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.charged_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.program_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.program_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.program_erases
