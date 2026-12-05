-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomServerCredit

/-! A private counter charges the actual atom-bearing Ready moved by each Server Build before cancellation or any later source outcome. The same closed symbolic frontend therefore has at most one atom-funded Build attempt, including failed sealing, signing and writing. The counter erases to exactly the original execution and introduces no query or caller source equality. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordTargetServerExecution (lower localImpl)
open RegistrationNativeSecretWordAtomSessionCredit (count weight)
open PqxdhKemIndCca
variable {n : Nat} {ι KemSK Value : Type} {base : OracleSpec ι}
variable {source : RegistrationNativeMldsa.Source}

abbrev State (n : Nat) (KemSK : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativeSecretWordTargetSource.State n KemSK source × Nat
open RegistrationNativeSecretWordAtomServerCredit (credit cost)

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
  (route : RawCtxServerRouting.SenderDecoder)
  (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
  (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool)
  (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
  (challenge : MlKem768Ciphertext) (outer : QueryImpl Combined ProbComp)
  (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
local notation "typed" => RegistrationNativeSecretWordTargetSource.typed (n := n)
  setup checks wire route sign input inside provider outer selectedOwner selectedAccept publicPrekey


noncomputable def handler : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (State n KemSK source) ProbComp) :=
  fun query before => (fun result => (result.1, (result.2, before.2 + cost query before.1))) <$>
    (typed query).run before.1

/-- Every actual closed typed callback funds its private attempt charge from its own earlier one-use Ready credit. -/
theorem query_credit (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State n KemSK source)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × State n KemSK source)
    (supported : result ∈ support ((handler setup checks wire route sign input inside selected pairs publicKey challenge outer
      selectedOwner selectedAccept publicPrekey query).run before)) :
    result.2.2 + credit selectedAccept result.2.1 ≤ before.2 + credit selectedAccept before.1 := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have conserved := RegistrationNativeSecretWordAtomServerCredit.query_credit setup checks wire route sign input inside
    selected pairs publicKey challenge outer selectedOwner selectedAccept publicPrekey query before.1 actual called
  dsimp only
  omega

/-- Arbitrary adaptive typed continuations conserve the same source attempt budget, including all refused and failed commands. -/
theorem program_credit (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : State n KemSK source)
    (result : Value × State n KemSK source)
    (supported : result ∈ support ((simulateQ (handler setup checks wire route sign input inside selected pairs publicKey challenge outer
      selectedOwner selectedAccept publicPrekey) work).run before)) :
    result.2.2 + credit selectedAccept result.2.1 ≤ before.2 + credit selectedAccept before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Nat.le_refl _
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact (ih middle.1 middle.2 continued).trans
      (query_credit setup checks wire route sign input inside selected pairs publicKey challenge outer
        selectedOwner selectedAccept publicPrekey query before middle called)

/-- A cold actual source frontend can spend the selected Server atom at most once before every cancellation or later failure. -/
theorem initialized (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (front : RegistrationNativeSecretWordMessage.State source)
    (privateState : RegistrationNativeSecretWordInterpreter.State n KemSK)
    (sessions : front.server.sessions = []) (parsed : front.parsedAccepts = 0)
    (result : Value × State n KemSK source)
    (supported : result ∈ support ((simulateQ (handler setup checks wire route sign input inside selected pairs publicKey challenge outer
      selectedOwner selectedAccept publicPrekey) work).run ((front, privateState), 0))) : result.2.2 ≤ 1 := by
  have conserved := program_credit setup checks wire route sign input inside selected pairs publicKey challenge outer
    selectedOwner selectedAccept publicPrekey work ((front, privateState), 0) result supported
  simp only [credit, sessions, parsed, RegistrationNativeSecretWordAtomSessionCredit.count,
    RegistrationNativeSecretWordLifecycleCounter.available, Nat.zero_le, ite_true, Nat.zero_add] at conserved
  omega

/-- Erasing the private charge retains the exact whole original closed source execution and all source/private poststates. -/
theorem erase (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : RegistrationNativeSecretWordTargetSource.State n KemSK source) (charged : Nat) :
    (fun result => (result.1, result.2.1)) <$>
      (simulateQ (handler setup checks wire route sign input inside selected pairs publicKey challenge outer
        selectedOwner selectedAccept publicPrekey) work).run (before, charged) = (simulateQ typed work).run before := by
  induction work using OracleComp.inductionOn generalizing before charged with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [handler, StateT.run, map_bind, bind_map_left]
    apply bind_congr
    intro current
    exact ih current.1 current.2 _

/-- The original raw full-ledger execution has the same at-most-one atom-funded Build allowance, including malformed and rejected requests. -/
theorem run_one (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (front : RegistrationNativeSecretWordMessage.State source)
    (privateState : RegistrationNativeSecretWordInterpreter.State n KemSK)
    (sessions : front.server.sessions = []) (parsed : front.parsedAccepts = 0)
    (result : Value × (RegistrationNativeLedger.State × State n KemSK source))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto wire serverKeyId bounds
      (handler setup checks wire route sign input inside selected pairs publicKey challenge outer selectedOwner selectedAccept publicPrekey)
      mode work ((front, privateState), 0))) : result.2.2.2 ≤ 1 := by
  rw [RegistrationNativeFullCompiler.compile_run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact initialized setup checks wire route sign input inside selected pairs publicKey challenge outer selectedOwner selectedAccept publicPrekey
    _ front privateState sessions parsed actual called

/-- The counter erases from the complete original raw ledger while retaining its exact same closed source execution. -/
theorem run_erase (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)
    (before : RegistrationNativeSecretWordTargetSource.State n KemSK source) (charged : Nat) :
    (fun result => (result.1, (result.2.1, result.2.2.1))) <$>
      RegistrationNativeFullCompiler.run setup.source.crypto wire serverKeyId bounds
        (handler setup checks wire route sign input inside selected pairs publicKey challenge outer selectedOwner selectedAccept publicPrekey)
        mode work (before, charged) =
      RegistrationNativeFullCompiler.run setup.source.crypto wire serverKeyId bounds typed mode work before := by
  rw [RegistrationNativeFullCompiler.compile_run, RegistrationNativeFullCompiler.compile_run]
  have same := erase setup checks wire route sign input inside selected pairs publicKey challenge outer selectedOwner selectedAccept publicPrekey
    (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds mode work) before charged
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) same
  simpa only [Functor.map_map] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.query_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.query_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.program_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.program_credit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.run_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.run_one

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.run_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAtomSpend.run_erase
