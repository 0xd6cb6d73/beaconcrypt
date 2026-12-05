-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets
/-! The exact whole indexed archival root client inherits the original public A+F allowance. The source proof retains every ordinary test/fresh command, all boundary capture and post work; no whole-run root or total-call certificate is supplied by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds
open PqxdhKemIndCca
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
open RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate (Low Post annotated post program)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
open RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets (LowAgreement)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Active : (Spec (n := n) (source := source)).Domain → Prop
  | .inl (_, query) => LowAgreement query
  | .inr _ => False
instance : DecidablePred (Active (n := n) (source := source)) := fun query => by
  cases query <;> dsimp only [Active] <;> infer_instance

/-- Every actual indexed source operation retains its exact Accept-or-Finish root allowance. -/
theorem word_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source)).Domain) :
    (word (E := E) setup checks query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK))
      (if Active (n := n) (source := source) query then 1 else 0) := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simpa only [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word, Active] using
      RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.low_roots (n := n) (source := source) (E := E) setup checks lowQuery
  · exact RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.word_roots setup checks (.inr (.inl getQuery))
  · exact RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.word_roots setup checks (.inr (.inr postQuery))

private theorem annotated_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (query : Low.Domain) (past : Archive) :
    ((annotated (n := n) (source := source) created query).run past).IsQueryBoundP (Active (n := n) (source := source))
      (if LowAgreement query then 1 else 0) := by
  by_cases counted : LowAgreement query
  all_goals simp [annotated, StateT.run, Active, counted, isQueryBoundP_query_bind_iff]

private theorem annotated_program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (first : OracleComp Low Value) (cap : Nat) (bounded : first.IsQueryBoundP LowAgreement cap) (past : Archive) :
    ((simulateQ (annotated (n := n) (source := source) created) first).run past).IsQueryBoundP (Active (n := n) (source := source)) cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using annotated_counted created query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using annotated_counted created query state) past

private theorem post_counted (work : OracleComp Post Value) :
    (simulateQ (post (n := n) (source := source)) work).IsQueryBoundP (Active (n := n) (source := source)) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  intro query _
  simp [post, Active, isQueryBoundP_query_iff]

/-- Actual indexed capture, normalized reveal and adaptive post work add no agreement call to the first source phase. -/
theorem program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) (cap : Nat) (bounded : first.IsQueryBoundP LowAgreement cap) :
    (program created initial past first after).IsQueryBoundP (Active (n := n) (source := source)) cap := by
  unfold program
  rw [← Nat.add_zero cap]
  apply isQueryBoundP_bind (annotated_program_counted created first cap bounded past)
  intro result _
  rw [← Nat.zero_add 0]
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [Active, isQueryBoundP_query_iff]
  · intro terminal _
    exact post_counted _

open RegistrationNativePlatformPublicAdapterArchivalIndexedExpand (service client)
variable (setup : Setup base KemSK) (checks : Checks)
abbrev Client := RegistrationNativeKemServerState.State n source
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (Client (n := n) (source := source) × P) ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (book : Book) (past : Archive)



/-- The complete indexed root service derives its zero/one honest-root allowance from the actual source callback AST. -/
theorem query_roots (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (query : (Spec (n := n) (source := source)).Domain) (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((service setup checks ordinary selected pairs publicKey challenge selectedAccept query).run before).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot
      (if Active (n := n) (source := source) query then 1 else 0) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_roots setup ordinary selected pairs publicKey challenge (exposed selectedAccept query) _ _
    (word_roots (n := n) (source := source) (E := E) setup checks query) before

/-- The actual indexed root client keeps its source call allowance through arbitrary adaptive continuations and mutable private state. -/
theorem program_roots (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (work : OracleComp (Spec (n := n) (source := source)) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (Active (n := n) (source := source)) cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((simulateQ (service setup checks ordinary selected pairs publicKey challenge selectedAccept) work).run before).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_roots setup checks ordinary selected pairs publicKey challenge selectedAccept query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_roots setup checks ordinary selected pairs publicKey challenge selectedAccept query state) before

/-- Full actual KEM preparation, original capture, normalized reveal and adaptive post service add no private root beyond the first source phase. -/
theorem client_roots (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) (cap : Nat)
    (bounded : (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial).IsQueryBoundP LowAgreement cap) :
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _)
  intro prepared _
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _)
  intro before _
  apply (isQueryBoundP_map_iff _ _ _).2
  exact program_roots setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val _ cap
    (program_counted initial.created before.1.1 past
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public) cap bounded) before



/-- The original public classwise budget derives the complete actual root-client A+F cap, including every admitted ordinary test/fresh callback and all later archival post services. -/
theorem public_client_roots (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot (budget.accept + budget.finish) := by
  apply client_roots setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected
  exact RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.public_agreements setup.source.crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds mode (first initial.public) budget bounded

/-- The exact actual-source archival observation reaches one consistent private uniform-root table through explicit ordinary KEM, unconditional correctness, correlated Extract and ordered ordinary HMAC Expand terms. All original Accept/private-creation coordinates and complete later observation remain in the constructed clients. -/
theorem source_uniform_bound (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after previous book past initial).boolDistance
      (PqxdhCorrelatedExpandHybrid.uniformGame (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected)) ≤
      RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.loss setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
        bounds mode first after budget previous book past initial selectedAccept selected +
      PqxdhCorrelatedExtractFamily.advantage setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) +
      ∑ index ∈ Finset.range (budget.accept + budget.finish),
        (PqxdhSecretInputKdf.hmacPrfRealGame setup.hmac (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) index)).boolDistance
        (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) index)) := by
  have initialHop := RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.source_bound setup checks ordinary bounds mode first after budget previous book past
    functional correct initial bounded selectedAccept selected
  rw [RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.expanded_source setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected] at initialHop
  have expandHop := PqxdhCorrelatedExpandHybrid.expanded_uniform_bound setup.hmac
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) (budget.accept + budget.finish)
    (public_client_roots setup checks ordinary bounds mode first after budget previous past initial bounded selectedAccept selected)
  exact (ProbComp.boolDistance_triangle _ _ _).trans (add_le_add initialHop expandHop)


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.word_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.word_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.program_counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.program_counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.query_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.query_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.program_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.program_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.client_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.public_client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.public_client_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.source_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.source_uniform_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds
