-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient
/-! A concrete existing correlated Extract adversary runs the complete actual archival first phase, exact normalized classical reveal and adaptive post client. The same preparation sample supplies the initial native archive fields and operational state. No whole-source/reveal/security premise or fixed-HMAC/ROM equality is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordClient (LowSpec PostSpec)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The complete real family execution keeps the same actual source capture, normalized reveal and post program jointly with its full operational/private poststate. -/
theorem program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.family setup ambient selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterArchivalWordClient.client setup checks created initial past first after)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created initial past first after)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.admitted_program_real setup correct ambient selected pairs publicKey challenge candidate _
    (RegistrationNativePlatformPublicAdapterArchivalWordClient.client_admitted setup checks created initial past first after)]
  exact RegistrationNativePlatformPublicAdapterArchivalWordClient.client_source setup ambient selected pairs publicKey challenge candidate checks
    created initial past first after before

noncomputable def client (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool := do
  let before ← PqxdhCorrelatedExtractFamily.coins initial
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.family setup ambient selected pairs publicKey challenge)
    (RegistrationNativePlatformPublicAdapterArchivalWordClient.client setup checks created before.1.1 past first after)).run before
  pure result.1

/-- The actual same preparation sample supplies both complete native state and initial archival fields before the unchanged first/capture/reveal/post execution. -/
theorem client_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup ambient selected pairs publicKey challenge checks created past first after initial) = (do
        let before ← initial
        let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
          (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created before.1.1 past first after)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)
        pure result.1) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real, bind_pure_comp]
  apply bind_congr
  intro before
  have same := congrArg (Functor.map Prod.fst)
    (program_real setup correct ambient selected pairs publicKey challenge candidate checks created before.1.1 past first after before)
  simpa only [simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using same

noncomputable def sourceGame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) : ProbComp Bool := do
  let candidate ← $ᵗ MlKemSharedSecret
  let before ← initial
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created before.1.1 past first after)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)
  pure result.1

/-- The exact complete archival supplied-candidate Early-source observation has the existing explicit correlated Extract primitive advantage against its consistent random-family experiment. -/
theorem advantage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    (sourceGame setup ambient selected pairs publicKey challenge checks created past first after initial).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client setup ambient selected pairs publicKey challenge checks created past first after initial)) =
      PqxdhCorrelatedExtractFamily.advantage setup.hmac (client setup ambient selected pairs publicKey challenge checks created past first after initial) := by
  simp only [PqxdhCorrelatedExtractFamily.advantage, PqxdhCorrelatedExtractFamily.realGame,
    client_real setup correct, sourceGame]

/-- Complete capture/reveal/post adds no family call; the actual first-phase callback bound derives the root allowance internally for every preparation sample. -/
theorem client_family (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) (cap : Nat)
    (bounded : first.IsTotalQueryBound cap) :
    (client setup ambient selected pairs publicKey challenge checks created past first after initial).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExtractQueryBounds.coins_family initial)
  intro before _
  simp only [bind_pure_comp]
  apply (isQueryBoundP_map_iff _ _ cap).2
  exact RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.program_family setup ambient selected pairs publicKey challenge _ cap before
    (RegistrationNativePlatformPublicAdapterArchivalWordClient.client_roots setup checks created before.1.1 past first after cap bounded)

/-- The exact archival reduction exposes real32+qCoins and random qCoins+64-per-source-callback challenger bills plus128/64-byte family operands/replies, using the internally derived source root count. -/
theorem experiment_bills (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (checks : PqxdhServerAuthExperiment.Checks) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (past : Archive) (first : OracleComp LowSpec Value) (after : RustM Value → Reveal → OracleComp PostSpec Bool)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))) (qCoins cap : Nat)
    (coins : (client setup ambient selected pairs publicKey challenge checks created past first after initial).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins) (bounded : first.IsTotalQueryBound cap) :
    (PqxdhCorrelatedExtractFamily.realGame setup.hmac
      (client setup ambient selected pairs publicKey challenge checks created past first after initial)).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame
      (client setup ambient selected pairs publicKey challenge checks created past first after initial)).IsTotalQueryBound (qCoins + 64 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0)
      (client setup ambient selected pairs publicKey challenge checks created past first after initial) (128 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0)
      (client setup ambient selected pairs publicKey challenge checks created past first after initial) (64 * cap) := by
  have calls := client_family setup ambient selected pairs publicKey challenge checks created past first after initial cap bounded
  exact ⟨PqxdhCorrelatedExtractQueryBounds.realGame_uniform_bound setup.hmac _ qCoins coins,
    PqxdhCorrelatedExtractQueryBounds.randomGame_uniform_bound _ qCoins cap coins calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 128 _ cap calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 _ cap calls⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.client_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.advantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.client_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.client_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordArchiveFamily.experiment_bills
