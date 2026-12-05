-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission
/-! The ordinary service of the correlated Extract client is instantiated by the actual early symbolic KEM provider and the complete native/Current platform callbacks. Its executable definition has no candidate argument. Real-family interpretation retains the actual higher typed Accept execution and its whole native/platform state; full high-source and Beacon continuation composition remains separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider (Ambient Native State)
variable {I KemSK E P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}

noncomputable def ordinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.liftAmbient ambient query
  | .inr (.inl query) => RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.liftAmbient ambient (.inl (.primitive query))
  | .inr (.inr query) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr query)).run before.2

/-- The ordinary service uses actual native/Current callbacks and the same generated symbolic KEM table; its real comparison differs only at the explicitly interpreted root descriptor. -/
theorem symbolic_eq (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.sourceReal setup.source setup.hmac
      (ordinary setup ambient selected pairs publicKey challenge) candidate =
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.symbolic setup ambient selected pairs publicKey challenge candidate := by
  funext query
  rcases query with query | (((query | query) | root) | publicQuery) <;> rfl

/-- The concrete family-real client retains the actual full typed Accept result, native/platform state and evaluated private provider history, with root admission discharged internally. -/
theorem typedAccept_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
          (ordinary setup ambient selected pairs publicKey challenge))
            (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_family_real setup.source setup.hmac correct,
    symbolic_eq]
  exact RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.typedAccept_source
    setup ambient selected pairs publicKey challenge candidate checks packet before

/-- The exact actual typed source callback retains every full native/platform observer while its generated KEM pool remains private. -/
theorem bit_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) :
    (fun result => observe result.1 result.2.1) <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
          (ordinary setup ambient selected pairs publicKey challenge))
            (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before) =
      (fun result => observe result.1 result.2.1) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate)
          (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before) := by
  have same := congrArg (Functor.map (fun result : RustM (Option Nat) ×
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.ActualState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
        observe result.1 result.2.1))
    (typedAccept_real setup correct ambient selected pairs publicKey challenge candidate checks packet before)
  simpa only [Functor.map_map, Prod.map_def, id_eq, RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project] using same

noncomputable def client (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) :
    OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool :=
  RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge) initial
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) (fun result state => observe result state.1)

/-- A fixed real family keeps the same concrete early-provider typed callback, actual preparation sampler and complete native/platform observer. -/
theorem client_real (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) (candidate : MlKemSharedSecret) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup ambient selected pairs publicKey challenge checks packet initial observe) = (do
        let before ← initial
        let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate)
          (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before)
        pure (observe result.1 result.2.1)) := by
  simp only [client, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client,
    simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real, simulateQ_map, bind_pure_comp]
  apply bind_congr
  intro before
  exact bit_real setup correct ambient selected pairs publicKey challenge candidate checks packet before observe

noncomputable def sourceGame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) : ProbComp Bool := do
  let candidate ← $ᵗ MlKemSharedSecret
  let before ← initial
  let result ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before)
  pure (observe result.1 result.2.1)

/-- The actual supplied-word typed callback has exactly the named ordinary correlated Extract family advantage, with the concrete early provider, sampler and native/platform observer in the reduction value. -/
theorem advantage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) :
    (sourceGame setup ambient selected pairs publicKey challenge checks packet initial observe).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client setup ambient selected pairs publicKey challenge checks packet initial observe)) =
      PqxdhCorrelatedExtractFamily.advantage setup.hmac (client setup ambient selected pairs publicKey challenge checks packet initial observe) := by
  simp only [PqxdhCorrelatedExtractFamily.advantage, PqxdhCorrelatedExtractFamily.realGame,
    client_real setup correct, sourceGame]

/-- This is equality of the complete sampling programs, not only equality of their evaluated output distributions. -/
theorem real_eq_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) :
    PqxdhCorrelatedExtractFamily.realGame setup.hmac (client setup ambient selected pairs publicKey challenge checks packet initial observe) =
      sourceGame setup ambient selected pairs publicKey challenge checks packet initial observe := by
  simp only [PqxdhCorrelatedExtractFamily.realGame, client_real setup correct, sourceGame]

/-- The concrete early-provider callback reduction carries the internally derived one-family-query allowance for every native/platform reply. -/
theorem family_calls (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) :
    (client setup ambient selected pairs publicKey challenge checks packet initial observe).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily 1 :=
  RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_family setup.hmac
    (ordinary setup ambient selected pairs publicKey challenge) initial checks packet (fun result state => observe result state.1)

/-- The actual supplied-word callback and the family challenger carry explicit sampling and128/64-byte operand bills; the ordinary native sampler allowance remains separately certified. -/
theorem bills (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (initial : ProbComp (State (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (observe : RustM (Option Nat) → Native (n := n) (source := source) (P := P) → Bool) (qCoins : Nat)
    (coins : (client setup ambient selected pairs publicKey challenge checks packet initial observe).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins) :
    (sourceGame setup ambient selected pairs publicKey challenge checks packet initial observe).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame (client setup ambient selected pairs publicKey challenge checks packet initial observe)).IsTotalQueryBound (qCoins + 64) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0)
      (client setup ambient selected pairs publicKey challenge checks packet initial observe) 128 ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0)
      (client setup ambient selected pairs publicKey challenge checks packet initial observe) 64 := by
  have family := family_calls setup ambient selected pairs publicKey challenge checks packet initial observe
  constructor
  · rw [← real_eq_source setup correct ambient selected pairs publicKey challenge checks packet initial observe]
    exact PqxdhCorrelatedExtractQueryBounds.realGame_uniform_bound setup.hmac _ qCoins coins
  · exact ⟨PqxdhCorrelatedExtractQueryBounds.randomGame_uniform_bound _ qCoins 1 coins family,
      PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 128 _ 1 family,
      PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 _ 1 family⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.symbolic_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.symbolic_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.typedAccept_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.typedAccept_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.bit_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.bit_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.client_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.advantage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.real_eq_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.real_eq_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.family_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.family_calls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily.bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNativeFamily
