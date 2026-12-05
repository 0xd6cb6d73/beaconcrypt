-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent
/-! The original Beacon owner-specific sampler is interpreted by the actual Native World coin service, retaining complete Native/platform effects and the private early KEM/root trace. This constructs the classical provider locally rather than assuming a sampler/frame equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E P Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem lift_apply {T X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : T) : (StateT.lift work : StateT T m X) before = (fun reply => (reply, before)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

abbrev State := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

def coinQuery : QueryImpl unifSpec (OracleComp (Ambient (n := n) (source := source) (E := E))) :=
  fun query => (Ambient (n := n) (source := source) (E := E)).query (.inl (.world (.inl query)))

noncomputable def other (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT (Native (n := n) (source := source) (P := P)) ProbComp) := fun query =>
  simulateQ (ambient ∘ₛ coinQuery) (Prod.fst <$>
    (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
      ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)

private theorem actual_coin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.coin) =
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient
        (Pool := RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.ActualPool (n := n) (source := source) (P := P) (KemSK := KemSK)) ambient ∘ₛ coinQuery) := by
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.coin,
    coinQuery, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual]

/-- Real Beacon sampling preserves every actual Native/platform coin effect while leaving the private generated pool and root-occurrence trace unchanged. -/
theorem coins {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (work : ProbComp Value)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.coin work)).run before =
      (fun result => (result.1, (result.2, before.2))) <$>
        (simulateQ (ambient ∘ₛ coinQuery) work).run before.1 := by
  rw [← QueryImpl.simulateQ_compose, actual_coin, QueryImpl.simulateQ_compose]
  simpa only [QueryImpl.simulateQ_compose] using
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.ambient_run ambient (simulateQ coinQuery work) before.1 before.2

/-- The actual nested Beacon primitive uses the locally constructed classical sampler and the same full private early-provider/root-trace transition; no owner/environment or native/platform effect is omitted. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (request : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual setup owner oneTime request).run owners).run environment)).run before =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup (other setup ambient owner oneTime)
          selected pairs publicKey challenge candidate request).run before := by
  rcases request with (ordinaryQuery | kemQuery) | rootRequest
  · rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.other,
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconSampler.sample_interpreted, QueryImpl.simulateQ_compose, coins]
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual, other, StateT.run, Functor.map_map, Prod.mk.eta]
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual,
      StateT.run, lift_apply, map_apply, simulateQ_map, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual, Functor.map_map, Prod.map_def, id_eq]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual,
      StateT.run, lift_apply, map_apply, simulateQ_map, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual, Functor.map_map, Prod.map_def, id_eq]

/-- Every adaptive actual Beacon primitive continuation factors through that same concrete provider and retains its whole reply, owners/environment and Native/platform/private poststate. -/
theorem program {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK) Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual setup owner oneTime) work).run owners).run environment)).run before =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup (other setup ambient owner oneTime)
          selected pairs publicKey challenge candidate) work).run before := by
  induction work using OracleComp.inductionOn generalizing owners environment before with
  | pure value => rfl
  | query_bind request next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [query]
    simp only [bind_map_left, map_bind, ih]

/-- The original current-source Beacon agreement core executes with the concrete Early provider, exact owner-specific classical sampler and full original nested/native/provider state. -/
theorem agreementCore_program {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore setup owner oneTime) work).run owners).run environment)).run before =
      (fun result => (((result.1, owners), environment), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup (other setup ambient owner oneTime)
          selected pairs publicKey challenge candidate)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon (some owner.kemHandle)) work)).run before := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.agreementCore_program]
  exact program setup ambient selected pairs publicKey challenge candidate owner oneTime _ owners environment before

/-- The evaluated executable Word Beacon controller is the actual nested source Beacon agreement core, with identical owners/environment, full Native/platform/private state and original pre-clear root occurrences. -/
theorem beacon_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    (fun result => (((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate <$> result.1, owners), environment),
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup (other setup ambient owner oneTime)
        selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle))
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore setup owner oneTime)
        (RegistrationAgreementExecutor.beacon authenticated)).run owners).run environment)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [agreementCore_program]
  have same := congrArg (Functor.map (fun result => (((result.1, owners), environment), result.2)))
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon.beacon_execution setup (other setup ambient owner oneTime)
      selected pairs publicKey challenge candidate (some owner.kemHandle) authenticated before)
  simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output,
    QueryImpl.simulateQ_compose] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.agreementCore_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.agreementCore_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconProvider.beacon_source
