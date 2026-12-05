-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyAtom
/-! The actual Early provider preserves an existing first-getter phase and later exposed getters return literal words. Full native/Current effects and the private root trace retain that phase; no root/input uniqueness or public-key injectivity is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
variable {I KemSK T : Type} {base : OracleSpec I}

/-- Every concrete Early transition keeps an already installed first-getter phase. -/
theorem early_phase (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (ready : before.2.isSome)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge query).run before)) :
    result.2.2 = before.2 := by
  rcases before with ⟨pool, marker⟩
  cases marker with
  | none => cases ready
  | some marker =>
    rcases query with (query | key) | query | key
    all_goals simp only [RegistrationNativeSecretWordKemEarly.early,
      RegistrationNativeSecretWordKemProvider.ordinary, StateT.run, support_map] at supported
    all_goals obtain ⟨actual, _sampled, same⟩ := supported
    all_goals cases same
    all_goals rfl

/-- An actual exposed getter after first use cannot emit another atom. -/
theorem early_getter (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey key : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (ready : before.2.isSome)
    (result : (MlKem768Ciphertext × Word) × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge (.inr (.inr key))).run before)) :
    result.1.2 ≠ .atom := by
  intro atom
  have actual : ((result.1.1, Word.atom), result.2) ∈ support
      ((RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge (.inr (.inr key))).run before) := by
    simpa only [← atom] using supported
  have first := (RegistrationNativeSecretWordKemEarlyAtom.getter baseImpl kem selected pairs publicKey key challenge result.1.1 before result.2 actual).1
  simp only [first, Option.isSome_none, Bool.false_eq_true] at ready

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)

/-- Native primitive work, generated-pool operations and root evaluation preserve an existing private getter phase. -/
theorem primitive_phase
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK))
    (ready : before.2.2.isSome)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup other selected pairs publicKey challenge candidate query).run before)) :
    result.2.2.2 = before.2.2 := by
  rcases query with (native | routed) | root
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic, StateT.run, support_map] at supported
    obtain ⟨actual, _sampled, same⟩ := supported
    cases same
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic, StateT.run, support_map] at supported
    obtain ⟨actual, sampled, same⟩ := supported
    cases same
    exact early_phase setup.baseImpl setup.kem selected pairs publicKey challenge (.inr routed) before.2 ready actual sampled
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl

/-- Keeping the complete ordered original root trace does not reset the actual first-getter phase. -/
theorem trace_phase
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (ready : before.2.1.2.isSome)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup other selected pairs publicKey challenge candidate query).run before)) :
    result.2.2.1.2 = before.2.1.2 := by
  obtain ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ supported
  simpa only [same] using primitive_phase setup other selected pairs publicKey challenge candidate query (before.1, before.2.1) ready actual sampled

/-- Later primitive Server encapsulation replies are literal even while preserving arbitrary native state. -/
theorem primitive_getter (key : MlKem768PublicKey)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK))
    (ready : before.2.2.isSome)
    (result : (MlKem768Ciphertext × Word) ×
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup other selected pairs publicKey challenge candidate
        (.inl (.inr (.inr key)))).run before)) :
    result.1.2 ≠ .atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic, StateT.run, support_map] at supported
  obtain ⟨actual, sampled, same⟩ := supported
  cases same
  exact early_getter setup.baseImpl setup.kem selected pairs publicKey key challenge before.2 ready actual sampled

/-- Original root-query tracing keeps the same later literal Server getter reply. -/
theorem trace_getter (key : MlKem768PublicKey)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (ready : before.2.1.2.isSome)
    (result : (MlKem768Ciphertext × Word) ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup other selected pairs publicKey challenge candidate
        (.inl (.inr (.inr key)))).run before)) :
    result.1.2 ≠ .atom := by
  obtain ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ supported
  simpa only [same] using primitive_getter setup other selected pairs publicKey challenge candidate key (before.1, before.2.1) ready actual sampled

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {P E : Type} {source : RegistrationNativeMldsa.Source}

/-- Every actual full Current/native/root/HMAC callback preserves an already-present provider phase; native state effects and the complete root trace are unrestricted. -/
theorem current_phase
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (ready : before.2.1.2.isSome)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate query).run before)) :
    result.2.2.1.2 = before.2.1.2 := by
  rcases query with native | kernel | hash
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      StateT.run, support_map] at supported
    obtain ⟨actual, _sampled, same⟩ := supported
    cases same
    rfl
  · exact trace_phase setup (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
      selected pairs publicKey challenge candidate kernel before ready result supported
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl

/-- The complete actual Current service internally excludes atoms on every later Server getter; the caller supplies only the already-used phase fact. -/
theorem current_getter
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (key : MlKem768PublicKey)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (ready : before.2.1.2.isSome)
    (result : (MlKem768Ciphertext × Word) ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate
        (.inr (.inl (.inl (.inr (.inr key)))))).run before)) :
    result.1.2 ≠ .atom :=
  trace_getter setup (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
    selected pairs publicKey challenge candidate key before ready result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.early_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.early_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.early_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.early_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.primitive_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.primitive_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.trace_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.trace_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.primitive_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.primitive_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.trace_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.trace_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.current_getter
