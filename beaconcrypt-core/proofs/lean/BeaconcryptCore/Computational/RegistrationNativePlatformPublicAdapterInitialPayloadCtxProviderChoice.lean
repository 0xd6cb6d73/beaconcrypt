-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables
import BeaconcryptCore.Computational.RegistrationNativePairedChoice
/-! Mask the initial key32 in the actual current root/material choice. The exact source full-input allocator still decides references, known side inputs keep their real key schedule and all failures/overflow remain present. Repeated full inputs share the same actual material and reference; this is not a byte-distinctness or nonce-freshness premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice
open PqxdhJointIdentity (Primitives IdentitySeed)
open PqxdhJointGapDh (DhInterface ScalarBytes)
open RegistrationNativeRelatedFamily (Message)
open PqxdhRecordLiftInterface (Slot)
variable {n : Nat}

structure Reference (n : Nat) where
  slot : Slot n
  nonce : CtxRomAuth.CtxNonce

inductive Choice (n : Nat) where
  | known : PqxdhServerAuthKeySchedule.Output → Choice n
  | hidden : Reference n → Choice n

def mask : RegistrationNativePairedChoice.Choice n → Choice n
  | .known output => .known output
  | .hidden reference => .hidden ⟨reference.slot, reference.material.2⟩

noncomputable def choose (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (joint : Primitives) (dh : DhInterface joint) (seed : IdentitySeed) (scalar : ScalarBytes)
    (message : Message) : StateT (RegistrationNativePairedChoice.Prepared n) ProbComp (Option (Choice n)) :=
  Option.map mask <$> RegistrationNativePairedChoice.choose source joint dh seed scalar message

/-- Complete source-input aliases select the same masked executable service without any DH or encoding injectivity premise. -/
theorem choose_alias (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (joint : Primitives) (dh : DhInterface joint) (seed : IdentitySeed) (scalar : ScalarBytes)
    (left right : Message) (same : RegistrationNativeRelatedFamily.input joint dh seed scalar left =
      RegistrationNativeRelatedFamily.input joint dh seed scalar right) :
    choose (n := n) source joint dh seed scalar left = choose source joint dh seed scalar right := by
  unfold choose
  rw [RegistrationNativePairedChoice.choose_alias source joint dh seed scalar left right same]

/-- Actual unprotected source inputs retain the exact earlier root and source key schedule; they do not receive a hidden selected-key reference. -/
theorem choose_known (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (joint : Primitives) (dh : DhInterface joint) (seed : IdentitySeed) (scalar : ScalarBytes)
    (message : Message) (bytes : Pqxdh.Bytes) (root : PqxdhSecretInputKdf.RootOutput)
    (before : RegistrationNativePairedChoice.Prepared n)
    (realized : RegistrationNativeRelatedFamily.input joint dh seed scalar message = some bytes)
    (prepared : before.roots bytes = some root)
    (side : ¬ RegistrationNativeRelatedFamily.Protected (joint.staticDh seed (dh.publicKey scalar)) bytes) :
    (choose source joint dh seed scalar message).run before =
      pure (some (.known (PqxdhServerAuthKeySchedule.fromRoot source root)),
        { before with table := { before.table with demands := before.table.demands + 1 } }) := by
  unfold choose
  rw [StateT.run_map, RegistrationNativePairedChoice.choose_known source joint dh seed scalar message bytes root before realized prepared side]
  rfl

/-- The selected protected source branch returns only its canonical slot and nonce12, while the actual private material/seed table and source World persist. -/
theorem choose_hidden (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (joint : Primitives) (dh : DhInterface joint) (seed : IdentitySeed) (scalar : ScalarBytes)
    (message : Message) (bytes : Pqxdh.Bytes) (root : PqxdhSecretInputKdf.RootOutput)
    (before : RegistrationNativePairedChoice.Prepared n)
    (realized : RegistrationNativeRelatedFamily.input joint dh seed scalar message = some bytes)
    (prepared : before.roots bytes = some root)
    (inside : RegistrationNativeRelatedFamily.Protected (joint.staticDh seed (dh.publicKey scalar)) bytes) :
    (choose source joint dh seed scalar message).run before =
      (fun result => (result.1.map (fun reference => Choice.hidden ⟨reference.slot, reference.material.2⟩),
        { before with table := result.2 })) <$> (RegistrationNativePairedDemand.demand bytes).run before.table := by
  unfold choose
  rw [StateT.run_map, RegistrationNativePairedChoice.choose_hidden source joint dh seed scalar message bytes root before realized prepared inside]
  simp only [Functor.map_map, Option.map_map, Function.comp_def, mask]

/-- The actual material reply forgets key32 before it becomes a command argument. Changing only that key cannot change the masked reference. -/
theorem mask_key (slot : Slot n) (first second : CtxRomAuth.CtxKey) (nonce : CtxRomAuth.CtxNonce) :
    mask (.hidden ⟨slot, (first, nonce)⟩) = mask (.hidden ⟨slot, (second, nonce)⟩) := rfl

private theorem output_facts (slot : Slot n) (before : RegistrationNativePairedServices.State n)
    (result : PqxdhServerAuthKeySchedule.Output × RegistrationNativePairedServices.State n)
    (supported : result ∈ support ((RegistrationNativePairedDemand.output slot).run before)) :
    result.2.slots = before.slots ∧
    result.2.materials.1 slot = some (PqxdhDeploymentHiddenLayout.splitOutput result.1).1 := by
  simp only [RegistrationNativePairedDemand.output, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨material, materialSupport, seed, seedSupport, equal⟩ := supported
  cases equal
  have materialFacts := RegistrationNativePairedDemand.readMaterial_facts slot before material materialSupport
  have seedFacts := RegistrationNativePairedDemand.readSeed_facts slot material.2 seed seedSupport
  exact ⟨seedFacts.2.2.2.1.trans materialFacts.2.2.2.1,
    by rw [PqxdhDeploymentHiddenLayout.split_join, seedFacts.2.2.1]; exact materialFacts.1⟩

/-- Every successful actual masked material demand records the same input-to-reference assignment and retains exactly that key32/nonce12 in the private table. -/
theorem demand_reference (bytes : Pqxdh.Bytes) (before : RegistrationNativePairedServices.State n)
    (reference : RegistrationNativePairedDemand.Reference n) (after : RegistrationNativePairedServices.State n)
    (supported : (some reference, after) ∈ support ((RegistrationNativePairedDemand.demand bytes).run before)) :
    after.slots bytes = some reference.slot ∧ after.materials.1 reference.slot = some reference.material := by
  simp only [RegistrationNativePairedDemand.demand, StateT.run_map, support_map] at supported
  obtain ⟨hiddenResult, reached, equal⟩ := supported
  simp only [RegistrationNativePairedDemand.privateDemand, StateT.run] at reached
  cases assigned : (RegistrationNativePairedServices.reserve bytes before).1 with
  | none =>
    simp only [assigned, mem_support_pure_iff] at reached
    cases reached
    cases equal
  | some slot =>
    simp only [assigned, support_map] at reached
    obtain ⟨output, outputSupport, same⟩ := reached
    cases same
    have actual := output_facts slot (RegistrationNativePairedServices.reserve bytes before).2 output outputSupport
    cases equal
    exact ⟨actual.1 ▸ RegistrationNativePairedServices.reserve_records bytes before slot assigned, actual.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.choose_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.choose_alias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.choose_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.choose_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.choose_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.choose_hidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask_key' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.mask_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.demand_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.demand_reference
