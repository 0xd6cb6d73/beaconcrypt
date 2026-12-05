-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues
/-! Connect one actual retained Word binding and its exact chronological private reference. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair (entryReference reference root)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace (Trace)
variable {I KemSK E P : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}

/-- One actual successful typed Accept relates its retained Binding, completed root reply and private root reference at the same chronological Word index. -/
theorem typedAccept_same_index (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (paired : before.1.2.2.map entryReference = before.2.2)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, ⟨none, none, []⟩))) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.retained = [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after.1.1.2.2[index].original = binding.root.original ∧ after.1.1.2.2[index].word = binding.root.word ∧
      after.1.1.2.2[index].reply = .Some binding.accepted.root.bytes ∧
      after.1.2.2[index]? = some (some binding.root.key) := by
  obtain ⟨binding, appended, handleEq, packetEq, index, bound, original, recordedWord, reply⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.typedAccept_joint setup checks ambient selected pairs publicKey challenge candidate exposed
      (root setup.hmac) packet handle (before, ⟨none, none, []⟩) after supported
  have retained : after.2.retained = [binding] := by simpa using appended
  have descriptors := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_descriptors
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    checks packet before (.ok (some handle), after) supported
  have admitted := descriptors.2 binding (by rw [retained]; simp)
  have histories := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_program_pair setup ambient selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) (before, ⟨none, none, []⟩) (.ok (some handle), after) paired supported
  refine ⟨binding, index, bound, retained, handleEq, packetEq, original, recordedWord, reply, ?_⟩
  rw [← histories]
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some]
  simp [entryReference, reference, original, recordedWord, admitted, RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root.key]


/-- The same accepted Server root is exactly the value of its privately recorded reference in the final memo. -/
theorem typedAccept_memo_root (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, ⟨none, none, []⟩))) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.retained = [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after.1.1.2.2[index].original = binding.root.original ∧ after.1.1.2.2[index].word = binding.root.word ∧
      after.1.2.2[index]? = some (some binding.root.key) ∧ after.1.2.1.roots binding.root.key = binding.accepted.root.bytes := by
  obtain ⟨binding, index, bound, retained, handleEq, packetEq, original, recordedWord, reply, ref⟩ :=
    typedAccept_same_index setup ambient selected pairs publicKey challenge candidate exposed checks packet handle before after prior.2.2.1 supported
  have finalInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program setup ambient selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) (before, ⟨none, none, []⟩) (.ok (some handle), after) prior supported
  have values := congrArg (fun entries => entries[index]?) finalInv.2.2.2
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Replies,
    List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some, reply,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs, List.getElem?_map, ref] at values
  refine ⟨binding, index, bound, retained, handleEq, packetEq, original, recordedWord, ref, ?_⟩
  simpa using values.symm


/-- The reference token contains the actual public agreement fields and no root bytes. -/
def referenceServer (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding) : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server :=
  ⟨⟨binding.accepted.pending, binding.accepted.binding⟩, binding.root.key⟩

/-- Private memo restoration recovers the exact retained native agreement. -/
theorem referenceServer_native (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (value : roots binding.root.key = binding.accepted.root.bytes) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native roots (referenceServer binding) = binding.accepted := by
  cases accepted : binding.accepted with
  | mk pending bindingFields rootValue =>
    cases rootValue
    simp_all [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native, referenceServer]


/-- The actual successful retain leaf and reference-restored agreement belong to the same Binding from this typed Accept. -/
theorem typedAccept_retained_leaf (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, ⟨none, none, []⟩))) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.retained = [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after.1.1.2.2[index].original = binding.root.original ∧ after.1.1.2.2[index].word = binding.root.word ∧
      after.1.2.2[index]? = some (some binding.root.key) ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native after.1.2.1.roots (referenceServer binding) = binding.accepted ∧
      ∃ leaf, (.ok (some handle), after.1) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
        setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed (.inl (.inr (.retain binding.accepted)))).run leaf) := by
  obtain ⟨binding, index, bound, retained, handleEq, packetEq, original, recordedWord, ref, value⟩ :=
    typedAccept_memo_root setup ambient selected pairs publicKey challenge candidate exposed checks packet handle before after prior supported
  obtain ⟨actual, appended, _, _, leaf, called⟩ := RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    checks packet handle (before, ⟨none, none, []⟩) after supported
  have same : actual = binding := by
    have eq : [actual] = [binding] := by simpa using appended.symm.trans retained
    simpa using eq
  subst actual
  exact ⟨binding, index, bound, retained, handleEq, packetEq, original, recordedWord, ref,
    referenceServer_native binding after.1.2.1.roots value, leaf, called⟩


/-- Successive actual Accepts retain the exact same-index reference even with an existing valid receipt ledger. -/
theorem typedAccept_general (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace) × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before.1)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) before.2)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after.1.1.2.2[index].original = binding.root.original ∧ after.1.1.2.2[index].word = binding.root.word ∧
      after.1.2.2[index]? = some (some binding.root.key) ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native after.1.2.1.roots (referenceServer binding) = binding.accepted ∧
      ∃ leaf, (.ok (some handle), after.1) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
        setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed (.inl (.inr (.retain binding.accepted)))).run leaf) ∧ leaf.2 = after.1.2 := by
  obtain ⟨binding, appended, handleEq, packetEq, index, bound, original, recordedWord, reply⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.typedAccept_joint setup checks ambient selected pairs publicKey challenge candidate exposed
      (root setup.hmac) packet handle before after supported
  have descriptorAfter := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program
    (fun selectedRoot => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selectedRoot.original)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before descriptors
    (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted checks packet) (.ok (some handle), after) supported
  have admitted := descriptorAfter.2 binding (by rw [appended]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have finalInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program setup ambient selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before (.ok (some handle), after) prior supported
  have ref : after.1.2.2[index]? = some (some binding.root.key) := by
    rw [← finalInv.2.2.1]
    simp only [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some]
    simp [entryReference, reference, original, recordedWord, admitted, RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root.key]
  have values := congrArg (fun entries => entries[index]?) finalInv.2.2.2
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Replies,
    List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some, reply,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs, List.getElem?_map, ref] at values
  have value : after.1.2.1.roots binding.root.key = binding.accepted.root.bytes := by simpa using values.symm
  obtain ⟨actual, actualAppend, _, _, leaf, called⟩ := RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed)
    checks packet handle before after supported
  have same : actual = binding := by
    have eq := List.append_cancel_left (actualAppend.symm.trans appended)
    simpa using eq
  subst actual
  refine ⟨binding, index, bound, appended, handleEq, packetEq, original, recordedWord, ref,
    referenceServer_native binding after.1.2.1.roots value, leaf, called, ?_⟩
  -- The root cache is untouched by the actual native retention callback.
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, _, same⟩ := called
  exact congrArg (fun result => result.2.2) same


/-- The literal Current.retain leaf never changes the private root memo or occurrence trace. -/
theorem retain_cache (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (accepted : agreement.ServerAgreement)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := State × Trace))
    (reply : RustM (Option Nat))
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate (root setup.hmac) exposed
      (.inl (.inr (.retain accepted)))).run before)) : after.2 = before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, _, same⟩ := supported
  have eq := congrArg (fun result => result.2.2) same
  exact eq.symm

#guard_full_output_values typedAccept_general includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.typedAccept_joint, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program, RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf, referenceServer_native]
#guard_full_output_values typedAccept_retained_leaf includes [typedAccept_memo_root, referenceServer_native, RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf]
#guard_full_output_values typedAccept_memo_root includes [typedAccept_same_index, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program]
#guard_full_output_values referenceServer_native includes [referenceServer, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native]
#guard_full_output_values typedAccept_same_index includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.typedAccept_joint, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_descriptors, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.retained_program_pair]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_same_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_same_index

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_memo_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_memo_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_retained_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_retained_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_general

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.retain_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.retain_cache
