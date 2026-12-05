-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
/-! A completed protected read either reports a stop or returns the exact protected world value. The predicate is stated at completed reads, after the raw cell tracker has advanced, so later client history updates can establish the public-query invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (track)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (emitHandleH)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (ReadReply)
open RawCtxFreshChainCut (concreteChain)

/-- Values protected by the larger schedule, preserving every equal-byte alias. -/
def ProtectedValue (crypto : FixedHkdfSha512NoSaltSource) (world : World)
    (upper : Direction → Nat) (value : RatchetChain) : Prop :=
  ((∃ direction, upper direction ≠ 0) ∧ value = concreteChain world.root) ∨
    ∃ direction depth, depth < upper direction ∧
      value = concreteChain (chainAt crypto (world.start direction) (world.cells direction) depth)

/-- A newly marked read has either stopped or supplied a value that the client must record. -/
def ReadSafe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (blocked : RatchetChain → Prop) (before after : Bool) (reply : ReadReply source KemSK) : Prop :=
  after = true → before = true ∨ reply = .policy ∨ reply = .stopped ∨
    ∃ value, reply = .value (some (.chain value)) ∧ blocked value

/-- The actual emitter records a protected returned root/chain or a stopped read under any lower schedule. -/
theorem emit_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (world : World) (lower upper : Direction → Nat)
    (handle : Handle) (before : Bool) (result : ReadReply source KemSK × Bool)
    (supported : result ∈ support ((simulateQ (track (prot upper) (impl crypto world lower + coins))
      (emitHandleH handle)).run before)) :
    ReadSafe (ProtectedValue crypto world upper) before result.2 result.1 := by
  cases handle with
  | known value =>
    simp [emitHandleH] at supported
    subst result
    exact fun marked => Or.inl marked
  | root =>
    by_cases stopped : ∃ direction, lower direction ≠ 0
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped,
        StateT.run, prot] at supported
      subst result
      simp [ReadSafe]
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped,
        StateT.run, prot] at supported
      subst result
      intro marked
      simp only [Bool.or_eq_true] at marked
      rcases marked with prior | markedQuery
      · exact Or.inl prior
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, Or.inl ⟨of_decide_eq_true markedQuery, rfl⟩⟩))
  | lineage direction depth =>
    by_cases stopped : depth < lower direction
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped,
        StateT.run, prot] at supported
      subst result
      simp [ReadSafe]
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped,
        StateT.run, prot] at supported
      subst result
      intro marked
      simp only [Bool.or_eq_true] at marked
      rcases marked with prior | markedQuery
      · exact Or.inl prior
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl,
          Or.inr ⟨direction, depth, of_decide_eq_true markedQuery, rfl⟩⟩))

/-- With the larger schedule installed, every newly marked emitter has stopped. -/
theorem emit_stopped_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (world : World) (upper : Direction → Nat)
    (handle : Handle) (before : Bool) (result : ReadReply source KemSK × Bool)
    (supported : result ∈ support ((simulateQ (track (prot upper) (impl crypto world upper + coins))
      (emitHandleH handle)).run before)) :
    ReadSafe (fun _ => False) before result.2 result.1 := by
  cases handle with
  | known value =>
    simp [emitHandleH] at supported
    subst result
    exact fun marked => Or.inl marked
  | root =>
    by_cases stopped : ∃ direction, upper direction ≠ 0
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped, StateT.run, prot] at supported
      subst result
      simp [ReadSafe]
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped, StateT.run, prot] at supported
      subst result
      exact fun marked => Or.inl marked
  | lineage direction depth =>
    by_cases stopped : depth < upper direction
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped, StateT.run, prot] at supported
      subst result
      simp [ReadSafe]
    · simp [emitHandleH, simulateQ_bind, track, impl, stopped, StateT.run, prot] at supported
      subst result
      exact fun marked => Or.inl marked

private theorem pure_read_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (I : QueryImpl (Spec + unifSpec) (StateT Bool ProbComp))
    (blocked : RatchetChain → Prop) (before : Bool) (reply : ReadReply source KemSK)
    (result : ReadReply source KemSK × Bool)
    (supported : result ∈ support ((simulateQ I (pure reply)).run before)) :
    ReadSafe blocked before result.2 result.1 := by
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
  subst result
  exact fun marked => Or.inl marked

private theorem read_after_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    {n : Nat} {P : Type} {budget : PqxdhDeploymentInterface.Budget}
    (I : QueryImpl (Spec + unifSpec) (StateT Bool ProbComp)) (blocked : RatchetChain → Prop)
    (emits : ∀ handle before (result : ReadReply source KemSK × Bool),
      result ∈ support ((simulateQ I (emitHandleH handle)).run before) →
      ReadSafe blocked before result.2 result.1)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (native : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P)
    (before : Bool) (result : ReadReply source KemSK × Bool)
    (supported : result ∈ support ((simulateQ I
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH created credential target
        transcript request native)).run before)) :
    ReadSafe blocked before result.2 result.1 := by
  cases request with
  | identity owner =>
    cases owner <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported <;>
      split at supported <;> exact pure_read_safe I blocked before _ result supported
  | mldsa owner =>
    cases owner <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported <;>
      split at supported <;> exact pure_read_safe I blocked before _ result supported
  | beacon index field =>
    cases field <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported <;>
      split at supported <;> exact pure_read_safe I blocked before _ result supported
  | tokenRoot handle =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported
    split at supported
    · exact pure_read_safe I blocked before _ result supported
    · split at supported
      · exact pure_read_safe I blocked before _ result supported
      · exact emits _ before result supported
  | tokenInput handle =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported
    split at supported <;> exact pure_read_safe I blocked before _ result supported
  | sendChain owner =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported
    split at supported
    · exact pure_read_safe I blocked before _ result supported
    · split at supported
      · exact pure_read_safe I blocked before _ result supported
      · exact emits _ before result supported
  | receiveChain owner =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported
    split at supported
    · exact pure_read_safe I blocked before _ result supported
    · split at supported
      · exact pure_read_safe I blocked before _ result supported
      · exact emits _ before result supported
  | skipped owner sequence =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH] at supported
    split at supported <;> exact pure_read_safe I blocked before _ result supported

private theorem read_query_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    {n : Nat} {P : Type} {budget : PqxdhDeploymentInterface.Budget}
    (I : QueryImpl (Spec + unifSpec) (StateT Bool ProbComp)) (blocked : RatchetChain → Prop)
    (emits : ∀ handle before (result : ReadReply source KemSK × Bool),
      result ∈ support ((simulateQ I (emitHandleH handle)).run before) →
      ReadSafe blocked before result.2 result.1)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (state : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (before : Bool)
    (result : (ReadReply source KemSK × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) × Bool)
    (supported : result ∈ support ((simulateQ I
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target
        transcript request).run state)).run before)) :
    ReadSafe blocked before result.2 result.1.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH, StateT.run, simulateQ_bind] at supported
  change result ∈ support (((simulateQ I
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH created credential target transcript
      request (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH state.1.1))).run before) >>= fun reply =>
        pure ((reply.1, ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH state.1.1, state.1.2), state.2)), reply.2)) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨reply, actual, final⟩ := supported
  subst result
  exact read_after_safe I blocked emits created credential target transcript request _ before reply actual

/-- The full actual read lens returns a stopped decision or an exact protected value under the lower stop. -/
theorem read_lower_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    {n : Nat} {P : Type} {budget : PqxdhDeploymentInterface.Budget}
    (crypto : FixedHkdfSha512NoSaltSource) (world : World) (lower upper : Direction → Nat)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (state : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (before : Bool)
    (result : (ReadReply source KemSK × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) × Bool)
    (supported : result ∈ support ((simulateQ (track (prot upper) (impl crypto world lower + coins))
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target
        transcript request).run state)).run before)) :
    ReadSafe (ProtectedValue crypto world upper) before result.2 result.1.1 :=
  read_query_safe _ _ (emit_safe crypto world lower upper) created credential target transcript request state before result supported

/-- The full actual read lens stops every newly marked protected read under the larger stop. -/
theorem read_upper_safe {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    {n : Nat} {P : Type} {budget : PqxdhDeploymentInterface.Budget}
    (crypto : FixedHkdfSha512NoSaltSource) (world : World) (upper : Direction → Nat)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (state : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (before : Bool)
    (result : (ReadReply source KemSK × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) × Bool)
    (supported : result ∈ support ((simulateQ (track (prot upper) (impl crypto world upper + coins))
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target
        transcript request).run state)).run before)) :
    ReadSafe (fun _ => False) before result.2 result.1.1 :=
  read_query_safe _ _ (emit_stopped_safe crypto world upper) created credential target transcript request state before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ProtectedValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ProtectedValue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ReadSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ReadSafe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.emit_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.emit_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.emit_stopped_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.emit_stopped_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.read_lower_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.read_lower_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.read_upper_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.read_upper_safe
