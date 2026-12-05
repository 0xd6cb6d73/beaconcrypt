-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame
/-! Actual shared-only source work cannot change nonce admission, selected seals, raw/private attempts, private replay dictionaries or known component histories. Native writer/allocator probability work is covered by the literal public-only compiler bill. Cache and public-input instrumentation remain free to change. -/
open CoreModels OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {A P E : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

def Keeps (before after : SourceState) : Prop :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase after).selected =
    (RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before).selected ∧
    after.others = before.others

/-- A supported actual public-only request retains every selected operational history and every known-component history in both real and ideal mode. -/
theorem query (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (request : Spec.Domain) (shared : ¬ IsPrivate request) (before : SourceState)
    (result : Spec.Range request × SourceState)
    (supported : result ∈ support ((sourceImpl real decode crypto key request).run before)) :
    Keeps before result.2 := by
  rcases request with ((coin | (hash | input)) | raw) | known
  · cases real <;>
      simp only [sourceImpl, AdaptiveCtxSharedModes.localImpl, Bool.false_eq_true, ite_false, ite_true,
        AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedReplay.localImpl, StateT.run,
        simulateQ_map, simulateQ_spec_query, map_apply, bind_pure_comp, Functor.map_map,
        support_map, Set.mem_image] at supported
    all_goals
      obtain ⟨inner, _called, rfl⟩ := supported
      exact ⟨rfl, rfl⟩
  · cases real <;>
      simp only [sourceImpl, AdaptiveCtxSharedModes.localImpl, Bool.false_eq_true, ite_false, ite_true,
        AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedReplay.localImpl, StateT.run,
        simulateQ_map, simulateQ_spec_query, map_apply, bind_pure_comp, Functor.map_map,
        support_map, Set.mem_image] at supported
    all_goals
      obtain ⟨inner, _called, rfl⟩ := supported
      exact ⟨rfl, rfl⟩
  · exact (shared trivial).elim
  · exact (shared trivial).elim
  · exact (shared trivial).elim

/-- Complete adaptive public-only source programs preserve those histories on every supported outcome, with no successful-callback condition. -/
theorem program (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (bounded : work.IsQueryBoundP IsPrivate 0)
    (before : SourceState) (result : A × SourceState)
    (supported : result ∈ support ((simulateQ (sourceImpl real decode crypto key) work).run before)) :
    Keeps before result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨rfl, rfl⟩
  | query_bind request next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have shared := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, first, later⟩ := supported
    have earlier := query real decode crypto key request shared before middle first
    have retained := ih middle.1 (by simpa only [ite_eq_right shared] using bounded.2 middle.1) middle.2 later
    exact ⟨retained.1.trans earlier.1, retained.2.trans earlier.2⟩

/-- The literal known-native compiler discharges the public-only premise internally, including every original dynamic allocator/writer outcome. -/
theorem native (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (previous : P) (before : SourceState)
    (result : (A × P) × SourceState)
    (supported : result ∈ support ((simulateQ (sourceImpl real decode crypto key)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve) work).run previous)).run before)) :
    Keeps before result.2 :=
  program real decode crypto key _
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_program source reserve work previous) before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.native
