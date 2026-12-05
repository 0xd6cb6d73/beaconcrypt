-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPost
import BeaconcryptCore.Computational.PqxdhExtractRomFamily
import BeaconcryptCore.Computational.PqxdhServerAuthNative
/-! Real post-run public HMAC instrumentation records the actual reply, retained Extract-cache entry and admitted 192-byte zero-key touch. The real service erases to the current pure HMAC for arbitrary incoming caches. Replacing the admitted slice by the existing random oracle is the exact public-HMAC branch of the LQ Extract family; this local interface does not itself assert a complete archival security hop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation
open PqxdhSecretInputKdf (HmacSha512 HmacBlock HmacOracle zeroSalt)
open PqxdhJointDhExtractFamily (State actualExtract)

def Slice (key : HmacBlock) (message : Pqxdh.Bytes) : Prop := key = zeroSalt ∧ message.length = 192
instance (key : HmacBlock) (message : Pqxdh.Bytes) : Decidable (Slice key message) :=
  inferInstanceAs (Decidable (key = zeroSalt ∧ message.length = 192))

noncomputable def service (hmac : HmacSha512)
    (extract : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp))
    (key : HmacBlock) (message : Pqxdh.Bytes) : StateT State ProbComp HmacBlock := fun before =>
  if Slice key message then
    (fun result => (result.1,
      (⟨before.history ++ [.publicHmac key message result.1], result.2⟩ : State))) <$>
        (extract message).run before.cache
  else
    let result := hmac.eval key message
    pure (result, {before with history := before.history ++ [.publicHmac key message result]})

/-- Real instrumentation preserves the actual HMAC reply and records only its exact public request/reply and admitted cache entry. No cache consistency premise is needed. -/
theorem service_real (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes) (before : State) :
    (service hmac (actualExtract hmac) key message).run before =
      pure (hmac.eval key message,
        (⟨before.history ++ [.publicHmac key message (hmac.eval key message)],
          if Slice key message then before.cache.cacheQuery message (hmac.eval key message) else before.cache⟩ : State)) := by
  by_cases inside : Slice key message
  · have sameKey := inside.1
    simp only [service, StateT.run, inside, ite_true, actualExtract, map_pure]
    rw [sameKey]
    rfl
  · simp only [service, StateT.run, inside, ite_false]

/-- The oracle variant uses precisely the existing LQ public-HMAC branch for every seed, scalar, incoming history and cache. -/
theorem service_rom (hmac : HmacSha512) (joint : PqxdhJointIdentity.Primitives)
    (dh : PqxdhJointGapDh.DhInterface joint) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes) (key : HmacBlock) (message : Pqxdh.Bytes) (before : State) :
    (service hmac HmacOracle.randomOracle key message).run before =
      (PqxdhExtractRomFamily.romImpl hmac joint dh seed scalar (.inr (.publicHmac key message))).run before := by
  unfold service PqxdhExtractRomFamily.romImpl
  simp only [StateT.run, Slice, bind_pure_comp]

structure Book where
  family : State
  touches : List PqxdhServerAuthExperiment.Touch

noncomputable def instrument (hmac : HmacSha512)
    (extract : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp))
    (key : HmacBlock) (message : Pqxdh.Bytes) : StateT Book ProbComp HmacBlock := fun before =>
  (fun result => (result.1,
    (⟨result.2, if Slice key message then before.touches ++ [.adversary message] else before.touches⟩ : Book))) <$>
      (service hmac extract key message).run before.family

/-- Forgetting the real family/cache/touch observation retains exactly one original actual HMAC evaluation, for arbitrary earlier observations. -/
theorem instrument_real_reply (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes) (before : Book) :
    Prod.fst <$> (instrument hmac (actualExtract hmac) key message).run before = pure (hmac.eval key message) := by
  have same := congrArg (fun computation => Prod.fst <$> computation) (service_real hmac key message before.family)
  simpa only [instrument, StateT.run, Functor.map_map, map_pure] using same

/-- Only the local public-HMAC component is reused here: family history/cache, reply and admitted touch are identical to the existing LQ native service. No equality of protocol runtimes is assumed. -/
theorem instrument_rom_native {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes) (key : HmacBlock) (message : Pqxdh.Bytes)
    (before : PqxdhServerAuthNative.NativeState KemSK) :
    (fun result => (result.1, (⟨result.2.1, result.2.2.ghost.touches⟩ : Book))) <$>
      (PqxdhServerAuthNative.nativeHmac setup seed scalar key message).run before =
    (instrument setup.hmac HmacOracle.randomOracle key message).run ⟨before.1, before.2.ghost.touches⟩ := by
  change (fun result => (result.1, (⟨result.2.1, result.2.2.ghost.touches⟩ : Book))) <$>
      (PqxdhServerAuthNative.nativeHmac setup seed scalar key message).run before =
    (fun result : HmacBlock × State => (result.1,
      (⟨result.2, if Slice key message then before.2.ghost.touches ++ [.adversary message]
        else before.2.ghost.touches⟩ : Book))) <$>
        (service setup.hmac HmacOracle.randomOracle key message).run before.1
  rw [service_rom setup.hmac setup.joint setup.dh seed scalar key message before.1]
  unfold PqxdhServerAuthNative.nativeHmac
  have forwarded := (PqxdhExtractRomFamily.rom_forward setup.hmac setup.joint setup.dh seed scalar).2.2 key message
  by_cases inside : key = zeroSalt ∧ message.length = 192
  · simp only [Slice, inside, and_self, ite_true]
    rw [StateT.run_bind]
    simp only [PqxdhServerAuthNative.nativeTouch, PqxdhServerAuthNative.localState, StateT.run, pure_bind]
    simp only [PqxdhServerRelatedRootConsumer.familyImpl, StateT.run, forwarded, Functor.map_map]
    rfl
  · simp only [Slice, inside, ite_false, PqxdhServerRelatedRootConsumer.familyImpl,
      StateT.run, forwarded, Functor.map_map]
    rfl

section PostExecution
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (coins : QueryImpl unifSpec (StateT P ProbComp))
local notation "Backend" => RegistrationNativePlatformSdkReification.Backend n KemSK
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalPost.Spec
abbrev Observed := (Backend × P) × Book

noncomputable def interpreter (extract : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp)) :
    QueryImpl Spec (StateT (Observed (n := n) (KemSK := KemSK) (P := P)) ProbComp)
  | .inl coin => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalPost.effects setup checks representation created coins (.inl coin)).run before.1
  | .inr (.hmac key message) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (instrument setup.hmac extract key message).run before.2
  | .inr (.hash bytes) => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalPost.effects setup checks representation created coins (.inr bytes)).run before.1

/-- Real post instrumentation preserves the exact current source service on any terminal backend, platform, cache and private observation history. -/
theorem query_erase (selected : Spec.Domain) (before : Observed (n := n) (KemSK := KemSK) (P := P)) :
    Prod.map id Prod.fst <$> ((interpreter setup checks representation created coins (actualExtract setup.hmac) selected).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created coins selected).run before.1 := by
  cases selected with
  | inl coin =>
    simp only [interpreter, RegistrationNativePlatformPublicAdapterArchivalPost.interpreter,
      StateT.run, Functor.map_map, Prod.map, id_eq]
    exact id_map _
  | inr selected => cases selected with
    | hmac key message =>
      have same := congrArg (fun computation => (fun result => (result, before.1)) <$> computation)
        (instrument_real_reply setup.hmac key message before.2)
      simpa only [interpreter, RegistrationNativePlatformPublicAdapterArchivalPost.interpreter,
        StateT.run, Functor.map_map, Prod.map, id_eq, map_pure] using same
    | hash bytes =>
      simp only [interpreter, RegistrationNativePlatformPublicAdapterArchivalPost.interpreter,
        StateT.run, Functor.map_map, Prod.map, id_eq]
      exact id_map _
/-- An arbitrary adaptive post client retains the exact current source replies, cache/backend and platform after forgetting only the real private HMAC instrumentation. -/
theorem program_erase {Out : Type} (work : OracleComp Spec Out)
    (before : Observed (n := n) (KemSK := KemSK) (P := P)) :
    Prod.map id Prod.fst <$>
      (simulateQ (interpreter setup checks representation created coins (actualExtract setup.hmac)) work).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created coins) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase setup checks representation created coins) work before

end PostExecution

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_real' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_rom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_rom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument_real_reply' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument_real_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument_rom_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.instrument_rom_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.program_erase
