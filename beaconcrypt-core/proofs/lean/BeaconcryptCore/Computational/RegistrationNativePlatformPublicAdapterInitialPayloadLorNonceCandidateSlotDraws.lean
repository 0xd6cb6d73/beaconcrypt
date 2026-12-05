-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
/-! The genuine original slot nonce event is preserved through actual forwarded prefix/table draws and selected-cell uniform material resampling. No output event is narrowed and the complete original source is interpreted. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (knownOf)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable join)
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)




/-- The genuine original per-slot nonce flag under its original independently sampled challenger key. -/
noncomputable def bad : ProbComp Bool := do
  let key ← $ᵗ CtxRomAuth.CtxKey
  (fun result => result.2.2) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore setup checks wire route source ensureInit identityIndex serverKeyId
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
      (initialSource,false)

/-- The same genuine flag at fixed prefix and material table, with the selected key taken from its actual table cell. -/
noncomputable def badMaterial (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter
    setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    placeholder bounds bit adversary previous budget t s p (materials s).1
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => (materials cell).1)) (fun cell => (materials cell).2)

omit primitive in
private theorem state_map_apply {X Y σ : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT σ m X) (state : σ) :
    (f <$> work) state = (fun result => (f result.1, result.2)) <$> work state := by
  change (f <$> work).run state = _
  rw [StateT.run_map]
  rfl

omit primitive in
private theorem state_lift_apply {X σ : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (work : m X) (state : σ) :
    (monadLift work : StateT σ m X) state = (fun value => (value, state)) <$> work := by
  change (work >>= fun value => pure (value, state)) = _
  rw [bind_pure_comp]

omit primitive in
/-- A forwarded coin leaves the complete component state unchanged and returns the uniform draw. -/
private theorem coin_query (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (query : unifSpec.Domain) (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (PqxdhServerAuthCtxAmbient.coin query)).run before =
      (fun value => (value, before)) <$> (unifSpec.query query : ProbComp _) := by
  simp [PqxdhServerAuthCtxAmbient.coin, RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.stamp,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.reused,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
    AdaptiveCtxDynamicKnownKeys.sourceImpl, AdaptiveCtxSharedModes.localImpl, AdaptiveCtxSharedHash.localImpl,
    AdaptiveCtxSharedHash.hashImpl, StateT.run, state_map_apply, state_lift_apply]


omit primitive in
/-- A complete forwarded sampler leaves the component state unchanged and has the law of the sampler. -/
private theorem coins_run {X : Type} (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : ProbComp X) (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (simulateQ PqxdhServerAuthCtxAmbient.coin work)).run before = (fun value => (value, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp
  | query_bind query continuation ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, coin_query, bind_map_left, map_bind, ih]



/-- All original forwarded draws preserve the genuine nonce flag and complete component; their exact sampling order becomes explicit. -/
theorem bad_explicit :
    bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s =
    (do
      let key ← $ᵗ CtxRomAuth.CtxKey
      let p ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t
      let keys ← $ᵗ KeyTable (budget.cap 4 + budget.cap 5)
      let nonces ← $ᵗ NonceTable (budget.cap 4 + budget.cap 5)
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        placeholder bounds bit adversary previous budget t s p key
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf keys) nonces) := by
  simp only [bad,RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter,
    simulateQ_bind,StateT.run_bind,coins_run,bind_map_left,map_bind]


private theorem bad_cell (p : Prefix KemSK) (key replacement : CtxRomAuth.CtxKey)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder bounds bit adversary previous budget t s p key (Function.update knownKeys s.val replacement) nonces =
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder bounds bit adversary previous budget t s p key knownKeys nonces := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.afterDraws,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack,
    RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.selected_cell_erased]

omit primitive in
/-- The known-key table of an updated key table is the updated known-key table. -/
private theorem knownOf_update {n : Nat} (keys : KeyTable n) (s : PqxdhRecordLiftInterface.Slot n) (key : CtxRomAuth.CtxKey) :
    knownOf (Function.update keys s key) = Function.update (knownOf keys) s.val key := by
  funext i
  by_cases same : i = s.val
  · subst same
    simp only [knownOf, s.isLt, _root_.dite_true, Function.update_self]
  · rw [Function.update_of_ne same]
    by_cases bounded : i < n
    · have other : (⟨i, bounded⟩ : PqxdhRecordLiftInterface.Slot n) ≠ s := fun h => same (congrArg Fin.val h)
      simp only [knownOf, bounded, _root_.dite_true, Function.update_of_ne other]
    · simp only [knownOf, bounded, _root_.dite_false]



private theorem material_glue (p : Prefix KemSK) (key : CtxRomAuth.CtxKey)
    (keys : KeyTable (budget.cap 4 + budget.cap 5)) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder bounds bit adversary previous budget t s p key (knownOf keys) nonces =
    badMaterial setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p (join (Function.update keys s key) nonces) := by
  simp only [badMaterial,join,Function.update_self,knownOf_update,bad_cell]


/-- The original genuine flag has the same law with the independent challenger key moved after the prefix and installed into the actual selected table cell. -/
theorem bad_source :
    bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s =ᵈ
    (do
      let p ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t
      let key ← $ᵗ CtxRomAuth.CtxKey
      let keys ← $ᵗ KeyTable (budget.cap 4 + budget.cap 5)
      let nonces ← $ᵗ NonceTable (budget.cap 4 + budget.cap 5)
      badMaterial setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t s p (join (Function.update keys s key) nonces)) := by
  simpa only [bad_explicit,material_glue] using
    OracleComp.EvalDistEq.bind_bind_swap ($ᵗ CtxRomAuth.CtxKey)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t)
      (fun key p => do
        let keys ← $ᵗ KeyTable (budget.cap 4 + budget.cap 5)
        let nonces ← $ᵗ NonceTable (budget.cap 4 + budget.cap 5)
        badMaterial setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer placeholder bounds bit adversary previous budget t s p (join (Function.update keys s key) nonces))


/-- The complete original genuine nonce event is preserved under one exact uniform material table, for every selected slot. -/
theorem bad_uniform :
    bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s =ᵈ
    (do
      let p ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      badMaterial setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t s p materials) := by
  refine (bad_source setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer placeholder bounds bit adversary previous budget t s).trans (_root_.EvalDistEq.bind_right _ fun p => ?_)
  have law := RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.selected_key s
    (fun materials => badMaterial setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p materials) Bool pure
  simpa only [bind_pure] using (_root_.EvalDistEq.of_evalDist_eq law).symm


/-- The genuine original per-slot nonce event is bounded by the actual public-startup native Server-repeat game under its original prefix and one uniform material table. -/
theorem bad_le_public (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    Pr{let flag ← (bad setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s)}[flag = true] ≤
    Pr{let flag ← (do
      let p ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.publicAfter
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds bit adversary previous budget t p materials)}[flag = true] := by
  rw [(bad_uniform setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer placeholder bounds bit adversary previous budget t s).prEvent_eq (fun flag => flag = true)]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun p =>
    prEvent_bind_mono_of_forall_le _ _ _ _ _ fun materials =>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_public
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t s converted length p materials

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.badMaterial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.badMaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_explicit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_le_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_le_public
