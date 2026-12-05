-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative
/-! Both selected ordinary record directions share one private retained lookup, one real source cache and the actual mutable allocator state. The complete current owner prelude publishes whole kernels on optional source results; a selected nonce stop remains separate. This is the operational mixed-owner compiler, not a claimed full high-client secrecy bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open RawCtxSelectedMessageKey (interpret)
open AdaptiveCtxDynamicKnownKeys
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT S m X) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before
variable {P E Metadata : Type}
noncomputable local instance (prop : Prop) : Decidable prop := Classical.propDecidable prop
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
abbrev Base (P : Type) := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.Base P

noncomputable def calls (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    RawCtxChainOwner.Calls Kernel (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp) where
  receive kernel sequence context := simulateQ (receiveServices source CborRawCanonicalBuild.canonicalWriter prior parent key target nonce next)
    (RawCtxSelectedMessageDriver.receive parent target nonce next kernel sequence context)
  send kernel context := simulateQ
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.original source.crypto reserve prior parent key target nonce next)
    (RawCtxSelectedMessageDriver.send parent target nonce next kernel context)

/-- The full current native mixed-owner callback is the opaque-material owner on the same source lookup, P, cache and literal fallible writer; neither direction assumes a callback simulation equation. -/
theorem native_owner (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
        (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
      ((RawCtxMixedOwner.ownerImpl sender read query).run
        (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) before)) =
    Prod.map id (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key)) <$>
      (RawCtxChainOwner.ownerImpl (calls source reserve prior parent key target nonce next) sender read query).run before := by
  apply RawCtxChainOwner.owner_native (RawCtxSelectedMessageReveals.nativeKernel key)
    (calls source reserve prior parent key target nonce next)
  · intro kernel sequence context
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.receive]
    exact RawCtxSelectedMessageDriver.receive_source source CborRawCanonicalBuild.canonicalWriter
      prior parent key target nonce next kernel sequence context
  · intro kernel context
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.send]
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native_source source.crypto reserve
      prior parent key target nonce next kernel context

/-- The executable has no selected key argument. Raw receives preserve P; sends execute their actual probabilistic allocator exactly once when reached. -/
noncomputable def owner (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State Kernel Metadata) :
    Base P (Option (RawCtxMixedOwner.SourceSpec.Range query × RawCtxChainOwner.State Kernel Metadata)) :=
  match query with
  | .inl plaintext => if plaintext.isEmpty then pure (some (none, before)) else
      Option.map (fun result => (result.2, {before with kernel := result.1})) <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send source.crypto reserve prior parent target nonce next
          before.kernel ⟨plaintext, before.expectedSender, sender, before.associatedData⟩
  | .inr raw => StateT.lift (some <$> RawCtxSelectedReceiveCompiler.raw prior parent target nonce next read raw before)


/-- Every raw branch uses the complete original optional opening and publication, with the actual P and cache and no selected nonce stop. -/
theorem raw_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (beforeOwner : RawCtxChainOwner.State Kernel Metadata) (previous : P) (before : SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        ((owner source reserve prior parent target nonce next sender read (.inr raw) beforeOwner).run previous)).run before =
    (fun result => (some result.1, result.2)) <$>
      ((RawCtxChainOwner.ownerImpl (calls source reserve prior parent key target nonce next) sender read (.inr raw)).run beforeOwner).run
        (previous, before.cache) := by
  have existing := RawCtxSelectedReceiveCompiler.raw_source source CborRawCanonicalBuild.canonicalWriter
    prior parent key target nonce next read raw beforeOwner (previous, before)
  have mapped := congrArg (fun work => (fun result => (some result.1, result.2)) <$> work) existing.symm
  simp only [RawCtxSelectedReceiveCompiler.evaluated, RawCtxSelectedReceiveCompiler.project,
    StateT.run, Functor.map_map, Prod.map, id_eq] at mapped
  simp only [owner, StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map,
    RawCtxChainOwner.ownerImpl]
  exact mapped


noncomputable def Stops (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (query : RawCtxMixedOwner.SourceSpec.Domain) (beforeOwner : RawCtxChainOwner.State Kernel Metadata)
    (before : SourceState) : Prop :=
  match query with
  | .inl plaintext => plaintext.isEmpty = false ∧ RawCtxSelectedSendCompiler.Stops prior parent target nonce next
      beforeOwner.kernel ⟨plaintext, beforeOwner.expectedSender, sender, beforeOwner.associatedData⟩ before
  | .inr _ => False

/-- One complete mixed owner preserves its same actual source callback, P/cache and whole labelled kernel. The additional nonce stop is explicit and cannot be confused with source failure or refusal. -/
theorem owner_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (beforeOwner : RawCtxChainOwner.State Kernel Metadata) (previous : P) (before : SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        ((owner source reserve prior parent target nonce next sender read query beforeOwner).run previous)).run before =
    if Stops prior parent target nonce next sender query beforeOwner before then pure (none, previous, before.cache)
    else (fun result => (some result.1, result.2)) <$>
      ((RawCtxChainOwner.ownerImpl (calls source reserve prior parent key target nonce next) sender read query).run beforeOwner).run
        (previous, before.cache) := by
  cases query with
  | inr raw =>
    rw [ite_eq_right (by simp only [Stops, not_false_eq_true])]
    exact raw_source source reserve prior parent key target nonce next sender read raw beforeOwner previous before
  | inl plaintext =>
    by_cases empty : plaintext.isEmpty = true
    · simp only [owner, empty, ite_true, StateT.run_pure, simulateQ_pure, map_pure,
        Stops, Bool.true_eq_false, false_and, ite_false, RawCtxChainOwner.ownerImpl]
      simp only [RawCtxChainOwner.sendOwner, StateT.run, empty, ite_true]
      simp only [pure_apply, map_pure]
    · let context : RawCtxSourceSend.SealContext := ⟨plaintext, beforeOwner.expectedSender, sender, beforeOwner.associatedData⟩
      have compiled := congrArg (fun work => (fun result =>
        (Option.map (fun output => (output.2, {beforeOwner with kernel := output.1})) result.1, result.2)) <$> work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.send_source_cases source.crypto reserve
          prior parent key target nonce next beforeOwner.kernel context (RawCtxUniversalDecoder.decoder read) previous before)
      simp [owner, Stops, empty, RawCtxChainOwner.ownerImpl, RawCtxChainOwner.sendOwner, calls,
        StateT.run, bind_pure_comp, map_apply, simulateQ_map, Functor.map_map, apply_ite] at compiled ⊢
      exact compiled


/-- Interpreting only opaque material slots gives the complete current native mixed-owner source callback under the same private response lookup and actual dynamic writer; the selected nonce stop remains explicit. -/
theorem native_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (beforeOwner : RawCtxChainOwner.State Kernel Metadata) (previous : P) (before : SourceState) :
    (fun result => (result.1.1.map (Prod.map id (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key))),
      result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        ((owner source reserve prior parent target nonce next sender read query beforeOwner).run previous)).run before =
    if Stops prior parent target nonce next sender query beforeOwner before then pure (none, previous, before.cache)
    else (fun result => (some result.1, result.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
        (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
        ((RawCtxMixedOwner.ownerImpl sender read query).run
          (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) beforeOwner))).run (previous, before.cache) := by
  let expose := fun result : Option (RawCtxMixedOwner.SourceSpec.Range query × RawCtxChainOwner.State Kernel Metadata) ×
      (P × CtxRomAuth.CtxRO.QueryCache) =>
    (result.1.map (Prod.map id (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key))), result.2)
  have compiled := congrArg (fun work => expose <$> work)
    (owner_source source reserve prior parent key target nonce next sender read query beforeOwner previous before)
  simp only [Functor.map_map, apply_ite, map_pure, expose, Option.map_none, Option.map_some] at compiled
  have nativeRun := congrArg (fun work => work.run (previous, before.cache))
    (native_owner source reserve prior parent key target nonce next sender read query beforeOwner)
  rw [StateT.run_map] at nativeRun
  have mapped := congrArg (fun work => (fun result => (some result.1, result.2)) <$> work) nativeRun
  simp only [Functor.map_map] at mapped
  rw [← mapped] at compiled
  by_cases stopped : Stops prior parent target nonce next sender query beforeOwner before
  · simpa only [stopped, ite_true] using compiled
  · simpa only [stopped, ite_false] using compiled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.native_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.native_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.raw_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.native_source
