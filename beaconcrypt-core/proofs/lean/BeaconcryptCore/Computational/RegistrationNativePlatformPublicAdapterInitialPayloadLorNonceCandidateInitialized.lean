-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordInitializedAlias
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaque
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicRecordOpaqueInitialized
import BeaconcryptCore.Computational.RegistrationNativeG3NativeRepeatUniformBound
import BeaconcryptCore.Computational.RegistrationNativeG3NativeStartupFields
import BeaconcryptCore.Computational.RegistrationNativeG3NativeUniformAuditBound
/-! The actual startup-inclusive recovery client retains real callback tags and demand sublogs. All initialization and reserved KEM-profile sampling are unchanged, and the client has no mathematical candidate argument. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordServiceCaps (Kind Counted)
open RegistrationNativeSuffixKeyPrf (Secret)
open RegistrationNativePlatformPublicRecordOpaqueInitialized (Context prior)
variable {I KemSK Platform E Value : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) (selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)

abbrev Result (source : RegistrationNativeMldsa.Source) (cap : Nat) (KemSK Value Platform : Type) :=
  Context source cap × Option
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.WordResult source Value Platform ×
      RegistrationNativeSecretWordInterpreter.State cap KemSK)

noncomputable def after (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (context : Context source (budget.cap 4 + budget.cap 5)) :
    OracleComp Combined (Result source (budget.cap 4 + budget.cap 5) KemSK Value Platform) :=
  match context.2.2.2.1 with
  | none => pure (context, none)
  | some started =>
    RegistrationNativeSecretWordAliasPrior.client
      (RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected)
      (fun profile => (fun result => (context, some result)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordRun setup checks wire source
          (RegistrationNativeMldsa.owned source started.credential) selected.val selectedAccept (setup.dh.publicKey context.2.1)
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer route context.1 context.2.1
          serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1, started.credential.publicKey, serverKeyId⟩)
          (RegistrationNativeG3NativeStartupFields.word started.frontend, previous)
          (RegistrationNativeG3NativeUniformAuditBound.ordinary context.2.2.2.2)
          (RegistrationNativeSecretWordKemPool.empty, none) profile.pairs profile.publicKey profile.challenge)

noncomputable def actual (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) :=
  RegistrationNativeSecretWordAliasPrior.client (prior setup source ensureInit identityIndex serverKeyId budget)
    (after setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous)

def erase {cap : Nat} (result : Result source cap KemSK Value Platform) :=
  (result.1, result.2.map (Prod.map (Prod.map id Prod.fst) id))
def eraseAlias {cap : Nat} (result : RegistrationNativePlatformSecretWordInitializedAlias.Result source cap KemSK Value Platform) :=
  (result.1, result.2.map (Prod.map Prod.fst id))

/-- Both metadata and original chronological clients project to the same actual conditional source tree. -/
theorem after_erases (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (context : Context source (budget.cap 4 + budget.cap 5)) :
    erase source <$> after setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous context =
    eraseAlias source <$> RegistrationNativePlatformSecretWordInitializedAlias.after setup checks wire route source serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous context := by
  cases success : context.2.2.2.1 with
  | none => simp only [after, RegistrationNativePlatformSecretWordInitializedAlias.after, success, map_pure, erase, eraseAlias, Option.map_none]
  | some started =>
    simp only [after, RegistrationNativePlatformSecretWordInitializedAlias.after, success,
      RegistrationNativeSecretWordAliasPrior.client, map_bind, Functor.map_map]
    apply bind_congr
    intro profile
    have left := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_erases setup checks wire source
      (RegistrationNativeMldsa.owned source started.credential) selected.val selectedAccept (setup.dh.publicKey context.2.1)
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer route context.1 context.2.1
      serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1, started.credential.publicKey, serverKeyId⟩)
      (RegistrationNativeG3NativeStartupFields.word started.frontend, previous)
      (RegistrationNativeG3NativeUniformAuditBound.ordinary context.2.2.2.2) (RegistrationNativeSecretWordKemPool.empty, none)
      profile.pairs profile.publicKey profile.challenge
    have right := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.alias_erases setup checks wire source
      (RegistrationNativeMldsa.owned source started.credential) selected.val selectedAccept (setup.dh.publicKey context.2.1)
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer route context.1 context.2.1
      serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys context.1, started.credential.publicKey, serverKeyId⟩)
      (RegistrationNativeG3NativeStartupFields.word started.frontend, previous)
      (RegistrationNativeG3NativeUniformAuditBound.ordinary context.2.2.2.2) (RegistrationNativeSecretWordKemPool.empty, none)
      profile.pairs profile.publicKey profile.challenge
    simpa only [erase, eraseAlias, Option.map_some, Functor.map_map, Prod.map_def, id_eq] using
      congrArg (Functor.map (fun result => (context, some result))) (left.trans right.symm)


/-- The same actual startup prefix and adaptive profile sampler preserve literal whole-client AST erasure. -/
theorem actual_erases (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) :
    erase source <$> actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous =
    eraseAlias source <$> RegistrationNativePlatformSecretWordInitializedAlias.actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  unfold actual RegistrationNativePlatformSecretWordInitializedAlias.actual RegistrationNativeSecretWordAliasPrior.client
  simp only [map_bind]
  exact bind_congr (after_erases setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds mode adversary budget selected previous)

/-- Actual startup, profile sampling and all callback metadata retain both original source recovery query caps. -/
theorem actual_bound (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) (kind : Kind) :
    (actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous).IsQueryBoundP (Counted kind) (budget.cap 4 + budget.cap 5) := by
  have same := actual_erases setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds mode adversary budget selected previous
  have transferred := congrArg (fun tree => tree.IsQueryBoundP (Counted kind) (budget.cap 4 + budget.cap 5)) same
  simp only [isQueryBoundP_map_iff] at transferred
  exact transferred.mpr (RegistrationNativePlatformSecretWordInitializedAlias.actual_bound setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget bounded selected previous kind)

omit primitive in
private theorem guesses_map {X Y : Type} (f : X → Y) (tree : OracleComp Combined X) :
    RegistrationNativeSecretWordRecoveryCompiler.guesses (f <$> tree) =
      RegistrationNativeSecretWordRecoveryCompiler.guesses tree := by
  simp only [RegistrationNativeSecretWordRecoveryCompiler.guesses, RegistrationNativeSecretWordRecoveryCompiler.run,
    simulateQ_map, StateT.run_map, Functor.map_map]

/-- The full metadata extension has exactly the existing startup-inclusive recovery adversary, including its original profile-dependent adaptive client. -/
theorem guesses_source (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) :
    RegistrationNativeSecretWordRecoveryCompiler.guesses
      (actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget selected previous) =
    RegistrationNativeSecretWordRecoveryCompiler.guesses
      (RegistrationNativePlatformSecretWordInitializedAlias.actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous) := by
  calc
    _ = RegistrationNativeSecretWordRecoveryCompiler.guesses (erase source <$>
      actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget selected previous) := (guesses_map _ _).symm
    _ = RegistrationNativeSecretWordRecoveryCompiler.guesses (eraseAlias source <$>
      RegistrationNativePlatformSecretWordInitializedAlias.actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous) :=
      congrArg RegistrationNativeSecretWordRecoveryCompiler.guesses
        (actual_erases setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer bounds mode adversary budget selected previous)
    _ = _ := guesses_map _ _

omit primitive in
def Repeated {cap : Nat} (candidate : Secret) (result : Result source cap KemSK Value Platform) : Prop :=
  match result.2 with
  | none => False
  | some observed => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.Repeated
      setup source result.1.1 result.1.2.1 candidate observed.1

/-- Actual initialization supplies cold credit and preparation for the full same-run repeated-demand recovery receipt. -/
theorem logged_hit (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform)
    (candidate : Secret) (result : Result source (budget.cap 4 + budget.cap 5) KemSK Value Platform × RegistrationNativeSecretWordRecoveryCompiler.State)
    (supported : result ∈ support (RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate
      (actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget selected previous)))
    (repeated : Repeated setup source candidate result.1) : candidate ∈ result.2.2 := by
  rw [actual, RegistrationNativeSecretWordAliasPrior.logged_source, mem_support_bind_iff] at supported
  obtain ⟨context, drawn, reached⟩ := supported
  cases success : context.2.2.2.1 with
  | none =>
    simp only [after, success, RegistrationNativeSecretWordRecoveryBound.logged, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at reached
    cases reached
    exact repeated.elim
  | some started =>
    simp only [after, success, RegistrationNativeSecretWordAliasPrior.logged_source, mem_support_bind_iff] at reached
    obtain ⟨profile, _sampled, reached⟩ := reached
    simp only [RegistrationNativeSecretWordRecoveryBound.logged, simulateQ_map, StateT.run_map, support_map] at reached
    obtain ⟨observed, possible, equal⟩ := reached
    cases equal
    obtain ⟨sessions, _owners, parsed, _unused, _seeds⟩ :=
      RegistrationNativePlatformPublicRecordOpaqueInitialized.prior_fields setup source ensureInit identityIndex serverKeyId budget context started drawn success
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.repeat_logged setup checks wire source _ selected.val selectedAccept _
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer route context.1 context.2.1 serverKeyId bounds mode _ _ _ _
      profile.pairs profile.publicKey profile.challenge
      (by simp only [RegistrationNativeG3NativeStartupFields.word, sessions, List.map_nil])
      (by simp only [RegistrationNativeG3NativeStartupFields.word, parsed]) candidate observed possible repeated


/-- The actual initialized repeated-demand byte event pays exactly the existing startup-inclusive material recovery loss. -/
theorem repeat_bound (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let pair ← (RegistrationNativeSecretWordRecoveryBound.bytesView setup.source
      (fun candidate result => (candidate, result.1))
      (actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget selected previous))}[Repeated setup source pair.1 pair.2] ≤
      RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  unfold RegistrationNativePlatformG3UniformOpaque.recoveryLoss
  have compared := RegistrationNativeSecretWordAliasPriorBound.bytes_bound setup.source
    (actual setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous) (budget.cap 4 + budget.cap 5)
    (actual_bound setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget bounded selected previous .suffix)
    (actual_bound setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget bounded selected previous .key)
    (Repeated setup source)
    (logged_hit setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous)
  simpa only [Nat.cast_add, guesses_source] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.Result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.Result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.eraseAlias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.eraseAlias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.after_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.after_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.actual_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.guesses_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.guesses_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.Repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.Repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.logged_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.logged_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.repeat_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.repeat_bound
