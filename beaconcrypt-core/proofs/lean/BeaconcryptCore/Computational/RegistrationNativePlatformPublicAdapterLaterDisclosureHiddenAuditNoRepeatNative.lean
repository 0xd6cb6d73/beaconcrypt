-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatFamily

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true

/-! Native/ledger lifting of the internal source quotas while retaining the actual monitored physical World, including post-send reservation and refusal. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec EnvEffects Role coinLift effectLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {P E ι KemSK Reader Response A B : Type} {base : OracleSpec ι}

/-- The internal joint source/issued-counter invariant. Its entry conditions are derived from actual startup in the complete run theorem. -/
def SourceQuotas (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (before : EA n mlSource KemSK P) (book : AttemptState n) : Prop :=
  ServerCapacity before.entry (book.counts .server) ∧
    BeaconCapacity before.entry.beacons selected (book.counts .beacon) ∧
    BirthAligned pairs before.entry.provider.1.keys before.entry.beacons

private theorem quotas_platform (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (platform : P)
    (prior : SourceQuotas pairs selected before book) :
    SourceQuotas pairs selected {before with entry := {before.entry with platform}} book := prior

private theorem attempt_world_support (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : AttemptState n) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset (attemptWorld setup codec route) work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

private theorem coins_attempt_free (role : Role) (work : ProbComp A) :
    (simulateQ (coinLift (n := n)) work).IsQueryBoundP (fun query => hiddenAttempt query = some role) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false work 0)
  intro query
  simp [PqxdhRecordLiftInterface.coinLift, hiddenAttempt, isQueryBoundP_query_iff]

private theorem lifted_world_quotas (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (work : OracleComp (WorldSpec n) A)
    (free : ∀ role, work.IsQueryBoundP (fun query => hiddenAttempt query = some role) 0)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (prior : SourceQuotas pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((StateT.lift work : StateT (EA n mlSource KemSK P) (OracleComp (WorldSpec n)) A).run before)).run book)) :
    SourceQuotas pairs selected result.1.2 result.2 := by
  simp only [StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have counts : ∀ role, actual.2.counts role = book.counts role := by
    intro role
    exact attempts_count_free setup codec route role work (free role) book actual called
  simpa only [SourceQuotas, counts .server, counts .beacon] using prior

private theorem closed_source_quotas (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (work : StateT (EA n mlSource KemSK P) ProbComp A)
    (before : EA n mlSource KemSK P) (book : AttemptState n)
    (each : ∀ result ∈ support (work.run before), SourceQuotas pairs selected result.2 book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((RegistrationNativePlatformGatedRecordInterface.closed work).run before)).run book)) :
    SourceQuotas pairs selected result.1.2 result.2 := by
  have actual := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate
    (coinLift (n := n)) (work.run before)
    (attempt_world_support setup codec route _ book result reached)
  have counts : ∀ role, result.2.counts role = book.counts role := by
    intro role
    exact attempts_count_free setup codec route role _ (coins_attempt_free role (work.run before)) book result reached
  simpa only [SourceQuotas, counts .server, counts .beacon] using each result.1 actual

private theorem gate_source_quotas (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (size : A → Nat) (output : Option A)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (prior : SourceQuotas pairs selected before book) :
    ∀ result ∈ support ((RegistrationNativePlatformOrdinaryGate.gate
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame) size output).run before),
      SourceQuotas pairs selected result.2 book := by
  intro result reached
  cases output with
  | none =>
    change result ∈ support (pure (none, before) : ProbComp _) at reached
    rw [mem_support_pure_iff] at reached
    subst result
    exact prior
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨reserved, called, later⟩ := reached
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA, StateT.run, support_map] at called
    obtain ⟨platform, _, rfl⟩ := called
    cases reply : platform.1 with
    | Err error =>
      simp only [reply, StateT.run_pure, mem_support_pure_iff] at later
      subst result
      exact quotas_platform pairs selected before book platform.2 prior
    | Ok ok =>
      simp only [reply, StateT.run_pure, mem_support_pure_iff] at later
      subst result
      exact quotas_platform pairs selected before book platform.2 prior

private theorem environment_quotas (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P))
    (each : ∀ query before book, SourceQuotas pairs selected before book → ∀ result ∈ support
      (((attemptSource setup codec route (env.step query)).run before).run book), SourceQuotas pairs selected result.1.2 result.2)
    (query : RegistrationNativeEntropyInterface.EnvSpec.Domain) (before : EA n mlSource KemSK P) (book : AttemptState n)
    (prior : SourceQuotas pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((RegistrationNativeEntropyWorld.environmentStep env query).run before)).run book)) :
    SourceQuotas pairs selected result.1.2 result.2 := by
  apply each query before book prior result
  change result ∈ support ((simulateQ (attemptEnv setup codec route) ((env.step query).run before)).run book)
  rw [attempt_env_world]
  exact reached

private theorem world_query_free (role : Role) (query : (WorldSpec n).Domain)
    (free : hiddenAttempt query ≠ some role) :
    OracleComp.IsQueryBoundP ((WorldSpec n).query query : OracleComp (WorldSpec n) _) (fun query => hiddenAttempt query = some role) 0 := by
  rw [isQueryBoundP_query_iff]
  exact fun hit => False.elim (free hit)

private theorem native_before_gate_quotas (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P))
    (each : ∀ query before book, SourceQuotas pairs selected before book → ∀ result ∈ support
      (((attemptSource setup codec route (env.step query)).run before).run book), SourceQuotas pairs selected result.1.2 result.2)
    (query : RegistrationNativeInterface.Spec.Domain) (before : EA n mlSource KemSK P) (book : AttemptState n)
    (prior : SourceQuotas pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((RegistrationNativeEntropyWorld.native env query).run before)).run book)) :
    SourceQuotas pairs selected result.1.2 result.2 := by
  cases query with
  | inl coin =>
    refine lifted_world_quotas setup codec route pairs selected _ ?_ before book prior result reached
    intro role
    apply world_query_free role _
    intro impossible
    cases impossible
  | inr command =>
    cases command with
    | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw | hash bytes =>
      refine lifted_world_quotas setup codec route pairs selected _ ?_ before book prior result reached
      intro role
      apply world_query_free role _
      intro impossible
      cases impossible
    | create edPin mlPin keyId => exact environment_quotas setup codec route pairs selected env each ⟨.create edPin mlPin keyId, trivial⟩ before book prior result reached
    | bundle index => exact environment_quotas setup codec route pairs selected env each ⟨.bundle index, trivial⟩ before book prior result reached
    | accept raw => exact environment_quotas setup codec route pairs selected env each ⟨.accept raw, trivial⟩ before book prior result reached
    | build handle application => exact environment_quotas setup codec route pairs selected env each ⟨.build handle application, trivial⟩ before book prior result reached
    | finish index raw => exact environment_quotas setup codec route pairs selected env each ⟨.finish index raw, trivial⟩ before book prior result reached
    | hmac key message => exact environment_quotas setup codec route pairs selected env each ⟨.hmac key message, trivial⟩ before book prior result reached

private theorem native_post_quotas (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (prior : SourceQuotas pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.post
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame) query reply).run before)).run book)) :
    SourceQuotas pairs selected result.1.2 result.2 := by
  cases query with
  | inl coin =>
    simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at reached
    subst result
    exact prior
  | inr command =>
    cases command with
    | serverSend keyId plaintext =>
      exact closed_source_quotas setup codec route pairs selected
        (RegistrationNativePlatformOrdinaryGate.gate
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) reply) before book
        (gate_source_quotas pairs selected reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) reply before book prior) result reached
    | beaconSend index plaintext =>
      exact closed_source_quotas setup codec route pairs selected
        (RegistrationNativePlatformOrdinaryGate.gate
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) reply) before book
        (gate_source_quotas pairs selected reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) reply before book prior) result reached
    | create edPin mlPin keyId | bundle index | accept raw | build handle application | finish index raw | hmac key message | hash bytes | serverRaw raw | beaconRaw index raw =>
      simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at reached
      subst result
      exact prior

section Native
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- The actual gated native query preserves the source/issued-counter quotas. Direct World record/hash/coin queries, the original environment, all send-gate refusals and stateful reservations are supplied internally. -/
theorem native_monitored_quotas (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (start : ProbComp (Option (PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize) × EA n mlSource KemSK P)))
    (query : RegistrationNativeInterface.Spec.Domain) (before : EA n mlSource KemSK P) (book : AttemptState n)
    (prior : SourceQuotas prepared.pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.native
        (envA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
          true selectedAccept selected prepared start)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame) query).run before)).run book)) :
    SourceQuotas prepared.pairs selected result.1.2 result.2 := by
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, StateT.run_bind, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at reached
  obtain ⟨middle, first, later⟩ := reached
  apply native_post_quotas setup codec route prepared.pairs selected reserveFrame query middle.1.1 middle.1.2 middle.2 _ result later
  apply native_before_gate_quotas setup codec route prepared.pairs selected _ _ query before book prior middle first
  intro command current currentBook held outcome actual
  exact step_monitored_quotas setup checks representation selected reservePackets credential view failure allocation reserveRegistration reservePeer
    erased helper codec route selectedAccept prepared command current currentBook held.1 held.2.1 held.2.2 outcome actual

/-- The actual complete first-phase ledger wrapper preserves the invariant at its actual final source and monitored World, not merely at an existential intermediate World. The record and ledger codecs remain separate parameters. -/
theorem wrapped_monitored_quotas {LedgerReader LedgerResponse : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (ledgerCodec : PqxdhServerAuthExperiment.Codec LedgerReader LedgerResponse) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (start : ProbComp (Option (PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize) × EA n mlSource KemSK P)))
    (work : OracleComp RegistrationNativeInterface.FullSpec A)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (prior : SourceQuotas prepared.pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      ((simulateQ (RegistrationNativePlatformGatedNativeEntropy.native
        (envA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
          true selectedAccept selected prepared start)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame))
        (RegistrationNativeLedger.wrap setup.source.crypto ledgerCodec serverKeyId bounds work)).run before)).run book)) :
    SourceQuotas prepared.pairs selected result.1.2 result.2 := by
  let env := envA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
    true selectedAccept selected prepared start
  have stepInv : ∀ query current currentBook, SourceQuotas prepared.pairs selected current currentBook → ∀ outcome ∈ support
      ((nativeJoint env (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
        (attemptWorld setup codec route) query).run (current, currentBook)),
        SourceQuotas prepared.pairs selected outcome.2.1 outcome.2.2 := by
    intro query current currentBook held outcome actual
    simp only [nativeJoint, StateT.run_mk, support_map] at actual
    obtain ⟨inner, called, rfl⟩ := actual
    exact native_monitored_quotas setup checks representation reservePackets credential view failure allocation reserveRegistration reservePeer erased
      helper reserveFrame codec route selectedAccept selected prepared start query current currentBook held inner called
  exact wrap_inv env (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
    (attemptWorld setup codec route) setup.source.crypto ledgerCodec serverKeyId bounds work
    (fun _ current currentBook => SourceQuotas prepared.pairs selected current currentBook)
    (fun query _ current currentBook held outcome actual => stepInv query current currentBook held outcome actual)
    (fun query _ current currentBook _ held outcome actual => stepInv query current currentBook held outcome actual)
    (fun _ _ _ _ _ held => held) before book prior result reached

omit primitive in
private theorem post_world_attempt_free (role : Role) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec B) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld (n := n) hmac) work).IsQueryBoundP
      (fun query => hiddenAttempt query = some role) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false work 0)
  intro query
  rcases query with coin | (hmacRequest | hashRequest)
  · exact world_query_free role _ (by intro impossible; cases impossible)
  · trivial
  · exact world_query_free role _ (by intro impossible; cases impossible)

/-- The complete initialized first-plus-adaptive-post program always retains its actual completed source state and both role quotas. Its post coins/hash calls may change physical accounting but issue no hidden installs. -/
theorem gated_program_monitored_quotas {LedgerReader LedgerResponse : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (ledgerCodec : PqxdhServerAuthExperiment.Codec LedgerReader LedgerResponse) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (start : ProbComp (Option (PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize) × EA n mlSource KemSK P)))
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) A)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (continuation : A → EA n mlSource KemSK P → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec B)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (prior : SourceQuotas prepared.pairs selected before book) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
        (envA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
          true selectedAccept selected prepared start)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
        setup.source.crypto ledgerCodec serverKeyId bounds work created before setup.hmac continuation)).run book)) :
    ∃ finished, result.1 = some finished ∧ SourceQuotas prepared.pairs selected finished.2.2 result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at reached
  obtain ⟨first, firstRun, postRun⟩ := reached
  simp only [RegistrationNativePlatformGatedNativeEntropy.program, simulateQ_map, StateT.run_map, support_map] at firstRun
  obtain ⟨wrapped, wrappedRun, rfl⟩ := firstRun
  have held := wrapped_monitored_quotas setup checks representation reservePackets credential view failure allocation reserveRegistration reservePeer
    erased helper reserveFrame codec route ledgerCodec serverKeyId bounds selectedAccept selected prepared start
    (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work) before book prior wrapped wrappedRun
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, simulateQ_map, StateT.run_map, support_map] at postRun
  obtain ⟨posted, postedRun, rfl⟩ := postRun
  have counts : ∀ role, posted.2.counts role = wrapped.2.counts role := by
    intro role
    exact attempts_count_free setup codec route role _
      (post_world_attempt_free role setup.hmac (continuation wrapped.1.1.1 wrapped.1.2)) wrapped.2 posted postedRun
  refine ⟨_, rfl, ?_⟩
  simpa only [SourceQuotas, counts .server, counts .beacon] using held

end Native

/-- Each internally maintained source quota bounds its actual total issued count by one, independently for the two roles. -/
theorem source_quotas_bound (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat)
    (before : EA n mlSource KemSK P) (book : AttemptState n) (prior : SourceQuotas pairs selected before book) :
    ∀ role, book.counts role ≤ 1 := by
  intro role
  cases role with
  | server => exact server_capacity_bound before.entry (book.counts .server) prior.1
  | beacon => exact prior.2.1.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.SourceQuotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.SourceQuotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.SourceQuotas excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_monitored_quotas]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_monitored_quotas, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.wrap_inv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.gated_program_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.gated_program_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.gated_program_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_monitored_quotas, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_quotas_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_quotas_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.source_quotas_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_capacity_bound]

/-! Whole initialized supported-run completion of the native quota argument. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec Role coinLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {P ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private theorem scoped_no_hidden (role : Role) (work : OracleComp (WorldSpec n) A)
    (allowed : work.AllQueriesSatisfy StartupQuery) :
    work.IsQueryBoundP (fun query => hiddenAttempt query = some role) 0 := by
  have scope : work.AllQueriesSatisfy (fun query => hiddenAttempt query ≠ some role) := by
    apply allowed.mono
    intro query safe
    rcases query with created | ((coin | capability) | record)
    · intro impossible; cases impossible
    · intro impossible; cases impossible
    · exact False.elim safe
    · exact False.elim safe
  simpa only [not_not] using (isQueryBoundP_zero_iff _ (fun query => hiddenAttempt query ≠ some role)).2 scope

private theorem run_source_support (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : AttemptState n) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset (attemptWorld setup codec route) work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

private theorem cold_quotas (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (selected : Nat) (book : AttemptState n)
    (zero : ∀ role, book.counts role = 0) (owners : initial.state.beacons = []) :
    SourceQuotas pairs selected (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) book := by
  unfold SourceQuotas
  rw [zero .server, zero .beacon]
  refine ⟨?_, beacon_capacity_zero _ selected, ?_⟩
  · let before := (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry
    have reset : {before with front := {before.front with sessions := []}, provider := (before.provider.1, none)} = before := rfl
    simpa only [reset] using server_capacity_empty before
  · change BirthAligned pairs [] initial.state.beacons
    rw [owners]
    exact birth_aligned_empty pairs

section Clients
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {E R Error Value Out : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original initialized hidden client issues at most one hidden installation request per role on every supported run. Startup generation, startup failure, Prepared sampling and all adaptive first/post work are paid by the actual source invariant, with no caller execution, phase, origin, role-order or capacity premise. -/
theorem work_hidden_attempt_bound (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
        ensureInit identityIndex serverKeyId true target)).run (initialAttempts n))) :
    ∀ role, result.2.counts role ≤ 1 := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith_unfold] at reached
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨started, startedRun, later⟩ := reached
  have startZero : ∀ role, started.2.counts role = 0 := by
    intro role
    have free := scoped_no_hidden (n := n) role _ (startup_queries (n := n) setup source ensureInit identityIndex serverKeyId)
    simpa only [initialAttempts] using attempts_count_free setup codec route role _ free (initialAttempts n) started startedRun
  cases startedReply : started.1 with
  | none =>
    simp only [startedReply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at later
    subst result
    intro role
    rw [startZero role]
    exact Nat.zero_le _
  | some initial =>
    have initialSupport : some initial ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW
        (n := n) setup source ensureInit identityIndex serverKeyId) := by
      simpa only [startedReply] using run_source_support setup codec route _ (initialAttempts n) started startedRun
    have owners := (startW_started setup ensureInit identityIndex serverKeyId initial initialSupport).2
    simp only [startedReply, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at later
    obtain ⟨prepared, preparedRun, execution⟩ := later
    have preparedZero : ∀ role, prepared.2.counts role = 0 := by
      intro role
      have free := scoped_no_hidden (n := n) role _ (startup_coin_queries (n := n)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2))
      exact (attempts_count_free setup codec route role _ free started.2 prepared preparedRun).trans (startZero role)
    have initialQuotas := cold_quotas previous initial prepared.1.pairs target.2.val prepared.2 preparedZero owners
    have finished := gated_program_monitored_quotas setup checks configuration.agreement.representation
      configuration.reservePackets initial.credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
      codec route (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds target.1.val target.2.val prepared.1 (pure none)
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public)) initial.created
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) prepared.2 initialQuotas result execution
    obtain ⟨final, _, held⟩ := finished
    exact source_quotas_bound prepared.1.pairs target.2.val final.2.2 result.2 held

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal issued-request detector never finds a used role slot on a supported actual hidden run. It is stronger than the administrative-gate requirement: every issued hidden request is fresh, including requests later refused by the World. -/
theorem work_hidden_no_repeat (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
        ensureInit identityIndex serverKeyId true target)).run (initialAttempts n))) : result.2.violation = false :=
  attempts_no_violation setup codec route _ result reached
    (work_hidden_attempt_bound configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route target result reached)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Erasing only proof counters/detector retains the exact original reply and entire actual physical World, including all accounting, caches, used markers and startup failures. -/
theorem work_hidden_counter_erasure (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    Prod.map id AttemptState.world <$> (simulateQ (attemptWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
        ensureInit identityIndex serverKeyId true target)).run (initialAttempts n) =
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
          ensureInit identityIndex serverKeyId true target)).run PqxdhRecordLiftWorld.initial :=
  attempts_world_projection setup codec route _ (initialAttempts n)

end Clients
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.gated_program_monitored_quotas, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_queries, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startW_started]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_no_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_no_repeat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_attempt_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_no_violation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_counter_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_counter_erasure

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_counter_erasure includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_world_projection]
