-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions
/-! Actual stateful KDF accounting and arbitrary opening or sealing replies preserve consumed receive positions. The current SDK backend discharges the primitive fixed-response law internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open BeaconcryptCore.Refinement RawCtxMaterialPositions RawCtxReceiveConsumption
variable {S Context Output : Type}
theorem dynamic_send_spent (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (impl : QueryImpl (RawCtxSourceSend.SendSpec Context Output) (StateT S ProbComp))
    (kdf : ∀ request before reply after,
      (reply, after) ∈ support ((impl (.inl request)).run before) →
      reply = RawCtxSourceHkdf.response source.crypto request)
    (sendOrigin receiveOrigin : RatchetChain) (spent : List Nat) (entry : ConcreteRatchetKernel) (context : Context)
    (invariant : ConsumedRefines source.crypto sendOrigin receiveOrigin entry spent) (before : S)
    (result : (ConcreteRatchetKernel × Option Output) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxSourceSend.send entry context)).run before)) :
    ConsumedRefines source.crypto sendOrigin receiveOrigin result.1.1 spent := by
  obtain ⟨sent, received, refines, aligned, consumed, unique⟩ := invariant
  by_cases exhausted : entry.refined.control.send_sequence = core.num.U64.MAX
  · rw [RawCtxSourceSend.send_exhausted entry context exhausted] at supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact ⟨sent, received, refines, aligned, consumed, unique⟩
  obtain ⟨pending, started, phase⟩ := begin_send_refines (crypto source.crypto)
    receiveOrigin sent received entry context refines exhausted
  have began : RawCtxSourceSend.beginSend entry context = .SendKdfRequested pending :=
    RustM.ok.inj ((RawCtxSourceSend.beginSend_exact entry context).symm.trans started)
  rw [RawCtxSourceSend.send, began] at supported
  obtain ⟨response, afterKdf, reply, afterSeal, actual, _sealed, rfl⟩ :=
    RawCtxSourceSend.requested_support impl pending before result supported
  rw [kdf pending.request before response afterKdf actual]
  have response := interpreter_request_refines (crypto source.crypto) (RawCtxSourceHkdf.response source.crypto)
    sent.ck pending.request phase.requestInput phase.requestInfo
  obtain ⟨ready, resumed, refined⟩ := SendKdf.resume_refines (crypto source.crypto)
    receiveOrigin sent received entry context pending phase (RawCtxSourceHkdf.response source.crypto pending.request) response
  have normalized : RawCtxSourceSend.resumeSend pending (RawCtxSourceHkdf.response source.crypto pending.request) = ready :=
    RustM.ok.inj ((RawCtxSourceSend.resumeSend_exact pending _).symm.trans resumed)
  rw [normalized]
  refine ⟨_, received, refined.advanced, ?_, consumed, unique⟩
  change (crypto source.crypto).kdfChain sent.ck =
    Ratchet.chainAt (crypto source.crypto) sendOrigin (sent.n + 1)
  rw [aligned]
  simp only [Ratchet.chainAt, Function.iterate_succ_apply']

private theorem support_project {Q D T X : Type} {spec : OracleSpec Q} {target : OracleSpec D}
    (actual : QueryImpl spec (StateT T ProbComp))
    (model : QueryImpl spec (StateT Unit (OracleComp target)))
    (queries : ∀ query before result, result ∈ support ((actual query).run before) →
      (result.1, ()) ∈ support ((model query).run ()))
    (work : OracleComp spec X) (before : T) (result : X × T)
    (supported : result ∈ support ((simulateQ actual work).run before)) :
    (result.1, ()) ∈ support ((simulateQ model work).run ()) := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported ⊢
    rw [supported]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported ⊢
    obtain ⟨reply, called, continued⟩ := supported
    exact ⟨(reply.1, ()), queries query before reply called, ih reply.1 reply.2 result continued⟩

/-- Arbitrary stateful accounting on KDF steps and arbitrary actual opening outcomes preserve the complete receive/cache position relation. -/
theorem dynamic_receive_spent {Plaintext : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (kdf : ∀ request before reply after,
      (reply, after) ∈ support ((impl (.inl request)).run before) →
      reply = RawCtxSourceHkdf.response source.crypto request)
    (sendOrigin receiveOrigin : RatchetChain) (spent : List Nat) (entry : ConcreteRatchetKernel) (target : U64) (context : Context)
    (invariant : ConsumedRefines source.crypto sendOrigin receiveOrigin entry spent) (before : S)
    (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.receive entry target context)).run before)) :
    ConsumedRefines source.crypto sendOrigin receiveOrigin result.1.1 (recordSpent target result.1.2 spent) := by
  let openSpec := (ReceiveOpen Context) →ₒ core.option.Option Plaintext
  let opening : ReceiveOpen Context → StateT Unit (OracleComp openSpec) (core.option.Option Plaintext) :=
    fun pending => StateT.lift (openSpec.query pending)
  let model := bareReceiveImpl (RawCtxSourceHkdf.response source.crypto) opening
  have queries : ∀ query current outcome, outcome ∈ support ((impl query).run current) →
      (outcome.1, ()) ∈ support ((model query).run ()) := by
    intro query current outcome called
    cases query with
    | inl request =>
      have response := kdf request current outcome.1 outcome.2 called
      simp only [model, bareReceiveImpl, StateT.run_pure, mem_support_pure_iff]
      exact congrArg (fun value => (value, ())) response
    | inr pending =>
      change (outcome.1, ()) ∈ support ((StateT.lift (openSpec.query pending) : StateT Unit (OracleComp openSpec) _).run ())
      simp only [StateT.run_lift, bind_pure_comp, support_map]
      exact ⟨outcome.1, mem_support_query (spec := openSpec) pending outcome.1, rfl⟩
  have bare := support_project impl model queries (RawCtxOwnerOracle.receive entry target context) before result supported
  have erased := receive_complete_erase (RawCtxSourceHkdf.response source.crypto) opening
    (RawCtxOwnerOracle.receive entry target context) ((), [])
  rw [← erased, support_map] at bare
  obtain ⟨reached, called, same⟩ := bare
  obtain ⟨sent, received, refines, aligned, consumed, unique⟩ := invariant
  obtain ⟨nextReceive, retained, step⟩ := receive_transition (crypto source.crypto)
    (RawCtxSourceHkdf.response source.crypto) receiveOrigin sent received entry context target
    refines opening ((), []) reached called
  have kernel : reached.1.1 = result.1.1 := congrArg (fun output => output.1.1) same
  rw [kernel] at retained
  have reply : reached.1.2 = result.1.2 := congrArg (fun output => output.1.2) same
  rw [reply] at step
  exact ⟨sent, nextReceive, retained, aligned,
    step.preserves_spent refines.receiveControl.keys_lt consumed, step.spent_nodup consumed unique⟩

variable {I KemSK Reader Response P E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The exact KDF equation required by the generic positional proof is discharged on the current source's dynamic backend and physical external state. -/
private theorem current_kdf (request : SymmetricRatchetKdfRequest)
    (before after : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (reply : RatchetKdfResponse)
    (supported : (reply, after) ∈ support
      ((((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT)
        (.inl request)).run before)) :
    reply = RawCtxSourceHkdf.response setup.source.crypto request := by
  change (reply, after) ∈ support ((fun result => (result.1.1, result.1.2, result.2)) <$>
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve)
      (.inl request)).run before.1).run before.2) at supported
  rw [support_map] at supported
  obtain ⟨⟨⟨actual, stored⟩, external⟩, called, same⟩ := supported
  have returned : actual = reply := congrArg Prod.fst same
  rw [← returned]
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.kdf_reply
    setup codec reserve request before.1 stored before.2 external actual
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative,
    QueryImpl.apply_compose, RawCtxSourceSend.adapter, RawCtxMixedOwner.sendAdapter,
    RawCtxSourceSeal.nativeAdapter, RawCtxMixedOwner.sendLift, simulateQ_spec_query] using called

/-- Actual current stateful writer execution preserves both original directional material streams, including failed sends, without a caller-supplied KDF or whole-run law. -/
theorem current_send_spent (sendOrigin receiveOrigin : RatchetChain) (spent : List Nat) (entry : ConcreteRatchetKernel)
    (context : RawCtxSourceSend.SealContext)
    (invariant : ConsumedRefines setup.source.crypto sendOrigin receiveOrigin entry spent)
    (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (result : (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted) ×
      (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative
        setup codec reserve).flattenStateT (RawCtxSourceSend.send entry context)).run before)) :
    ConsumedRefines setup.source.crypto sendOrigin receiveOrigin result.1.1 spent :=
  dynamic_send_spent setup.source (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sendNative setup codec reserve).flattenStateT
    (fun request before reply after => current_kdf setup codec reserve request before after reply) sendOrigin receiveOrigin spent entry context invariant before result supported

/-- The actual current receive service preserves source positions and exact skipped-key material on every rollback, cached opening and future publication branch. -/
theorem current_receive_spent (sendOrigin receiveOrigin : RatchetChain) (spent : List Nat) (entry : ConcreteRatchetKernel)
    (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (invariant : ConsumedRefines setup.source.crypto sendOrigin receiveOrigin entry spent)
    (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (result : (ConcreteRatchetKernel × core.option.Option RawCtxWholeOwner.Decrypted) ×
      (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative
        setup codec reserve).flattenStateT (RawCtxOwnerOracle.receive entry target context)).run before)) :
    ConsumedRefines setup.source.crypto sendOrigin receiveOrigin result.1.1 (recordSpent target result.1.2 spent) := by
  apply dynamic_receive_spent setup.source
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
    _ sendOrigin receiveOrigin spent entry target context invariant before result supported
  intro request current reply after called
  exact current_kdf setup codec reserve request current after reply called


#guard_full_output_values current_receive_spent includes [dynamic_receive_spent, RawCtxReceiveConsumption.receive_transition]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.dynamic_send_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.dynamic_send_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.dynamic_receive_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.dynamic_receive_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_send_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_send_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_receive_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.current_receive_spent
