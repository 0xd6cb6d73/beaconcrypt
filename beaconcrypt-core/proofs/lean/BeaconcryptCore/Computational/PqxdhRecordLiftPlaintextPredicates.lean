-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates
import BeaconcryptCore.Computational.PqxdhRecordLiftProtocol
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxLink
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets
import BeaconcryptCore.Computational.PqxdhRecordLiftLaterCtx
import BeaconcryptCore.Computational.CborRecordWorldClient
/-! Literal source message lengths persist through opaque sends and the selected record service. These are resource facts about the existing compiler. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates
open RegistrationNativePlaintextPredicates
open PqxdhRecordLiftInterface PqxdhRecordLiftProtocol
variable {n : Nat}

/-- Sealing requests retain only the literal source plaintext-length obligation. -/
def ServiceBound (maximum : Nat) : Service n → Prop
  | .sealing pending => pending.context.plaintext.length ≤ maximum
  | _ => True

/-- The opaque local service has the same sealing operand as its global counterpart. -/
def LocalBound (maximum : Nat) : (LocalSpec n).Domain → Prop
  | .inr (.inr pending) => pending.context.plaintext.length ≤ maximum
  | _ => True

/-- The original source normalizer carries its input context through every successful admission branch. -/
theorem normalBegin_context {Send Receive Material Context : Type}
    (kernel : RefinedRatchet Send Receive Material) (context : Context) :
    (match RawCtxChainSend.normalBegin kernel context with
      | .exhausted _ after => after
      | .requested pending => pending.context) = context := by
  have executed := RawCtxChainSend.normalBegin_exact kernel context
  obtain ⟨advanced, advancing⟩ := control.advance_send_total kernel.control
  cases sequence : advanced.sequence <;>
    simp only [RawCtxChainSend.beginSend, advancing, sequence, bind_tc_ok] at executed
  · rw [← RustM.ok.inj executed]
  · cases key : advanced.key.available <;>
      simp only [control.SendKey.impl.sequence, key, Bool.false_eq_true, ite_false, ite_true,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
        control.RatchetState.impl.send_sequence, bind_tc_ok] at executed
    all_goals repeat' first | rw [← RustM.ok.inj executed] | split at executed

/-- An opaque source send keeps the same context on its single sealing request. -/
theorem sendProgram_localBound (maximum : Nat)
    (start : PqxdhRecordLiftChainCompiler.Start (Slot n) RawCtxSourceSend.SealContext)
    (bounded : match start with
      | .exhausted _ _ => True
      | .requested pending => pending.context.plaintext.length ≤ maximum) :
    (PqxdhRecordLiftOpaqueDrivers.sendProgram (OpenContext := RawCtxWholeOwner.OpenContext)
      (Plaintext := RawCtxWholeOwner.Decrypted) (Output := RawCtxSourceSend.Encrypted) start).AllQueriesSatisfy
      (LocalBound maximum) := by
  cases start with
  | exhausted => trivial
  | requested pending =>
      simp only [PqxdhRecordLiftOpaqueDrivers.sendProgram, allQueriesSatisfy_query_bind_iff]
      exact ⟨trivial, fun _ => ⟨bounded, fun _ => trivial⟩⟩

/-- Actual opaque send admission preserves the original message-length cap. -/
theorem admittedSend_localBound (maximum : Nat)
    (kernel : PqxdhRecordLiftMaterialTable.LabeledKernel (Slot n)) (context : RawCtxSourceSend.SealContext)
    (bounded : context.plaintext.length ≤ maximum) :
    (PqxdhRecordLiftOpaqueDrivers.admittedSend (OpenContext := RawCtxWholeOwner.OpenContext)
      (Plaintext := RawCtxWholeOwner.Decrypted) (Output := RawCtxSourceSend.Encrypted) kernel context).AllQueriesSatisfy
      (LocalBound maximum) := by
  apply sendProgram_localBound
  have same := normalBegin_context kernel context
  cases choice : RawCtxChainSend.normalBegin kernel context with
  | exhausted => trivial
  | requested pending =>
      rw [choice] at same
      change pending.context = context at same
      change pending.context.plaintext.length ≤ maximum
      rw [same]
      exact bounded

/-- Every branch of the complete recursive opaque receive emits no sealing plaintext. -/
theorem receiveProgram_localBound (maximum : Nat)
    (effect : PqxdhRecordLiftChainCompiler.Effect (Slot n) RawCtxWholeOwner.OpenContext) :
    (PqxdhRecordLiftOpaqueDrivers.receiveProgram (Plaintext := RawCtxWholeOwner.Decrypted)
      (SealContext := RawCtxSourceSend.SealContext) (Output := RawCtxSourceSend.Encrypted) effect).AllQueriesSatisfy
      (LocalBound maximum) := by
  generalize depthEq : RawCtxChainReceive.effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect with
  | h depth ih =>
    cases effect with
    | rejected => simp only [PqxdhRecordLiftOpaqueDrivers.receiveProgram, allQueriesSatisfy_pure]
    | openRequested pending =>
        simp only [PqxdhRecordLiftOpaqueDrivers.receiveProgram, allQueriesSatisfy_query_bind_iff]
        exact ⟨trivial, fun _ => trivial⟩
    | kdfRequested pending =>
        simp only [PqxdhRecordLiftOpaqueDrivers.receiveProgram, allQueriesSatisfy_query_bind_iff]
        exact ⟨trivial, fun _ => ih _ (depthEq ▸ RawCtxChainReceive.normalResume_rank pending
          (PqxdhRecordLiftChainState.advance pending.request 1, pending.request)) _ rfl⟩

/-- Local opaque requests enter the global compiler without changing a sealing context. -/
theorem localLift_serviceBound (maximum : Nat) (query : (LocalSpec n).Domain)
    (bounded : LocalBound maximum query) : (localLift query).AllQueriesSatisfy (ServiceBound maximum) := by
  rcases query with coordinate | (pending | pending) <;>
    simp only [localLift, AllQueriesSatisfy, isQueryBound_query_iff, ServiceBound]
  exact bounded

/-- Hidden sends preserve the literal source context through normalization and the private compiler interface. -/
theorem kernelSend_serviceBound (maximum : Nat) (stored : PqxdhRecordLiftWorldCompiler.StoredKernel n)
    (context : RawCtxSourceSend.SealContext) (bounded : context.plaintext.length ≤ maximum) :
    (kernelSend stored context).AllQueriesSatisfy (ServiceBound maximum) := by
  cases stored with
  | known => simp only [kernelSend, allQueriesSatisfy_query_bind_iff]; exact ⟨trivial, fun _ => trivial⟩
  | hidden slot kernel =>
      apply allQueriesSatisfy_bind
      · exact simulate_queries localLift (LocalBound maximum) (ServiceBound maximum) _
          (admittedSend_localBound maximum kernel context bounded) (localLift_serviceBound maximum)
      · exact fun _ => allQueriesSatisfy_pure _ _

/-- A receive cannot create a target sealing request on any recursive source branch. -/
theorem kernelReceive_serviceBound (maximum : Nat) (stored : PqxdhRecordLiftWorldCompiler.StoredKernel n)
    (target : U64) (context : RawCtxWholeOwner.OpenContext) :
    (kernelReceive stored target context).AllQueriesSatisfy (ServiceBound maximum) := by
  cases stored with
  | known => simp only [kernelReceive, allQueriesSatisfy_query_bind_iff]; exact ⟨trivial, fun _ => trivial⟩
  | hidden slot kernel =>
      apply allQueriesSatisfy_bind
      · exact simulate_queries localLift (LocalBound maximum) (ServiceBound maximum) _
          (receiveProgram_localBound maximum _) (localLift_serviceBound maximum)
      · exact fun _ => allQueriesSatisfy_pure _ _

/-- Original source empty-message rejection and send advancement preserve message sizes. -/
theorem ownerSend_serviceBound (maximum : Nat) (sender : U64) (plaintext : Pqxdh.Bytes)
    (owner : PqxdhRecordLiftWorldCompiler.Owner n) (bounded : plaintext.length ≤ maximum) :
    (ownerSend sender plaintext owner).AllQueriesSatisfy (ServiceBound maximum) := by
  unfold ownerSend
  split
  · trivial
  · exact allQueriesSatisfy_bind (kernelSend_serviceBound maximum owner.kernel _ bounded)
      (fun _ => allQueriesSatisfy_pure _ _)

/-- Parsing, commitment rejection and every owner receive branch introduce no sealing plaintext. -/
theorem ownerReceive_serviceBound (maximum : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : PqxdhRecordLiftWorldCompiler.Owner n) :
    (ownerReceive decode raw owner).AllQueriesSatisfy (ServiceBound maximum) := by
  unfold ownerReceive
  split
  · trivial
  · split
    · trivial
    · split
      · exact allQueriesSatisfy_bind (kernelReceive_serviceBound maximum owner.kernel _ _)
          (fun _ => allQueriesSatisfy_pure _ _)
      · trivial

/-- A mixed source request's plaintext size is its original send operand. -/
def OwnerBound (maximum : Nat) : RawCtxMixedOwner.SourceSpec.Domain → Prop
  | .inl plaintext => plaintext.length ≤ maximum
  | .inr _ => True

/-- Both mixed source directions preserve their actual sealing-byte obligations. -/
theorem ownerStep_serviceBound (maximum : Nat) (sender : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : PqxdhRecordLiftWorldCompiler.Owner n)
    (bounded : OwnerBound maximum query) :
    (ownerStep sender decode query owner).AllQueriesSatisfy (ServiceBound maximum) := by
  cases query with
  | inl plaintext => exact ownerSend_serviceBound maximum sender plaintext owner bounded
  | inr raw => exact ownerReceive_serviceBound maximum decode raw owner

/-- Attempted-frame publication retains original optional source replies and emits no sealing plaintext. -/
theorem ownerRun_serviceBound (maximum : Nat) (tag : PqxdhDeploymentInterface.FrameTag)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (owner : PqxdhRecordLiftWorldCompiler.Owner n) (bounded : OwnerBound maximum query) :
    (ownerRun tag sender decode query owner).AllQueriesSatisfy (ServiceBound maximum) := by
  exact allQueriesSatisfy_bind (ownerStep_serviceBound maximum sender decode query owner bounded)
    (fun _ => ⟨trivial, fun _ => trivial⟩)

/-- Resolving a public hidden handle allocates state without submitting message plaintext. -/
theorem resolve_serviceBound (maximum : Nat) (role : Role) (ref : KernelRef n) :
    (resolve role ref).AllQueriesSatisfy (ServiceBound maximum) := by
  cases ref with
  | known => trivial
  | hidden => exact ⟨trivial, fun _ => trivial⟩

/-- Every restricted capability callback preserves sealing-byte bounds, even through allocation and all rejection branches. -/
theorem capability_serviceBound (maximum : Nat) (query : (CapabilitySpec n).Domain) (control : Control n) :
    ((capability query).run control).AllQueriesSatisfy (ServiceBound maximum) := by
  cases query with
  | peerPresent => trivial
  | ownerPresent => trivial
  | appendOwner => trivial
  | advanceOwner owner phase =>
      simp only [capability, StateT.run]
      split
      · split_ifs <;> trivial
      · trivial
  | installServer keyId identity ref =>
      simp only [capability, installServer, StateT.run]
      split
      · trivial
      · split_ifs
        · exact allQueriesSatisfy_bind (resolve_serviceBound maximum .server ref) (fun _ => allQueriesSatisfy_pure _ _)
        · trivial
  | installBeacon owner shell ref =>
      simp only [capability, installBeacon, StateT.run]
      split_ifs
      · exact allQueriesSatisfy_bind (resolve_serviceBound maximum .beacon ref) (fun _ => allQueriesSatisfy_pure _ _)
      · trivial
  | hash => simp only [capability, StateT.run_lift, allQueriesSatisfy_query_bind_iff]; exact ⟨trivial, fun _ => trivial⟩

/-- Environment effects contain no record-send operand. -/
theorem effects_serviceBound (maximum : Nat) (query : (EnvEffects n).Domain) (control : Control n) :
    ((effects query).run control).AllQueriesSatisfy (ServiceBound maximum) := by
  rcases query with coin | request
  · simp only [effects, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  · simp only [effects, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
      allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, fun _ => capability_serviceBound maximum request control⟩

/-- A server source request has its literal plaintext operand in the send branch. -/
def ServerBound (maximum : Nat) : RawCtxServerMixed.SourceSpec.Domain → Prop
  | .inl (plaintext, _) => plaintext.length ≤ maximum
  | .inr _ => True

/-- Every server dispatch branch preserves the literal message cap with the complete dynamic peer state. -/
theorem serverStep_serviceBound (maximum : Nat) (decode : RawCtxReceive.FrameDecoder)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (control : Control n) (bounded : ServerBound maximum query) :
    ((serverStep decode route query).run control).AllQueriesSatisfy (ServiceBound maximum) := by
  change (serverStep decode route query control).AllQueriesSatisfy _
  unfold serverStep
  cases existing : control.server with
  | none => cases query <;> trivial
  | some server =>
      dsimp only
      rcases query with ⟨plaintext, keyId⟩ | raw
      · dsimp only
        cases present : server.peers keyId with
        | none => trivial
        | some peer =>
            exact allQueriesSatisfy_bind (ownerRun_serviceBound maximum _ _ _ (.inl plaintext) _ bounded)
              (fun _ => allQueriesSatisfy_pure _ _)
      · dsimp only
        cases routed : route raw with
        | none => trivial
        | some keyId =>
            dsimp only
            cases present : server.peers keyId with
            | none => trivial
            | some peer =>
                exact allQueriesSatisfy_bind (ownerRun_serviceBound maximum _ _ _ (.inr raw) _ trivial)
                  (fun _ => allQueriesSatisfy_pure _ _)

/-- Every beacon dispatch branch preserves the same cap, including inactive and absent-owner failures. -/
theorem beaconStep_serviceBound (maximum : Nat) (decode : RawCtxReceive.FrameDecoder) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (control : Control n) (bounded : OwnerBound maximum query) :
    ((beaconStep decode owner query).run control).AllQueriesSatisfy (ServiceBound maximum) := by
  change (beaconStep decode owner query control).AllQueriesSatisfy _
  unfold beaconStep
  cases selected : control.owners[owner]? with
  | none => trivial
  | some phase =>
      cases phase with
      | inactive phase => cases query <;> trivial
      | established shell kernel =>
          exact allQueriesSatisfy_bind (ownerRun_serviceBound maximum _ _ _ query _ bounded)
            (fun _ => allQueriesSatisfy_pure _ _)

/-- The actual dynamic World compiler preserves message sizes for every control state and every adaptive reply. -/
theorem handler_serviceBound (maximum : Nat) (decode : RawCtxReceive.FrameDecoder)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain) (control : Control n)
    (bounded : WorldBound maximum query) :
    ((handler decode route query).run control).AllQueriesSatisfy (ServiceBound maximum) := by
  rcases query with created | effects | ((send | raw) | ⟨owner, plaintext | raw⟩)
  · simp only [handler, initializeServer, StateT.run]
    split <;> trivial
  · exact effects_serviceBound maximum effects control
  · exact serverStep_serviceBound maximum decode route (.inl send) control bounded
  · exact serverStep_serviceBound maximum decode route (.inr raw) control trivial
  · exact beaconStep_serviceBound maximum decode owner (.inl plaintext) control bounded
  · exact beaconStep_serviceBound maximum decode owner (.inr raw) control trivial

/-- Compiling the entire adaptive World client preserves literal source byte caps. -/
theorem schedule_serviceBound {Value : Type} (maximum : Nat) (decode : RawCtxReceive.FrameDecoder)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) Value)
    (control : Control n) (bounded : work.AllQueriesSatisfy (WorldBound maximum)) :
    (schedule decode route work control).AllQueriesSatisfy (ServiceBound maximum) :=
  simulate_run_queries (handler decode route) (WorldBound maximum) (ServiceBound maximum) work bounded
    (fun query before fits => handler_serviceBound maximum decode route query before fits) control

/-- A keyed service retains the original one-key sealing plaintext. -/
def KeyedBound (maximum : Nat) (query : (PqxdhRecordLiftIdeal.KeyedSpec n).Domain) : Prop :=
  AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost query.2 ≤ maximum

/-- A selected mode call has the same submitted input; all known-key calls are locally interpreted. -/
def ModeBound (maximum : Nat) : PqxdhRecordLiftCtxModes.Spec.Domain → Prop
  | .inl selected => AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost selected ≤ maximum
  | .inr _ => True

/-- Selected and nonselected routing preserve the actual submitted plaintext size. -/
theorem routeKeyed_modeBound (maximum : Nat) (target : PqxdhRecordLiftWorldCompiler.Label n)
    (modes : PqxdhRecordLiftWorldCompiler.Label n → PqxdhRecordLiftIdeal.KeyMode)
    (decode : AdaptiveCtxReceive.RawDecoder) (table : PqxdhRecordLiftChainTable.Table (Slot n))
    (query : (PqxdhRecordLiftIdeal.KeyedSpec n).Domain) (bounded : KeyedBound maximum query) :
    (PqxdhRecordLiftCtxLink.routeKeyed target modes decode table query).AllQueriesSatisfy (ModeBound maximum) := by
  unfold PqxdhRecordLiftCtxLink.routeKeyed
  split
  · rw [allQueriesSatisfy_query_iff]
    exact bounded
  · rw [allQueriesSatisfy_query_iff]
    trivial

/-- The hidden source opening service introduces no sealing plaintext on any parsing or width branch. -/
theorem hiddenOpening_keyedBound (maximum : Nat) (seeds : PqxdhRecordLiftChainTable.Seeds (Slot n))
    (table : PqxdhRecordLiftChainTable.Table (Slot n)) (pending : Opening n) :
    (PqxdhRecordLiftIdeal.hiddenOpening seeds table pending).AllQueriesSatisfy (KeyedBound maximum) := by
  unfold PqxdhRecordLiftIdeal.hiddenOpening
  split
  · trivial
  · split
    · trivial
    · split
      · simp only [AllQueriesSatisfy, isQueryBound_map_iff, isQueryBound_query_iff, KeyedBound,
          AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, Nat.zero_le]
      · trivial

/-- Actual hidden sealing submits exactly its source pending plaintext, including ordinary width rejection and failed writer continuations. -/
theorem hiddenSealing_keyedBound (maximum : Nat) (writer : RawCtxMixedShared.Writer)
    (table : PqxdhRecordLiftChainTable.Table (Slot n)) (pending : Sealing n)
    (frames : PqxdhRecordLiftLoggedAdapters.Frames) (bounded : pending.context.plaintext.length ≤ maximum) :
    ((PqxdhRecordLiftIdeal.hiddenSealing writer table id pending).run frames).AllQueriesSatisfy (KeyedBound maximum) := by
  unfold PqxdhRecordLiftIdeal.hiddenSealing
  split
  · refine ⟨?_, fun reply => ?_⟩
    · exact bounded
    · cases reply <;> trivial
  · trivial

/-- A privately sampled prefix forwarded through the reserved slot cannot submit a selected plaintext. -/
theorem coinProgram_modeBound {Value : Type} (maximum : Nat) (decode : AdaptiveCtxReceive.RawDecoder)
    (work : ProbComp Value) :
    (simulateQ (PqxdhRecordLiftCtxLink.coinForward decode) work).AllQueriesSatisfy (ModeBound maximum) := by
  apply simulate_queries (PqxdhRecordLiftCtxLink.coinForward decode) (fun _ => True) (ModeBound maximum) work (queries_true work)
  intro query _
  rw [PqxdhRecordLiftCtxLink.coinForward, allQueriesSatisfy_query_iff]
  trivial

/-- Caller-known primitive work exposes only its public hash and introduces no selected plaintext. -/
theorem hashProgram_modeBound {Value : Type} (maximum : Nat) (decode : AdaptiveCtxReceive.RawDecoder)
    (work : OracleComp CtxRomAuth.CtxRO Value) :
    (simulateQ (PqxdhRecordLiftCtxLink.hashForward decode) work).AllQueriesSatisfy (ModeBound maximum) := by
  apply simulate_queries (PqxdhRecordLiftCtxLink.hashForward decode) (fun _ => True) (ModeBound maximum) work (queries_true work)
  intro query _
  rw [PqxdhRecordLiftCtxLink.hashForward, allQueriesSatisfy_query_iff]
  trivial

/-- The exact one-key link interpreter preserves selected message lengths through actual private states, cache work and all failures. -/
theorem reduction_modeBound {I KemSK Reader Response : Type} {base : OracleSpec I}
    (maximum : Nat) (target : PqxdhRecordLiftWorldCompiler.Label n)
    (modes : PqxdhRecordLiftWorldCompiler.Label n → PqxdhRecordLiftIdeal.KeyMode)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (query : Service n) (before : PqxdhRecordLiftCtxProtocol.Bare n) (bounded : ServiceBound maximum query) :
    ((PqxdhRecordLiftCtxLink.reduction target modes setup codec query).run before).AllQueriesSatisfy (ModeBound maximum) := by
  cases query with
  | allocate slot =>
      exact allQueriesSatisfy_bind (coinProgram_modeBound maximum _ _) (fun _ => allQueriesSatisfy_pure _ _)
  | lookup coordinate =>
      exact allQueriesSatisfy_bind (coinProgram_modeBound maximum _ _) (fun _ => allQueriesSatisfy_pure _ _)
  | coin coin => exact ⟨trivial, fun _ => trivial⟩
  | hash bytes => exact ⟨trivial, fun _ => trivial⟩
  | charge => trivial
  | publish => trivial
  | knownSend kernel context =>
      exact allQueriesSatisfy_bind (hashProgram_modeBound maximum _ _) (fun _ => allQueriesSatisfy_pure _ _)
  | knownReceive kernel target context =>
      exact allQueriesSatisfy_bind (hashProgram_modeBound maximum _ _) (fun _ => allQueriesSatisfy_pure _ _)
  | opening pending =>
      exact allQueriesSatisfy_bind
        (simulate_queries (PqxdhRecordLiftCtxLink.routeKeyed target modes _ before.chain)
          (KeyedBound maximum) (ModeBound maximum) _ (hiddenOpening_keyedBound maximum _ _ pending)
          (fun query fits => routeKeyed_modeBound maximum target modes _ before.chain query fits))
        (fun _ => allQueriesSatisfy_pure _ _)
  | sealing pending =>
      exact allQueriesSatisfy_bind
        (simulate_queries (PqxdhRecordLiftCtxLink.routeKeyed target modes _ before.chain)
          (KeyedBound maximum) (ModeBound maximum) _ (hiddenSealing_keyedBound maximum _ _ pending before.pending bounded)
          (fun query fits => routeKeyed_modeBound maximum target modes _ before.chain query fits))
        (fun _ => allQueriesSatisfy_pure _ _)

/-- The exact linked client and its original cache-free decision preserve selected message sizes. -/
theorem linkClientOf_modeBound {I KemSK Reader Response E Value : Type} {base : OracleSpec I}
    (maximum : Nat) (target : PqxdhRecordLiftWorldCompiler.Label n)
    (modes : PqxdhRecordLiftWorldCompiler.Label n → PqxdhRecordLiftIdeal.KeyMode)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (PqxdhRecordLiftLaterWorlds.Outcome E Value))
    (decision : PqxdhRecordLiftIdeal.View n E Value → ProbComp Bool)
    (bounded : work.AllQueriesSatisfy (WorldBound maximum)) :
    (PqxdhRecordLiftLaterCtx.linkClientOf target modes setup codec route work decision).AllQueriesSatisfy
      (ModeBound maximum) := by
  exact allQueriesSatisfy_bind
    (simulate_run_queries (PqxdhRecordLiftCtxLink.reduction target modes setup codec)
      (ServiceBound maximum) (ModeBound maximum) _
      (schedule_serviceBound maximum codec.frameRead route work initialControl bounded)
      (fun query before fits => reduction_modeBound maximum target modes setup codec query before fits) _)
    (fun _ => coinProgram_modeBound maximum _ _)

/-- Actual known-key local work forwards only coins and shared hashes to the selected challenger. -/
theorem hashForward_sourceBound {Value : Type} (maximum : Nat)
    (work : OracleComp AdaptiveCtxSharedHash.HashSpec Value) :
    (simulateQ AdaptiveCtxSharedTarget.forward work).AllQueriesSatisfy
      (fun query => AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost query ≤ maximum) := by
  apply simulate_queries AdaptiveCtxSharedTarget.forward (fun _ => True) _ work (queries_true work)
  intro query _
  cases query <;> simp only [AdaptiveCtxSharedTarget.forward, allQueriesSatisfy_query_iff,
    AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, Nat.zero_le]

/-- The actual selected one-key decision client carries its existing source-byte cap, including all locally interpreted known-key work. -/
theorem decisionClient_sourceBound (maximum : Nat) (crypto : Pqxdh.Crypto)
    (work : OracleComp PqxdhRecordLiftCtxModes.Spec Bool) (bounded : work.AllQueriesSatisfy (ModeBound maximum)) :
    (PqxdhRecordLiftCtxModes.decisionClient crypto work).AllQueriesSatisfy
      (fun query => AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost query ≤ maximum) := by
  rw [PqxdhRecordLiftCtxModes.decisionClient, AllQueriesSatisfy, isQueryBound_map_iff]
  apply simulate_run_queries (PqxdhRecordLiftCtxModes.reductionImpl crypto) (ModeBound maximum) _ work bounded
  intro query before fits
  cases query with
  | inl selected => exact ⟨fits, fun _ => trivial⟩
  | inr known => exact allQueriesSatisfy_bind (hashForward_sourceBound maximum _) (fun _ => allQueriesSatisfy_pure _ _)

/-- Every actual selected record-hybrid client has the source-derived per-seal byte cap. -/
theorem selected_sourceBound {I KemSK Reader Response E Value : Type} {base : OracleSpec I}
    (maximum : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (PqxdhRecordLiftLaterWorlds.Outcome E Value))
    (decision : PqxdhRecordLiftIdeal.View n E Value → ProbComp Bool)
    (budget : PqxdhDeploymentInterface.Budget) (step : Fin (PqxdhRecordLiftIdeal.hops n budget))
    (bounded : work.AllQueriesSatisfy (WorldBound maximum)) :
    (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
      (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step)).AllQueriesSatisfy
      (fun query => AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost query ≤ maximum) :=
  decisionClient_sourceBound maximum setup.source.crypto _
    (linkClientOf_modeBound maximum _ _ setup codec route work decision bounded)

/-- Public CBOR refusal forwards an original request once or returns its normal refusal; it preserves the original message cap. -/
theorem cbor_client_worldBound {Value : Type} (maximum : Nat) (work : OracleComp (WorldSpec n) Value)
    (bounded : work.AllQueriesSatisfy (WorldBound maximum)) (shell : CborRecordWorldClient.Shell) :
    (CborRecordWorldClient.client work shell).AllQueriesSatisfy (WorldBound maximum) := by
  rw [CborRecordWorldClient.client, AllQueriesSatisfy, isQueryBound_map_iff]
  apply simulate_run_queries CborRecordWorldClient.handler (WorldBound maximum) (WorldBound maximum) work bounded
  intro query before fits
  simp only [CborRecordWorldClient.handler, StateT.run]
  split
  · trivial
  · simpa only [CborRecordWorldClient.forward, AllQueriesSatisfy, isQueryBound_map_iff,
      isQueryBound_query_iff] using fits

/-- The exact selected hybrid client seals at most once. This uses the existing fresh-coordinate compiler theorem and preserves arbitrary decision coins. -/
theorem selected_seals {I KemSK Reader Response E Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (PqxdhRecordLiftLaterWorlds.Outcome E Value))
    (decision : PqxdhRecordLiftIdeal.View n E Value → ProbComp Bool)
    (cost : Nat) (coins : ∀ view, (decision view).IsTotalQueryBound cost)
    (budget : PqxdhDeploymentInterface.Budget) (step : Fin (PqxdhRecordLiftIdeal.hops n budget)) :
    (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
      (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step)).IsQueryBoundP
      AdaptiveCtxQueryBounds.SourceSeal 1 := by
  let target := PqxdhRecordLiftChainOrder.entryAt (positions := PqxdhRecordLiftIdeal.positions budget) step
  let modes : PqxdhRecordLiftWorldCompiler.Label n → PqxdhRecordLiftIdeal.KeyMode := PqxdhRecordLiftCtxHybrid.hybridModes (PqxdhRecordLiftIdeal.positions budget) step.val
  have linked := PqxdhRecordLiftLaterCtx.link_route_of target modes setup codec route work decision
    (PqxdhRecordLiftCtxModeBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) _ _ cost 0
    (PqxdhRecordLiftCtxBills.reduction_seal target modes setup codec)
    (PqxdhRecordLiftLaterCtx.schedule_target_seal target codec route work) coins
    (fun _ hit => by simp [PqxdhRecordLiftCtxModeBounds.TargetClass] at hit)
  simp only [Nat.mul_zero, Nat.add_zero] at linked
  simpa only [PqxdhRecordLiftCtxModes.decisionClient, isQueryBoundP_map_iff,
    PqxdhRecordLiftLaterCtx.stepClientOf, target, modes] using
    PqxdhRecordLiftCtxModeBounds.target_bound setup.source.crypto AdaptiveCtxQueryBounds.SourceSeal
      AdaptiveCtxSharedTarget.forward_seal_class _ 1 linked AdaptiveCtxDynamicKnownKeys.initialReduction

/-- Source size transport and the existing one-seal theorem derive the exact selected client's submitted plaintext budget. -/
theorem selected_plaintextBound {I KemSK Reader Response E Value : Type} {base : OracleSpec I}
    (maximum : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (PqxdhRecordLiftLaterWorlds.Outcome E Value))
    (decision : PqxdhRecordLiftIdeal.View n E Value → ProbComp Bool)
    (cost : Nat) (coins : ∀ view, (decision view).IsTotalQueryBound cost)
    (budget : PqxdhDeploymentInterface.Budget) (step : Fin (PqxdhRecordLiftIdeal.hops n budget))
    (bounded : work.AllQueriesSatisfy (WorldBound maximum)) :
    AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound
      (PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
        (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route work decision budget step)) maximum := by
  simpa only [Nat.one_mul] using
    AdaptiveCtxFullOutputPlaintextBudgets.source_plaintext_bound_of_sizes _ maximum 1
      (selected_sourceBound maximum setup codec route work decision budget step bounded)
      (selected_seals setup codec route work decision cost coins budget step)

end BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.normalBegin_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.normalBegin_context
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.sendProgram_localBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.sendProgram_localBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.admittedSend_localBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.admittedSend_localBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.receiveProgram_localBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.receiveProgram_localBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.localLift_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.localLift_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.kernelSend_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.kernelSend_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.kernelReceive_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.kernelReceive_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerSend_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerSend_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerReceive_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerReceive_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerStep_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerStep_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerRun_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.ownerRun_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.resolve_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.resolve_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.capability_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.capability_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.effects_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.effects_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.serverStep_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.serverStep_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.beaconStep_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.beaconStep_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.handler_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.handler_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.schedule_serviceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.schedule_serviceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.routeKeyed_modeBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.routeKeyed_modeBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hiddenOpening_keyedBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hiddenOpening_keyedBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hiddenSealing_keyedBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hiddenSealing_keyedBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.coinProgram_modeBound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.coinProgram_modeBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hashProgram_modeBound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hashProgram_modeBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.reduction_modeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.reduction_modeBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.linkClientOf_modeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.linkClientOf_modeBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hashForward_sourceBound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.hashForward_sourceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.decisionClient_sourceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.decisionClient_sourceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.selected_sourceBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.selected_sourceBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.cbor_client_worldBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.cbor_client_worldBound
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.selected_seals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.selected_seals
/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.selected_plaintextBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftPlaintextPredicates.selected_plaintextBound
