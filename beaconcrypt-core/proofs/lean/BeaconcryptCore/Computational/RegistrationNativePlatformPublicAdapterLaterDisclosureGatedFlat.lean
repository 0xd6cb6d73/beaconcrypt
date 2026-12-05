-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedEntropyWorld
/-! The post-extended gated World run flattened onto the same complete native state as the first phase.

`postRun` interprets an adaptive archival post continuation (coins, public HMAC, shared BLAKE2b hashes, embedded in the World by `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld` with the setup's public HMAC) through the literal public cursor client, the compiled record control and the CTX private interpreter, on the complete state `CborRawRecordFlat.NativeState n E` that the first phase reaches; the environment state is retained and is only read by the continuation. The post phase changes neither the environment state, the public cursor nor the record control, and it produces no record frame (`postRun_view`), so every caller-known kernel persists (`postRun_known`); the secrecy ledger of the first phase is not an input of `postRun` and is retained unchanged by `laterRun`.

`laterRun` is the post-extended version of `RegistrationNativePlatformGatedEntropyInitial.run` for a Mode P adversary: the unchanged flattened first phase from the empty secrecy ledger at an arbitrary reached native state, then `postRun` of the continuation on the first-phase value and the reached environment state. `laterRun_flat` identifies it with the cursor/Protocol/private-service interpretation of the World program `laterProgram` (the existing initialized gated World program followed by the post step), and `run_transport` identifies its native projection, through `RegistrationNativeEntropyPort.environment`, with the post-extended gated program run `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run`. No statement of this module has a premise. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat
open PqxdhRecordLiftInterface (Environment WorldSpec effectLift)
open PqxdhRecordLiftIdeal (KeyMode CtxPrivate Client ctxInterpreter)
open PqxdhRecordLiftWorldCompiler (Label)
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhDeploymentInterface (FreshBounds ModeSpec asModeO Handle)
open CborRawRecordFlat (NativeState)
open CborRawRecordOriginFlatten (interpret interpret_bind interpret_pure)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram (postWorld postStep)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec
local notation "Born" => PqxdhRegistrationJointServerBirth.ClientCreated (Std.Array Std.U8 151#usize)
variable {n : Nat} {ι KemSK Reader Response E X Out Failure : Type} {base : OracleSpec ι}

/-- The post phase on the complete reached native state: the World embedding of the post continuation is interpreted by the actual cursor client, record control and CTX private interpreter; the environment state is kept. -/
noncomputable def postRun (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (adversary : OracleComp PostSpec Out) (state : NativeState n E) : ProbComp (Out × NativeState n E) :=
  (fun result => (result.1.1.1, (((state.1.1.1, result.1.1.2), result.1.2), result.2))) <$>
    interpret (ctxInterpreter modes replace setup codec) codec route
      (simulateQ (postWorld (n := n) setup.hmac) adversary) state.1.1.2 state.1.2 state.2

/-- The post step on the old-ledger World outcome: no outcome stays no outcome; an outcome runs the post continuation on the first-phase value and the reached environment state. -/
def worldStep (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : X → E → OracleComp PostSpec Out) :
    Option (Born × (X × PqxdhDeploymentSecrecy.Ledger) × E) →
      OracleComp (WorldSpec n) (Option (Born × ((X × Out) × PqxdhDeploymentSecrecy.Ledger) × E))
  | none => pure none
  | some (born, (value, ledger), state) =>
      (fun output => some (born, ((value, output), ledger), state)) <$>
        simulateQ (postWorld hmac) (continuation value state)

/-- The post-extended initialized gated World program: the existing Mode P gated World program from a reached environment state, then the post step. -/
noncomputable def laterProgram (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (crypto : Pqxdh.Crypto)
    (codec : Codec Reader Response) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (initial : E) (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : X → E → OracleComp PostSpec Out) :
    OracleComp (WorldSpec n) (Option (Born × ((X × Out) × PqxdhDeploymentSecrecy.Ledger) × E)) :=
  RegistrationNativePlatformGatedEntropyWorld.program env reserve crypto codec serverKid bounds .P adversary created initial >>=
    worldStep hmac continuation

/-- The post-extended raw run: the flattened first phase of `RegistrationNativePlatformGatedEntropyInitial.run` from the empty secrecy ledger at the reached native state, then the post phase on the first-phase value and environment state; the first-phase ledger is retained. -/
noncomputable def laterRun (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (serverKid : Std.U64) (bounds : FreshBounds) (adversary : OracleComp (ModeSpec .P) X)
    (continuation : X → E → OracleComp PostSpec Out)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    ProbComp (Client n E (X × Out) × CtxPrivate n) :=
  (simulateQ (RegistrationNativePlatformGatedRecordFreshCoupling.fullImpl modes replace setup codec route env reserve
      serverKid bounds) (asModeO .P adversary)).run (PqxdhDeploymentSecrecy.Ledger.empty, state) >>= fun result =>
    (fun later => ((some (PqxdhRegistrationJointServerBirth.encode created, ((result.1, later.1), result.2.1),
        later.2.1.1.1), later.2.1.2), later.2.2)) <$>
      postRun modes replace setup codec route (continuation result.1 result.2.2.1.1.1) result.2.2

/-! ### The post phase keeps the public state -/

private theorem onBase_keep {α : Type} (work : StateT (PqxdhRecordLiftProtocol.Private n) ProbComp α)
    (secret : CtxPrivate n) (keep : ∀ p ∈ support (work.run secret.base), p.2.produced = secret.base.produced) :
    ∀ p ∈ support ((PqxdhRecordLiftIdeal.onBase work).run secret), p.2.base.produced = secret.base.produced := by
  intro p member
  change p ∈ support ((fun result => (result.1, { secret with base := result.2 })) <$> work.run secret.base) at member
  rw [support_map] at member
  obtain ⟨inner, reached, rfl⟩ := member
  exact keep inner reached

private theorem sampled_keep {α : Type} (work : ProbComp α) (secret : PqxdhRecordLiftProtocol.Private n) :
    ∀ p ∈ support ((PqxdhRecordLiftProtocol.sampled work).run secret), p.2.produced = secret.produced := by
  intro p member
  change p ∈ support ((simulateQ PqxdhRecordLiftWorld.countCoin work).run secret.primitive.1.uniform >>= fun result =>
    pure (result.1, { secret with primitive :=
      ({ secret.primitive.1 with uniform := result.2 }, secret.primitive.2) })) at member
  rw [mem_support_bind_iff] at member
  obtain ⟨inner, _, reached⟩ := member
  rw [mem_support_pure_iff] at reached
  subst reached
  rfl

private theorem service_kept (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (query : PqxdhRecordLiftProtocol.Service n)
    (free : (∃ kind, query = .charge kind) ∨ (∃ coin, query = .coin coin) ∨ (∃ bytes, query = .hash bytes))
    (secret : CtxPrivate n) :
    ∀ result ∈ support ((ctxInterpreter modes replace setup codec query).run secret),
      result.2.base.produced = secret.base.produced := by
  rcases free with ⟨kind, rfl⟩ | ⟨coin, rfl⟩ | ⟨bytes, rfl⟩
  · apply onBase_keep
    intro p member
    change p ∈ support (pure _ : ProbComp _) at member
    rw [mem_support_pure_iff] at member
    subst member
    rfl
  · exact onBase_keep _ secret (sampled_keep _ secret.base)
  · apply onBase_keep
    intro p member
    change p ∈ support ((PqxdhRecordLiftProtocol.sampled ((CtxRomAuth.ctxRandomOracle ((), bytes)).run
      secret.base.primitive.2)).run secret.base >>= fun result =>
        pure (result.1.1, { result.2 with primitive := (result.2.primitive.1, result.1.2) })) at member
    rw [mem_support_bind_iff] at member
    obtain ⟨inner, reached, final⟩ := member
    rw [mem_support_pure_iff] at final
    subst final
    exact sampled_keep _ secret.base inner reached


private theorem coin_kept (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (coin : ℕ) (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n)
    (secret : CtxPrivate n) :
    ∀ result ∈ support (interpret (ctxInterpreter modes replace setup codec) codec route
        (effectLift (n := n) (.inl coin)) shell control secret),
      result.1.1.2 = shell ∧ result.1.2 = control ∧ result.2.base.produced = secret.base.produced := by
  intro result member
  have cursor : (simulateQ CborRecordWorldClient.handler (effectLift (n := n) (.inl coin))).run shell =
      (fun reply => (reply, shell)) <$> effectLift (n := n) (.inl coin) := by
    rw [effectLift, simulateQ_spec_query]
    rfl
  have protocol : (PqxdhRecordLiftProtocol.handler (n := n) codec.frameRead route (.inr (.inl (.inl coin)))).run control =
      ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.charge .coin) :
        OracleComp (PqxdhRecordLiftProtocol.ServiceSpec n) _) >>= fun _ =>
        (fun reply => (reply, control)) <$> ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.coin coin) :
          OracleComp (PqxdhRecordLiftProtocol.ServiceSpec n) _) := by
    simp [PqxdhRecordLiftProtocol.handler, PqxdhRecordLiftProtocol.effects, StateT.run_bind]
    rfl
  rw [interpret, cursor, effectLift, simulateQ_map, StateT.run_map, simulateQ_spec_query, protocol] at member
  simp only [simulateQ_map, simulateQ_bind, simulateQ_spec_query, StateT.run_map, StateT.run_bind, support_map] at member
  obtain ⟨inner, reached, rfl⟩ := member
  rw [mem_support_bind_iff] at reached
  obtain ⟨middle, charged, final⟩ := reached
  rw [support_map] at final
  obtain ⟨last, sampledCoin, rfl⟩ := final
  exact ⟨rfl, rfl, (service_kept modes replace setup codec _ (.inr (.inl ⟨coin, rfl⟩)) _ last sampledCoin).trans
    (service_kept modes replace setup codec _ (.inl ⟨_, rfl⟩) _ middle charged)⟩

private theorem hash_kept (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (bytes : Pqxdh.Bytes) (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n)
    (secret : CtxPrivate n) :
    ∀ result ∈ support (interpret (ctxInterpreter modes replace setup codec) codec route
        (effectLift (n := n) (.inr (.hash bytes))) shell control secret),
      result.1.1.2 = shell ∧ result.1.2 = control ∧ result.2.base.produced = secret.base.produced := by
  intro result member
  have cursor : (simulateQ CborRecordWorldClient.handler (effectLift (n := n) (.inr (.hash bytes)))).run shell =
      (fun reply => (reply, shell)) <$> effectLift (n := n) (.inr (.hash bytes)) := by
    rw [effectLift, simulateQ_spec_query]
    rfl
  have protocol : (PqxdhRecordLiftProtocol.handler (n := n) codec.frameRead route
      (.inr (.inl (.inr (.hash bytes))))).run control =
      ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.charge .hash) :
        OracleComp (PqxdhRecordLiftProtocol.ServiceSpec n) _) >>= fun _ =>
        (fun reply => (reply, control)) <$> ((PqxdhRecordLiftProtocol.ServiceSpec n).query (.hash bytes) :
          OracleComp (PqxdhRecordLiftProtocol.ServiceSpec n) _) := by
    simp [PqxdhRecordLiftProtocol.handler, PqxdhRecordLiftProtocol.effects, PqxdhRecordLiftProtocol.capability,
      StateT.run_bind]
    rfl
  rw [interpret, cursor, effectLift, simulateQ_map, StateT.run_map, simulateQ_spec_query, protocol] at member
  simp only [simulateQ_map, simulateQ_bind, simulateQ_spec_query, StateT.run_map, StateT.run_bind, support_map] at member
  obtain ⟨inner, reached, rfl⟩ := member
  rw [mem_support_bind_iff] at reached
  obtain ⟨middle, charged, final⟩ := reached
  rw [support_map] at final
  obtain ⟨last, hashed, rfl⟩ := final
  exact ⟨rfl, rfl, (service_kept modes replace setup codec _ (.inr (.inr ⟨bytes, rfl⟩)) _ last hashed).trans
    (service_kept modes replace setup codec _ (.inl ⟨_, rfl⟩) _ middle charged)⟩

private theorem post_kept (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (adversary : OracleComp PostSpec Out)
    (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n) (secret : CtxPrivate n) :
    ∀ result ∈ support (interpret (ctxInterpreter modes replace setup codec) codec route
        (simulateQ (postWorld (n := n) hmac) adversary) shell control secret),
      result.1.1.2 = shell ∧ result.1.2 = control ∧ result.2.base.produced = secret.base.produced := by
  induction adversary using OracleComp.inductionOn generalizing shell control secret with
  | pure value =>
      intro result member
      rw [simulateQ_pure, interpret_pure, mem_support_pure_iff] at member
      subst member
      exact ⟨rfl, rfl, rfl⟩
  | query_bind query next ih =>
      intro result member
      simp only [simulateQ_bind, simulateQ_spec_query] at member
      rw [interpret_bind, mem_support_bind_iff] at member
      obtain ⟨middle, first, rest⟩ := member
      have step : middle.1.1.2 = shell ∧ middle.1.2 = control ∧ middle.2.base.produced = secret.base.produced := by
        rcases query with coin | (⟨key, message⟩ | bytes)
        · exact coin_kept modes replace setup codec route coin shell control secret middle first
        · change middle ∈ support (interpret (ctxInterpreter modes replace setup codec) codec route
            (pure (hmac.eval key message)) shell control secret) at first
          rw [interpret_pure, mem_support_pure_iff] at first
          subst first
          exact ⟨rfl, rfl, rfl⟩
        · exact hash_kept modes replace setup codec route bytes shell control secret middle first
      obtain ⟨shellSame, controlSame, producedSame⟩ := ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result rest
      exact ⟨shellSame.trans step.1, controlSame.trans step.2.1, producedSame.trans step.2.2⟩

/-- The post phase leaves the reached environment state, public cursor and record control exactly unchanged, and it produces no record frame. -/
theorem postRun_state (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (adversary : OracleComp PostSpec Out) (state : NativeState n E) :
    ∀ result ∈ support (postRun modes replace setup codec route adversary state),
      result.2.1 = state.1 ∧ result.2.2.base.produced = state.2.base.produced := by
  intro result member
  rw [postRun, support_map] at member
  obtain ⟨inner, reached, rfl⟩ := member
  obtain ⟨shellSame, controlSame, producedSame⟩ :=
    post_kept modes replace setup codec route setup.hmac adversary _ _ _ inner reached
  exact ⟨by dsimp only; rw [shellSame, controlSame], producedSame⟩

/-- The permitted view components written by the record layer are unchanged by the post phase: the produced-frame log, the raw-attempt counters and the handle-to-slot map. -/
theorem postRun_view (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (adversary : OracleComp PostSpec Out) (state : NativeState n E) :
    ∀ result ∈ support (postRun modes replace setup codec route adversary state),
      result.2.2.base.produced = state.2.base.produced ∧
        PqxdhRecordLiftProtocol.rawCounters result.2.1.2 = PqxdhRecordLiftProtocol.rawCounters state.1.2 ∧
        PqxdhRecordLiftIdeal.handleSlot result.2.1.2 = PqxdhRecordLiftIdeal.handleSlot state.1.2 := by
  intro result member
  obtain ⟨kept, produced⟩ := postRun_state modes replace setup codec route adversary state result member
  exact ⟨produced, by rw [kept], by rw [kept]⟩

/-- A caller-known kernel remains caller-known throughout the post phase. The post phase has no secrecy-ledger input, so the first-phase ledger is retained unchanged by `laterRun`. -/
theorem postRun_known (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (adversary : OracleComp PostSpec Out) (state : NativeState n E) (handle : Handle)
    (known : PqxdhRecordLiftFlat.KnownAt state.1.2 handle) :
    ∀ result ∈ support (postRun modes replace setup codec route adversary state),
      PqxdhRecordLiftFlat.KnownAt result.2.1.2 handle := by
  intro result member
  rw [(postRun_state modes replace setup codec route adversary state result member).1]
  exact known

/-! ### The post-extended run as one interpreted World program -/

private theorem interpret_map {S A B : Type} (service : QueryImpl (PqxdhRecordLiftProtocol.ServiceSpec n) (StateT S ProbComp))
    (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) (change : A → B)
    (work : OracleComp (WorldSpec n) A) (shell : CborRecordWorldClient.Shell)
    (control : PqxdhRecordLiftProtocol.Control n) (secret : S) :
    interpret service codec route (change <$> work) shell control secret =
      (fun result => (((change result.1.1.1, result.1.1.2), result.1.2), result.2)) <$>
        interpret service codec route work shell control secret := by
  simp only [interpret, simulateQ_map, StateT.run_map]

/-- The post-extended raw run is the cursor/Protocol/private-service interpretation of the post-extended World program on the reached state, up to forgetting the final public cursor. -/
theorem laterRun_flat (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (serverKid : Std.U64) (bounds : FreshBounds) (adversary : OracleComp (ModeSpec .P) X)
    (continuation : X → E → OracleComp PostSpec Out)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : NativeState n E) :
    laterRun modes replace setup codec route env reserve serverKid bounds adversary continuation created state =
      (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
        interpret (ctxInterpreter modes replace setup codec) codec route
          (laterProgram env reserve setup.source.crypto codec serverKid bounds adversary created state.1.1.1 setup.hmac
            continuation) state.1.1.2 state.1.2 state.2 := by
  rcases state with ⟨⟨⟨initial, shell⟩, control⟩, secret⟩
  have represented := RegistrationNativePlatformGatedRecordFlat.native_program (ctxInterpreter modes replace setup codec)
    env reserve codec route (PqxdhDeploymentSecrecy.wrap setup.source.crypto codec serverKid bounds (asModeO .P adversary))
    initial shell control secret
  rw [PqxdhDeploymentSecrecy.wrap, OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT] at represented
  have full := congrArg (fun computation => (fun w : (X × PqxdhDeploymentSecrecy.Ledger) × NativeState n E =>
    (w.1.1, (w.1.2, w.2))) <$> computation) represented
  simp only [Functor.map_map, Prod.mk.eta, id_map'] at full
  unfold laterRun laterProgram RegistrationNativePlatformGatedEntropyWorld.program
  change (simulateQ ((RegistrationNativePlatformGatedRecordFlat.native (ctxInterpreter modes replace setup codec) env
    reserve codec route).mapStateTBase (PqxdhDeploymentSecrecy.ledgerImpl setup.source.crypto codec serverKid
      bounds)).flattenStateT (asModeO .P adversary)).run _ >>= _ = _
  rw [full, bind_map_left, interpret_bind, map_bind, interpret_map, bind_map_left]
  simp only [PqxdhDeploymentSecrecy.wrap]
  apply bind_congr
  rintro ⟨⟨⟨⟨⟨value, ledger⟩, reached⟩, cursor⟩, record⟩, hidden⟩
  simp only [worldStep, postRun, interpret_map, Functor.map_map, RegistrationNativePlatformGatedRecordFlat.join]

private theorem worldStep_transport {Value : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → E → OracleComp PostSpec Out)
    (outcome : Option (Born × (Value × PqxdhDeploymentSecrecy.Ledger) × RegistrationNativeEntropyPort.State E)) :
    RegistrationNativeEntropyProgram.outcome <$>
      worldStep (n := n) hmac (fun value state => continuation value state.2) outcome =
      postStep hmac continuation (RegistrationNativeEntropyProgram.outcome outcome) := by
  rcases outcome with _ | ⟨born, ⟨value, ledger⟩, state⟩
  · simp only [worldStep, postStep, map_pure, RegistrationNativeEntropyProgram.outcome, Option.map_none]
  · simp only [worldStep, postStep, Functor.map_map, RegistrationNativeEntropyProgram.outcome, Option.map_some,
      RegistrationNativeEntropyExecution.result]

/-- Through the native environment port, the post-extended raw run with the compiled Mode P work and the continuation reading the native environment state is exactly the post-extended gated program run of `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram`, with the native ledger restored. -/
theorem run_transport {Value : Type} (modes : Label n → KeyMode) (replace : Pqxdh.Bytes → Pqxdh.Bytes)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (env : RegistrationNativeEntropyInterface.Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec .P) Value)
    (continuation : Value → E → OracleComp PostSpec Out)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (shell : CborRecordWorldClient.Shell) (control : PqxdhRecordLiftProtocol.Control n) (secret : CtxPrivate n) :
    RegistrationNativeEntropyRun.project <$>
      laterRun modes replace setup codec route (RegistrationNativeEntropyPort.environment env)
        (RegistrationNativePlatformGatedNativeEntropy.reserveLift reserve) serverKid bounds
        (RegistrationNativeEntropyCompile.compile .P work) (fun value state => continuation value state.2) created
        (((([], initial), shell), control), secret) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run modes replace setup codec route env reserve
        serverKid bounds work continuation created initial shell control secret := by
  rw [laterRun_flat]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
  rw [← RegistrationNativePlatformGatedNativeEntropy.program_transport env reserve setup.source.crypto codec serverKid
    bounds .P work created initial]
  have program : (RegistrationNativeEntropyProgram.outcome <$>
      RegistrationNativePlatformGatedEntropyWorld.program (RegistrationNativeEntropyPort.environment env)
        (RegistrationNativePlatformGatedNativeEntropy.reserveLift reserve) setup.source.crypto codec serverKid bounds .P
        (RegistrationNativeEntropyCompile.compile .P work) created ([], initial)) >>= postStep setup.hmac continuation =
      RegistrationNativeEntropyProgram.outcome <$> laterProgram (RegistrationNativeEntropyPort.environment env)
        (RegistrationNativePlatformGatedNativeEntropy.reserveLift reserve) setup.source.crypto codec serverKid bounds
        (RegistrationNativeEntropyCompile.compile .P work) created ([], initial) setup.hmac
        (fun value state => continuation value state.2) := by
    rw [laterProgram, map_bind, bind_map_left]
    simp only [worldStep_transport]
  rw [program, interpret_map]
  simp only [Functor.map_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.worldStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.worldStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.postRun_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterRun_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterRun_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.run_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.run_transport
