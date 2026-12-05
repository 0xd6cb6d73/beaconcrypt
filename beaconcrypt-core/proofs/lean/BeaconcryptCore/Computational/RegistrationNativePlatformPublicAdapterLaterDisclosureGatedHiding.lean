-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat
import BeaconcryptCore.Computational.CborRawRecordHiding
/-! Random-record hiding for the post-extended gated run of the archival later-disclosure experiment.

The post-extended initialized World program `RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat.laterProgram` is syntactically coupled with itself (`laterProgram_couple`): the existing first-phase coupling `RegistrationNativePlatformGatedEntropyWorld.program_couple` gives equal creation, value and environment state and ledgers that agree up to raw-receive plaintexts, and the archival post continuation is coupled with itself with equal results, because each of its World requests is a coin or a shared BLAKE2b hash whose related World replies are equal, and its HMAC requests are answered by the public function (`post_couple`). Through the actual cursor client, record control and random-mode CTX interpreter (`CborRawRecordHiding.client_couple`, `PqxdhRecordLiftHiding.schedule_couple`, `PqxdhRecordLiftHiding.interpreter_couple`) this gives, for any two plaintext replacements that agree on lengths, the same law of the hiding projection of the post-extended raw run from an arbitrary reached native state (`hiding_replace_later`). Hence every observation that factors through the hiding projection has the same law in the post-extended random-record world with the identity replacement and with zeroed hidden plaintexts (`law_zeros_later`), mirroring `RegistrationNativePlatformGatedEntropyPreamble.law_zeros` for the first phase and `PqxdhRecordLiftLaterHiding.later_hiding_replace` for the legacy post phase. No statement of this module has an assumption other than the length agreement of the two replacements and the hiding invariance of the observation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding
open PqxdhRecordLiftInterface (Environment WorldSpec)
open PqxdhRecordLiftIdeal (KeyMode CtxPrivate View HidingView hidingView ctxView)
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhDeploymentInterface (FreshBounds ModeSpec)
open PqxdhRecordLiftHiding (Coupled WorldRel ResultRel PrivRel EqRel)
open PqxdhRecordLiftFlat (zeros zeros_length)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram (postWorld)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFlat (laterProgram laterRun laterRun_flat worldStep)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec
variable {n : Nat} {ι KemSK Reader Response E X Out Failure : Type} {base : OracleSpec ι}

/-- Each archival post request is coupled with itself in the World with equal replies: coins and hashes are World requests whose related replies are equal, and HMAC is the public function. -/
theorem postWorld_couple (hmac : PqxdhSecretInputKdf.HmacSha512) (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    Coupled WorldRel (EqRel query) (postWorld (n := n) hmac query) (postWorld (n := n) hmac query) := by
  rcases query with coin | (⟨key, message⟩ | bytes)
  · exact (Coupled.query (Rr := WorldRel) (.inr (.inl (.inl coin)))).mono fun _ _ same => same
  · exact .pure _ _ rfl
  · exact (Coupled.query (Rr := WorldRel) (.inr (.inl (.inr (.hash bytes))))).mono fun _ _ same => same

/-- The World embedding of an arbitrary adaptive post continuation is coupled with itself with equal results. -/
theorem post_couple (hmac : PqxdhSecretInputKdf.HmacSha512) (adversary : OracleComp PostSpec Out) :
    Coupled WorldRel (fun first second => first = second) (simulateQ (postWorld (n := n) hmac) adversary)
      (simulateQ (postWorld (n := n) hmac) adversary) :=
  Coupled.simulateQ (Rr := EqRel) _ _ (postWorld_couple hmac)
    (Coupled.refl adversary PqxdhRecordLiftHiding.eqRel_eq fun _ => rfl)

/-- The post-extended initialized gated World program with a Mode P adversary is coupled with itself: results agree on the creation, the value and post output, the environment state and the ledger up to raw-receive plaintexts. -/
theorem laterProgram_couple (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (crypto : Pqxdh.Crypto)
    (codec : Codec Reader Response) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (initial : E) (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : X → E → OracleComp PostSpec Out) :
    Coupled WorldRel ResultRel
      (laterProgram env reserve crypto codec serverKid bounds adversary created initial hmac continuation)
      (laterProgram env reserve crypto codec serverKid bounds adversary created initial hmac continuation) := by
  unfold laterProgram
  refine (RegistrationNativePlatformGatedEntropyWorld.program_couple env reserve crypto codec serverKid bounds adversary
    created initial).bind fun first second related => ?_
  rcases first with _ | ⟨born₁, ⟨value₁, ledger₁⟩, state₁⟩ <;>
    rcases second with _ | ⟨born₂, ⟨value₂, ledger₂⟩, state₂⟩ <;> simp only [ResultRel] at related
  · exact .pure _ _ trivial
  · obtain ⟨bornSame, valueSame, ledgers, stateSame⟩ := related
    subst bornSame valueSame stateSame
    exact (post_couple hmac (continuation value₁ state₁)).map fun output₁ output₂ same => by
      subst same
      exact ⟨rfl, rfl, ledgers, rfl⟩

/-- Post-extended random-record hiding for any two plaintext replacements that agree on lengths, from an arbitrary reached native state: the hiding projection of the post-extended raw run has the same law. -/
theorem hiding_replace_later (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : CborRawRecordFlat.NativeState n E)
    (first second : Pqxdh.Bytes → Pqxdh.Bytes) (lengths : ∀ plaintext, (first plaintext).length = (second plaintext).length) :
    (fun result => hidingView (ctxView result)) <$>
      laterRun (fun _ => .random) first setup codec route env reserve serverKid bounds adversary continuation created state =
      (fun result => hidingView (ctxView result)) <$>
        laterRun (fun _ => .random) second setup codec route env reserve serverKid bounds adversary continuation created
          state := by
  rw [laterRun_flat, laterRun_flat]
  simp only [Functor.map_map]
  have client := CborRawRecordHiding.client_couple
    (laterProgram_couple env reserve setup.source.crypto codec serverKid bounds adversary created state.1.1.1 setup.hmac
      continuation) state.1.1.2
  have coupled := Coupled.simulateQ_run _ _ PrivRel
    (PqxdhRecordLiftHiding.interpreter_couple first second lengths setup codec)
    (PqxdhRecordLiftHiding.schedule_couple codec.frameRead route client state.1.2)
    state.2 state.2 ⟨rfl, fun _ => rfl⟩
  have same := coupled.map_eq _ _ fun left right related => PqxdhRecordLiftHiding.hidingView_rel left right related
  simpa only [PqxdhRecordLiftProtocol.schedule, CborRecordWorldClient.client, StateT.run'_eq,
    CborRawRecordOriginFlatten.interpret, simulateQ_map, StateT.run_map, Functor.map_map] using same

/-- Hiding-invariant observations of the post-extended random-record run have the same law with the identity replacement and with zeroed hidden plaintexts, at every reached native state. -/
theorem law_zeros_later (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure)) (serverKid : Std.U64) (bounds : FreshBounds)
    (adversary : OracleComp (ModeSpec .P) X) (continuation : X → E → OracleComp PostSpec Out)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (state : CborRawRecordFlat.NativeState n E)
    (observe : View n E (X × Out) → Bool)
    (invariant : ∀ first second, hidingView first = hidingView second → observe first = observe second) :
    (fun result => observe (ctxView result)) <$>
      laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created state =
      (fun result => observe (ctxView result)) <$>
        laterRun (fun _ => .random) zeros setup codec route env reserve serverKid bounds adversary continuation created
          state := by
  let factor : HidingView n E (X × Out) → Bool := fun projection =>
    @dite _ (∃ view, hidingView view = projection) (Classical.propDecidable _) (fun witness => observe witness.choose)
      (fun _ => false)
  have factored : ∀ view, observe view = factor (hidingView view) := fun view => by
    have existsView : ∃ other, hidingView other = hidingView view := ⟨view, rfl⟩
    simp only [factor, existsView]
    exact invariant _ _ (Eq.symm (Exists.choose_spec (p := fun other => hidingView other = hidingView view) _))
  have replaced := hiding_replace_later setup codec route env reserve serverKid bounds adversary continuation created
    state id zeros (fun message => (zeros_length message).symm)
  calc _ = factor <$> ((fun result => hidingView (ctxView result)) <$>
        laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created
          state) := by
        rw [Functor.map_map]
        exact congrArg (fun function => function <$>
          laterRun (fun _ => .random) id setup codec route env reserve serverKid bounds adversary continuation created
            state) (funext fun result => factored (ctxView result))
    _ = factor <$> ((fun result => hidingView (ctxView result)) <$>
        laterRun (fun _ => .random) zeros setup codec route env reserve serverKid bounds adversary continuation created
          state) := by rw [replaced]
    _ = _ := by
        rw [Functor.map_map]
        exact congrArg (fun function => function <$>
          laterRun (fun _ => .random) zeros setup codec route env reserve serverKid bounds adversary continuation created
            state) (funext fun result => (factored (ctxView result)).symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.postWorld_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.postWorld_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.post_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.post_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.laterProgram_couple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.laterProgram_couple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.hiding_replace_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.hiding_replace_later

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedHiding.law_zeros_later
