-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource
/-! The flagged attacker phase of the no-slot component, flattened into one handler family, and its masked bit independence.

`family bit` is the attacker-phase stack of `LorProtectionReference.flagged`, the flagged reference run of the slot partition: the marked network monitor with challenge bit `bit` (`MarkedClient.handler`) over the native raw parser with its legacy ledger (`MarkedLower.handler`) over the flagged native typed callbacks and private markers (`LorProtectionFlag.native`). `family_run` states that simulating an adaptive program with the flattened family is exactly the nested simulation used by `flagged`.

`project` forgets only the legacy ledger, and `bad` holds once the private success flag is raised, that is once a material demand was answered while the challenge Build was marked active. `family_common` proves that, from any start state, the two challenge bits give the same law of the flag-blanked projected outcome of every adaptive program. It is an instance of `LorMaskedProjection.masked_projection`:

- absorption: no callback lowers the flag (`LorNoneCommonBuild.typed_flag`);
- congruence: the legacy ledger is write-only on every non-secrecy native call (`IdealLedgerMarkedSource.query_source`), and the monitor issues only such calls and private markers;
- step: the monitor reads the bit only in an accepted challenge, which is one flagged typed Build of the converted chosen application between two private markers; two admissible challenge alternatives convert to equal-length applications, and `LorNoneCommonBuild.typed_masked` makes the two Builds agree after blanking flagged outcomes.

Every statement is an exact equality, an equality in distribution or a support fact about the actual handlers; no cryptographic assumption, loss term or execution premise is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (FlagState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild (maskFlag)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries (IsSecrecy)
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}

/-- The projected state: the monitor and the flagged native state, with the legacy ledger forgotten. -/
abbrev View (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  Monitor × (Unit × FlagState n KemSK ProviderState P mldsa)

/-- Forget the write-only legacy ledger. -/
def project {mldsa : RegistrationNativeMldsa.Source} :
    Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa) → View n KemSK ProviderState P mldsa :=
  Prod.map id (Prod.map (fun _ => ()) id)

/-- Bad: the private success flag is raised. -/
def bad {mldsa : RegistrationNativeMldsa.Source} (state : View n KemSK ProviderState P mldsa) : Prop :=
  state.2.2.2.2 = true

instance badDecidable {mldsa : RegistrationNativeMldsa.Source} :
    DecidablePred (bad (n := n) (KemSK := KemSK) (ProviderState := ProviderState) (P := P) (mldsa := mldsa)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

section Family
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (crypto : Pqxdh.Crypto) (parser : RegistrationNativeWire.Wire) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

local notation "FLAG" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native (n := n) setup codec route wire sign
  seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration
  reservePeer reserveFrame erased helper writer

/-- The marked native parser with its legacy ledger, flattened over the flagged native callbacks. -/
noncomputable def lower : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
    (StateT (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId bounds) FLAG

/-- The flattened flagged family: the marked monitor with challenge bit `bit` over the parser and the flagged native callbacks. -/
noncomputable def family (bit : Bool) : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec
    (StateT (Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa)) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)
    (lower setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds)

local notation "LOWER" => lower (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
  publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds
local notation "FAMILY" => family (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
  publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds

/-- Simulating an adaptive program with the flattened family is exactly the nested flagged simulation of the marked compilers. -/
theorem family_run {A : Type} (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : Monitor) (state : FlagState n KemSK ProviderState P mldsa) :
    (simulateQ FLAG (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto parser serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor))).run state =
      (fun result => (((result.1, result.2.1), result.2.2.1), result.2.2.2)) <$>
        (simulateQ (FAMILY bit) work).run (monitor, (RegistrationNativeLedger.empty, state)) := by
  unfold family lower
  rw [stack_run, stack_run, Functor.map_map]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, Functor.map_map]
  exact (id_map _).symm

/-! ### Absorption -/

/-- No flagged native callback lowers the flag. -/
private theorem native_flag (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain)
    (before : FlagState n KemSK ProviderState P mldsa) (flagged : before.2.2 = true) :
    ∀ result ∈ support ((FLAG query).run before), result.2.2.2 = true := by
  rcases query with typed | marker
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_flag setup codec route wire sign seed scalar candidate
      provider keyView failure allocation erased helper writer checks mldsa selectedOwner selectedAccept publicPrekey reserveRegistration
      reservePeer reserveFrame typed before flagged
  · intro result member
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native] at member
    subst member
    exact flagged

omit primitive in
private theorem trivial_layer {I J S : Type} {upper : OracleSpec.{0,0} I} {lower : OracleSpec.{0,0} J}
    (h : QueryImpl upper (StateT S (OracleComp lower))) : LayerPreserves h (fun _ => True) (fun _ => True) (fun _ => True) :=
  fun _ _ _ _ => ⟨true_safe _, fun _ _ => trivial⟩

/-- A raised flag stays raised after every query of either family. -/
theorem absorb (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (state : Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa)) (start : bad (project state)) :
    ∀ result ∈ support ((FAMILY bit query).run state), bad (project result.2) := by
  have nativePreserves : Preserves FLAG (fun state : FlagState n KemSK ProviderState P mldsa => state.2.2 = true) (fun _ => True) :=
    fun query _ before flagged => native_flag setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner
      selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query before
      flagged
  have lowerPreserves : Preserves LOWER (fun state : RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa =>
      True ∧ state.2.2.2 = true) (fun _ => True) :=
    stack_preserves (trivial_layer (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId bounds))
      nativePreserves
  have preserves : Preserves (FAMILY bit) (fun state : Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa) =>
      True ∧ (True ∧ state.2.2.2.2 = true)) (fun _ => True) :=
    stack_preserves (trivial_layer (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)) lowerPreserves
  intro result member
  exact (preserves query trivial state ⟨trivial, trivial, start⟩ result member).2.2

/-! ### Congruence -/

/-- Monitor-interface calls that are not secrecy calls. -/
def Plain (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.Domain) : Prop := ¬ IsSecrecy query

omit primitive in
/-- Every ordinary monitor callback issues only native core calls. -/
private theorem ordinary_plain (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) (before : Monitor) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.ordinary query).run before) Plain := by
  show AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
    ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before)) Plain
  apply simulate_safe _ (fun native : RegistrationNativeInterface.Query => native.isRight = false) Plain (fun native core =>
    (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec) (.inl native) Plain).mpr
      (by simp only [Plain, IsSecrecy, core, Bool.false_eq_true, not_false_eq_true]))
  rcases query with coin | command
  · exact map_safe _ _ _ (map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr rfl))
  · cases command with
    | finish owner bytes =>
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.finish]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr rfl) fun _ => trivial
    | _ => exact map_safe _ _ _ (map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr rfl))

omit primitive in
/-- The marked monitor keeps its state exactly and issues only native core calls and private markers. -/
private theorem monitor_layer (bit : Bool) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit) id (fun _ => True) Plain := by
  intro query _ state state' same
  have equal : state = state' := same
  subst equal
  refine ⟨rfl, ?_⟩
  rcases query with query | ⟨session, left, right⟩
  · exact ordinary_plain query state
  · show AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run state) Plain
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge
    simp only [StateT.run]
    split
    · refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr id) fun _ => ?_
      refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr ?_) fun _ => ?_
      · simp only [Plain, IsSecrecy, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery, Sum.isRight_inl,
          Bool.false_eq_true, not_false_eq_true]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr id) fun _ => trivial
    · trivial

omit primitive in
/-- The marked parser forgets its write-only legacy ledger exactly on every non-secrecy call. -/
private theorem ledger_layer :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId bounds)
      (fun _ => ()) Plain (fun _ => True) := by
  intro query plain state state' _
  have frame := fun before => RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.query_source crypto parser
    serverKeyId bounds query before plain
  refine ⟨?_, true_safe _⟩
  have expand : ∀ before, Prod.map id (fun _ => ()) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId bounds query).run before =
      (fun value => (value, ())) <$> (Prod.fst <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId bounds query).run before) := by
    intro before
    rw [Functor.map_map]
    rfl
  rw [expand, expand, frame state, frame state']

/-- The flagged native callbacks are trivially congruent for the identity projection. -/
private theorem native_congruent : Congruent FLAG id (fun _ => True) := by
  intro query _ state state' same
  have equal : state = state' := same
  subst equal
  rfl

/-- Exact congruence of the whole flattened family for the ledger-forgetting projection on every query, for each fixed bit. -/
theorem family_congruent (bit : Bool) : Congruent (FAMILY bit) project (fun _ => True) := by
  have native := native_congruent (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
    publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  have low : Congruent LOWER (Prod.map (fun _ => ()) id) Plain := stack_congruent (ledger_layer crypto parser serverKeyId bounds) native
  exact stack_congruent (monitor_layer bit) low

/-! ### The per-query step -/

/-- A private marker below the monitor only sets the tracker's activity flag. -/
theorem marker_run (active : Bool) (state : RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa) :
    (LOWER (.inr active)).run state = pure ((), (state.1, (state.2.1, ({ state.2.2.1 with active := active }, state.2.2.2)))) :=
  rfl

/-- The marked parser turns a native Build into one flagged typed Build with the converted application; its legacy ledger is forgotten. -/
theorem ledger_build (session : Nat) (payload : Option Pqxdh.Bytes) (ledgerState : RegistrationNativeLedger.State)
    (rest : FlagState n KemSK ProviderState P mldsa) :
    (fun result => (result.1, result.2.2)) <$> (LOWER (.inl (.inl (.inr (.build session payload))))).run (ledgerState, rest) =
      (fun result => (RegistrationNativeRawAdapter.responseOption result.1, result.2)) <$>
        (FLAG (.inl (.inr (.build session (RegistrationNativeRawAdapter.application payload))))).run rest := by
  unfold lower
  rw [stack_apply, Functor.map_map]
  have parsed : Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId
      bounds (.inl (.inl (.inr (.build session payload))))).run ledgerState =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
        (RegistrationNativeInterface.project .P (.inl (.inr (.build session payload))) <$>
          RegistrationNativeRawAdapter.adapter parser (.inr (.build session payload))) := by
    show Prod.fst <$> simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original crypto parser serverKeyId bounds
        (.inl (.inr (.build session payload)))).run ledgerState) = _
    rw [← simulateQ_map, RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core crypto parser
      serverKeyId bounds (.inr (.build session payload)) ledgerState]
  have expand : (fun result => ((result.1.1, (result.1.2, result.2)).1, (result.1.1, (result.1.2, result.2)).2.2)) <$>
      (simulateQ FLAG ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser serverKeyId bounds
        (.inl (.inl (.inr (.build session payload))))).run ledgerState)).run rest =
      (simulateQ FLAG (Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto parser
        serverKeyId bounds (.inl (.inl (.inr (.build session payload))))).run ledgerState)).run rest := by
    rw [simulateQ_map, StateT.run_map]
  rw [expand, parsed]
  simp only [RegistrationNativeRawAdapter.adapter, simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed, StateT.run_map, Functor.map_map]
  rfl

/-- The monitor after an accepted challenge with native reply `reply`. -/
def acceptedMonitor (session : Nat) (left right : Slice U8) (before : Monitor)
    (reply : Option PqxdhServerRegistrationPublication.Response) : Monitor :=
  { before with
    available := Function.update before.available session false
    selected := some ⟨session, before.available session, before.transcript⟩
    transcript := before.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply] }

/-- After forgetting the ledger, an accepted challenge is a fixed function of the flagged typed Build of the converted chosen application, run with the tracker marked active. -/
theorem challenge_project (bit : Bool) (session : Nat) (left right : Slice U8) (monitor : Monitor)
    (accepted : (!monitor.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right))
    (ledgerState : RegistrationNativeLedger.State) (rest : FlagState n KemSK ProviderState P mldsa) :
    Prod.map id project <$> (FAMILY bit (.inr (.build session left right))).run (monitor, (ledgerState, rest)) =
      (fun result => (RegistrationNativeRawAdapter.responseOption result.1,
        (acceptedMonitor session left right monitor (RegistrationNativeRawAdapter.responseOption result.1),
          ((), (result.2.1, ({ result.2.2.1 with active := false }, result.2.2.2)))))) <$>
        (FLAG (.inl (.inr (.build session (RegistrationNativeRawAdapter.application
          (some (TranscriptAuthParts.absSlice (if bit then right else left)))))))).run
          (rest.1, ({ rest.2.1 with active := true }, rest.2.2)) := by
  have chosen : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run monitor =
      (do
        let _ ← (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.query (.inr true) :
          OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec Unit)
        let reply ← RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
          (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery
            (.inr (.build session (some (if bit then right else left)))))
        let _ ← (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.query (.inr false) :
          OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec Unit)
        pure (reply, acceptedMonitor session left right monitor reply)) := by
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_left accepted]
    rfl
  unfold family
  rw [stack_apply]
  erw [chosen]
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward]
  rw [marker_run]
  simp only [pure_bind]
  have tail : ∀ outcome : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Native.Range
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery
        (.inr (.build session (some (if bit then right else left))))) ×
      (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa),
      ((LOWER (.inr false)).run outcome.2 >>= fun after =>
        (simulateQ LOWER (pure (outcome.1, acceptedMonitor session left right monitor outcome.1))).run after.2) =
      pure ((outcome.1, acceptedMonitor session left right monitor outcome.1),
        (outcome.2.1, (outcome.2.2.1, ({ outcome.2.2.2.1 with active := false }, outcome.2.2.2.2)))) := by
    intro outcome
    rw [marker_run]
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
  rw [bind_congr tail, bind_pure_comp, Functor.map_map, Functor.map_map]
  show ((fun result : Option PqxdhServerRegistrationPublication.Response × FlagState n KemSK ProviderState P mldsa =>
      (result.1, (acceptedMonitor session left right monitor result.1,
        ((), (result.2.1, ({ result.2.2.1 with active := false }, result.2.2.2)))))) ∘
      (fun result => (result.1, result.2.2))) <$>
      (LOWER (.inl (.inl (.inr (.build session (some (TranscriptAuthParts.absSlice (if bit then right else left)))))))).run
        (ledgerState, (rest.1, ({ rest.2.1 with active := true }, rest.2.2))) = _
  rw [comp_map, ledger_build, Functor.map_map]

omit primitive in
/-- Two admissible challenge alternatives convert to equal-length typed applications. -/
private theorem application_lengths (left right : Slice U8)
    (same : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    ∃ leftSlice rightSlice,
      RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice left)) = some leftSlice ∧
      RegistrationNativeRawAdapter.application (some (TranscriptAuthParts.absSlice right)) = some rightSlice ∧
      leftSlice.val.length = rightSlice.val.length := by
  have bounded : ∀ slice : Slice U8, (TranscriptAuthParts.absSlice slice).length ≤ Std.Usize.max := fun slice => by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using slice.property
  refine ⟨⟨(TranscriptAuthParts.absSlice left).map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by
      simpa only [List.length_map] using bounded left⟩,
    ⟨(TranscriptAuthParts.absSlice right).map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by
      simpa only [List.length_map] using bounded right⟩, ?_, ?_, ?_⟩
  · unfold RegistrationNativeRawAdapter.application
    simp only [Option.getD_some, bounded left, ↓reduceDIte]
  · unfold RegistrationNativeRawAdapter.application
    simp only [Option.getD_some, bounded right, ↓reduceDIte]
  · simpa only [List.length_map] using same

omit primitive in
/-- Blanking a projected outcome whose flag is raised factors through blanking the flagged typed outcome. -/
private theorem factor {X Y : Type} (work : ProbComp (X × FlagState n KemSK ProviderState P mldsa))
    (observe : X × FlagState n KemSK ProviderState P mldsa → Y × View n KemSK ProviderState P mldsa)
    (kept : ∀ result, (observe result).2.2.2.2.2 = result.2.2.2) :
    (fun result => maskOut bad (observe result)) <$> work =
      Option.map observe <$> (maskFlag (fun state : FlagState n KemSK ProviderState P mldsa => state.2.2) <$> work) := by
  rw [Functor.map_map]
  congr 1
  funext result
  by_cases raised : result.2.2.2 = true
  · simp [maskOut, maskFlag, bad, kept, raised]
  · simp [maskOut, maskFlag, bad, kept, raised]

/-- Same-state challenge comparison: the two challenge bits give the same law of the flag-blanked projected outcome. -/
theorem challenge_same (session : Nat) (left right : Slice U8)
    (state : Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa)) :
    maskOut bad <$> Prod.map id project <$> (FAMILY false (.inr (.build session left right))).run state =ᵈ
      maskOut bad <$> Prod.map id project <$> (FAMILY true (.inr (.build session left right))).run state := by
  obtain ⟨monitor, ledgerState, rest⟩ := state
  by_cases accepted : (!monitor.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
  · rw [challenge_project setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds false
        session left right monitor accepted,
      challenge_project setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds true
        session left right monitor accepted, Functor.map_map, Functor.map_map]
    obtain ⟨leftSlice, rightSlice, parsedLeft, parsedRight, lengths⟩ := application_lengths left right accepted.2.1
    erw [parsedLeft, parsedRight]
    have shape := fun work => factor mldsa work (fun result : RustM (Option (U64 × Pqxdh.Bytes)) × FlagState n KemSK ProviderState P mldsa =>
      (RegistrationNativeRawAdapter.responseOption result.1,
        (acceptedMonitor session left right monitor (RegistrationNativeRawAdapter.responseOption result.1),
          ((), (result.2.1, ({ result.2.2.1 with active := false }, result.2.2.2)))))) (fun _ => rfl)
    have toEq : ∀ {Z : Type} {x y : ProbComp Z}, x = y → x =ᵈ y := fun equal => equal ▸ EvalDistEq.refl _
    exact (toEq (shape _)).trans (((RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_masked setup codec route
      wire sign seed scalar candidate provider keyView failure allocation erased helper writer checks mldsa selectedOwner selectedAccept
      publicPrekey reserveRegistration reservePeer reserveFrame session leftSlice rightSlice lengths
      (rest.1, ({ rest.2.1 with active := true }, rest.2.2)) rfl).symm.map _).trans (toEq (shape _)).symm)
  · have refused : ∀ bit, (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit
        (.inr (.build session left right))).run monitor =
        pure (none, { monitor with transcript := monitor.transcript ++
          [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none] }) := by
      intro bit
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_right accepted]
    unfold family
    rw [stack_apply, stack_apply, refused false, refused true]

/-- The same-state per-query step of `LorMaskedProjection.masked_projection`: only the challenge reads the bit. -/
theorem step (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (state : Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa)) :
    maskOut bad <$> Prod.map id project <$> (FAMILY false query).run state =ᵈ
      maskOut bad <$> Prod.map id project <$> (FAMILY true query).run state := by
  rcases query with query | ⟨session, left, right⟩
  · exact EvalDistEq.refl _
  · exact challenge_same setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds session
      left right state

/-- Masked bit independence of the flattened flagged family: from any start state, every adaptive program has the same law of its flag-blanked, ledger-forgetting projected outcome under both challenge bits. -/
theorem family_common {α : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec α)
    (state : Monitor × (RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa)) :
    maskOut bad <$> Prod.map id project <$> (simulateQ (FAMILY false) work).run state =ᵈ
      maskOut bad <$> Prod.map id project <$> (simulateQ (FAMILY true) work).run state :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection (fun bit => FAMILY bit) project bad
    (fun bit query state start => absorb setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId
      bounds bit query state start)
    (fun bit query state state' same _ => by
      rw [family_congruent setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId bounds bit
        query trivial state state' same])
    (fun query state _ => step setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto parser serverKeyId
      bounds query state)
    work state

end Family

#guard_full_output_values family_common includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection, RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_masked, RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_flag, RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.query_source, family_congruent, absorb, challenge_same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.View' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.View

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.badDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.badDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.absorb

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.Plain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.Plain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.marker_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.marker_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.ledger_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.ledger_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.acceptedMonitor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.acceptedMonitor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.challenge_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.challenge_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.challenge_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.challenge_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_common
