-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! A refused challenge Build retains nothing of its application, for the no-slot component of the initial-payload left-or-right proof.

This module compares one Build of the actual native Server frontend for two equal-length applications, under a Server material dictionary that carries a private flag. `maskFlag` blanks every outcome whose flag is raised. `masked_build` is the generic statement: take the literal Server Build program compiled by the literal Server frontend compiler `ServerFrontendCompiler.target`, and run it under any dictionary that never lowers the flag, never switches off an `active` condition, and raises the flag whenever an active material demand is answered. Then, from an active state, the right and left applications give the same law of the blanked outcome (result, reached Server state, platform state and dictionary state).

The proof follows the source program. `LorIdealStepBuildPrepare.program_application` splits the Build program into the common one-use preparation of the left application and the literal service resumption of the prepared descriptor with only its application replaced. Its premise, that the transcript-hash leaf sees the application only as carried data, is proved here for `ServerFrontendCompiler.target` (`target_hash`). A finished preparation (every refusal before the material demand) gives the same continuation. An accepted descriptor resumes with the material service leaf (`service_run`): it first issues the material demand of the descriptor's message, which does not depend on the application. If the demand has no reply, the service returns the Server's previous control state without looking at the application. If it has a reply, the dictionary has raised the flag, and every later outcome stays flagged, so both sides are blanked. The flagged native dictionary of `LorProtectionFlag` satisfies the three dictionary conditions with `active` = the tracker is marked active, which gives `frontend_masked` for the flagged native frontend Build and `typed_masked` for the flagged typed Build callback.

All statements are exact equalities or equalities in distribution on the actual source programs. There is no cryptographic, probability or execution premise. -/
open CoreModels Aeneas OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationPublicationKernelErasure (mapOk)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput (initialApplication adApplication)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare (AdHashApplication)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost FrontendState FlagState)

/-- Blank an outcome whose private flag is raised. -/
def maskFlag {X T : Type} (flag : T → Bool) (result : X × T) : Option (X × T) :=
  if flag result.2 then none else some result

/-- A computation all of whose supported outcomes are observed as `none` has the law of `pure none`. -/
theorem observe_none {Z W : Type} (work : ProbComp Z) (observe : Z → Option W) (blank : ∀ z ∈ support work, observe z = none) :
    observe <$> work =ᵈ (pure none : ProbComp (Option W)) := by
  classical
  have constant : observe <$> work = (fun _ => none) <$> work := by
    simp only [map_eq_bind_pure_comp]
    exact bind_congr_of_forall_mem_support work fun z member => by
      simp only [Function.comp_apply, blank z member]
  rw [constant]
  intro event
  rw [prEvent_map]
  by_cases holds : event none
  · rw [prEvent_const_of_lossless work (prEvent_true_eq_one work) holds]
    rw [prEvent_pure, ite_eq_left holds]
  · rw [prEvent_const_of_not work holds]
    rw [prEvent_pure, ite_eq_right holds]

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {T X Y : Type}
    (observe : X → Y) (work : StateT T M X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The source transcript-hash runner ignores the private application except as carried data, for every hash interpretation. -/
private theorem runWith_application {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : registration.HashRequest → m RegistrationServerAdHash.DigestReply) (replacement : Slice U8)
    (pending : registration.ServerAdHash) :
    (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
        RegistrationServerAdHash.runWith hash (adApplication replacement pending) =
      (fun reply : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) =>
        mapOk (initialApplication replacement) <$> reply) <$>
        ((fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
          RegistrationServerAdHash.runWith hash pending) := by
  unfold RegistrationServerAdHash.runWith
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adRequest]
  cases pending.request with
  | fail error => simp only [map_pure]; rfl
  | div => simp only [map_pure]; rfl
  | ok request =>
    simp only [map_bind, map_pure, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adResume]

section Generic
variable {n : Nat} {P E T : Type}
variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)

local notation "TARGET" => RegistrationNativePlatformServerFrontendCompiler.target (n := n) source view failure allocation erased helper sign
  writer reserve

/-- The transcript-hash leaf of the literal Server frontend compiler ignores the private application except as carried data. -/
theorem target_hash : AdHashApplication TARGET := by
  intro replacement pending
  have natural : ∀ {X Y : Type} (f : X → Y)
      (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) X),
      f <$> (RegistrationNativePlatformServerFrontendCompiler.liftEffects work :
          StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X) =
        RegistrationNativePlatformServerFrontendCompiler.liftEffects (f <$> work) := by
    intro X Y f work
    funext before
    simp only [map_apply, RegistrationNativePlatformServerFrontendCompiler.liftEffects, StateT.run, simulateQ_map]
  have inner : ∀ pending : registration.ServerAdHash,
      (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
          RegistrationNativePlatformServerRestrictedService.adHash (n := n) (Platform := P) (adApplication replacement pending) =
        (fun reply : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) =>
          mapOk (initialApplication replacement) <$> reply) <$>
          ((fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
            RegistrationNativePlatformServerRestrictedService.adHash (n := n) (Platform := P) pending) := fun pending => by
    unfold RegistrationNativePlatformServerRestrictedService.adHash
    exact runWith_application _ replacement pending
  simp only [RegistrationNativePlatformServerFrontendCompiler.target, natural, inner]

variable (dict : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n) (StateT T ProbComp))

/-- The literal material service leaf under a dictionary: the material demand of the descriptor's message, then the previous control state on no reply, or the literal branch on a reply. -/
theorem service_run (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (before : RegistrationServerMaterialFrontend.State)
    (frame : PublicState P) (t : T) :
    (simulateQ dict (((fun published => RegistrationNativePlatformServerMaterialFrontend.finish published before) <$>
        TARGET (.service control initial message)).run frame)).run t =
      ((dict (.inl message)).run t >>= fun found => match found.1 with
        | none => pure ((RegistrationNativePlatformServerMaterialFrontend.finish (.ok (.Err control)) before, frame), found.2)
        | some choice => Prod.map (Prod.map (fun published => RegistrationNativePlatformServerMaterialFrontend.finish published before) id) id <$>
            (simulateQ dict ((RegistrationNativePlatformServerFrontendCompiler.liftEffects
              (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial
                choice)).run frame)).run found.2) := by
  simp only [RegistrationNativePlatformServerFrontendCompiler.target, RegistrationNativePlatformServerFrontendCompiler.service,
    StateT.run_map, StateT.run_bind, StateT.run_lift, simulateQ_map, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc,
    pure_bind, map_bind]
  apply bind_congr
  intro found
  rcases found with ⟨selected, after⟩
  cases selected with
  | none => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | some choice => rfl

/-- Generic masked Build comparison: under a dictionary that keeps its flag, keeps `active` and raises the flag on every answered active material demand, the literal Server Build program gives the same law of flag-blanked outcomes for two equal-length applications from an active state. -/
theorem masked_build (flag : T → Bool) (active : T → Prop)
    (keepFlag : ∀ query t, flag t = true → ∀ result ∈ support ((dict query).run t), flag result.2 = true)
    (keepActive : ∀ query t, active t → ∀ result ∈ support ((dict query).run t), active result.2)
    (raise : ∀ message t, active t → ∀ result ∈ support ((dict (.inl message)).run t), result.1.isSome = true → flag result.2 = true)
    (handle : Nat) (left right : Slice U8) (same : left.val.length = right.val.length)
    (server : RegistrationServerMaterialFrontend.State) (frame : PublicState P) (t : T) (start : active t) :
    maskFlag flag <$> (simulateQ dict ((simulateQ TARGET
        ((RegistrationNativePlatformServerFrontendProgram.program handle (some right)).run server)).run frame)).run t =ᵈ
      maskFlag flag <$> (simulateQ dict ((simulateQ TARGET
        ((RegistrationNativePlatformServerFrontendProgram.program handle (some left)).run server)).run frame)).run t := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application _
      (target_hash source view failure allocation erased helper sign writer reserve) handle left right same server,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application _
      (target_hash source view failure allocation erased helper sign writer reserve) handle left left rfl server]
  simp only [StateT.run_bind, simulateQ_bind, map_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun prepared member => ?_
  have reached : active prepared.2 := forall_mem_support_simulateQ_run_of_bad dict active keepActive _ start prepared member
  rcases prepared with ⟨⟨prepared, frame'⟩, t'⟩
  cases prepared with
  | finished reply before => exact EvalDistEq.refl _
  | demand control initial message before =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.application]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.resume_demand,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.resume_demand, service_run, service_run, map_bind, map_bind]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ fun found foundMember => ?_
    rcases found with ⟨selected, after⟩
    cases selected with
    | none => exact EvalDistEq.refl _
    | some choice =>
      have raised : flag after = true := raise message t' reached _ foundMember rfl
      have blank : ∀ (initial' : RegistrationBoundKeySchedule.PublicInitial) z,
          z ∈ support ((simulateQ dict ((RegistrationNativePlatformServerFrontendCompiler.liftEffects
            (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial'
              choice)).run frame')).run after) →
          maskFlag flag (Prod.map (Prod.map (fun published => RegistrationNativePlatformServerMaterialFrontend.finish published before) id) id z) =
            none := by
        intro initial' z zMember
        have kept : flag z.2 = true :=
          forall_mem_support_simulateQ_run_of_bad dict (fun state => flag state = true) keepFlag _ raised z zMember
        simp only [maskFlag, Prod.map, id_eq, kept, ite_true]
      dsimp only
      rw [Functor.map_map, Functor.map_map]
      exact (observe_none _ _ (blank _)).trans (observe_none _ _ (blank _)).symm

end Generic

section Flagged
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)

local notation "DICT" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary (n := n) setup codec route wire sign
  seed scalar candidate provider

omit primitive in
/-- The flagged dictionary never lowers the flag. -/
private theorem dictionary_flag (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (before : View n KemSK ProviderState × Ghost n) (flagged : before.2.2 = true)
    (result : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Range query × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((DICT query).run before)) : result.2.2.2 = true := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary, StateT.run, support_map,
    Set.mem_image] at supported
  obtain ⟨found, _, rfl⟩ := supported
  simp only [flagged, Bool.true_or]

omit primitive in
/-- The flagged dictionary never switches the tracker's activity off. -/
private theorem dictionary_active (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (before : View n KemSK ProviderState × Ghost n) (active : before.2.1.active = true)
    (result : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Range query × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((DICT query).run before)) : result.2.2.1.active = true := by
  rcases query with message | effect
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary, StateT.run, Functor.map_map,
      support_map, Set.mem_image] at supported
    obtain ⟨found, _, rfl⟩ := supported
    exact (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_active _ _).trans active
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.dictionary, StateT.run, Functor.map_map,
      support_map, Set.mem_image] at supported
    obtain ⟨found, _, rfl⟩ := supported
    exact active

omit primitive in
/-- An answered material demand with an active tracker raises the flag. -/
private theorem dictionary_raise (message : RegistrationNativeRelatedFamily.Message)
    (before : View n KemSK ProviderState × Ghost n) (active : before.2.1.active = true)
    (result : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Range (.inl message) × (View n KemSK ProviderState × Ghost n))
    (supported : result ∈ support ((DICT (.inl message)).run before)) (answered : result.1.isSome = true) : result.2.2.2 = true := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary, StateT.run, support_map,
    Set.mem_image] at supported
  obtain ⟨found, _, rfl⟩ := supported
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.raised, active, Bool.true_and] at answered ⊢
  simp only [answered, Bool.or_true]

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)

/-- The flagged native frontend Build, with a tracker marked active, gives the same law of flag-blanked outcomes for two equal-length applications. -/
theorem frontend_masked (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (left right : Slice U8)
    (same : left.val.length = right.val.length) (before : FrontendState n KemSK ProviderState P mldsa) (active : before.2.2.1.active = true) :
    maskFlag (fun state : FrontendState n KemSK ProviderState P mldsa => state.2.2.2) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend setup codec route wire sign seed scalar candidate provider
          keyView failure allocation erased helper writer reserve mldsa handle (some right)).run before =ᵈ
      maskFlag (fun state : FrontendState n KemSK ProviderState P mldsa => state.2.2.2) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend setup codec route wire sign seed scalar candidate provider
          keyView failure allocation erased helper writer reserve mldsa handle (some left)).run before := by
  have core := masked_build setup.source keyView failure allocation erased helper sign writer reserve DICT
    (fun state => state.2.2) (fun state => state.2.1.active = true)
    (fun query state flagged result member => dictionary_flag setup codec route wire sign seed scalar candidate provider query state flagged
      result member)
    (fun query state active result member => dictionary_active setup codec route wire sign seed scalar candidate provider query state active
      result member)
    (fun message state active result member answered => dictionary_raise setup codec route wire sign seed scalar candidate provider message
      state active result member answered)
    handle left right same before.1.1.1.server (before.1.1.1.environment.receipts, before.1.1.2) (before.2.1, before.2.2) active
  have reshape : ∀ application : Option (Slice U8),
      maskFlag (fun state : FrontendState n KemSK ProviderState P mldsa => state.2.2.2) <$>
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend setup codec route wire sign seed scalar candidate
            provider keyView failure allocation erased helper writer reserve mldsa handle application).run before =
        Option.map (fun result => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.install before.1.1.1
            (result.1.1, (((result.1.2, before.1.2), result.2.1), result.2.2))) <$>
          (maskFlag (fun state : View n KemSK ProviderState × Ghost n => state.2.2) <$>
            (simulateQ DICT ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source keyView failure
              allocation erased helper sign writer reserve)
              ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)).run
              (before.1.1.1.environment.receipts, before.1.1.2))).run (before.2.1, before.2.2)) := by
    intro application
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.evaluateNative, StateT.run, Functor.map_map]
    congr 1
    funext result
    rcases result with ⟨outcome, viewAfter, trackerAfter, flagAfter⟩
    cases flagAfter <;> rfl
  rw [reshape, reshape]
  exact core.map _

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The flagged typed Build callback, with a tracker marked active, gives the same law of flag-blanked outcomes for two equal-length applications. -/
theorem typed_masked (handle : Nat) (left right : Slice U8) (same : left.val.length = right.val.length)
    (before : FlagState n KemSK ProviderState P mldsa) (active : before.2.1.active = true) :
    maskFlag (fun state : FlagState n KemSK ProviderState P mldsa => state.2.2) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed setup codec route wire sign seed scalar candidate provider
          checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased
          helper writer (.inr (.build handle (some right)))).run before =ᵈ
      maskFlag (fun state : FlagState n KemSK ProviderState P mldsa => state.2.2) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed setup codec route wire sign seed scalar candidate provider
          checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased
          helper writer (.inr (.build handle (some left)))).run before := by
  have core := frontend_masked setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer
    reservePeer mldsa handle left right same (before.1.1, (before.1.2, before.2)) active
  have reshape : ∀ application : Option (Slice U8),
      maskFlag (fun state : FlagState n KemSK ProviderState P mldsa => state.2.2) <$>
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed setup codec route wire sign seed scalar candidate provider
            checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased
            helper writer (.inr (.build handle application))).run before =
        Option.map (fun result : RustM (Option (U64 × Pqxdh.Bytes)) × FrontendState n KemSK ProviderState P mldsa =>
            (result.1, ((RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal result.2.1, result.2.2.1),
              result.2.2.2))) <$>
          (maskFlag (fun state : FrontendState n KemSK ProviderState P mldsa => state.2.2.2) <$>
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend setup codec route wire sign seed scalar candidate
              provider keyView failure allocation erased helper writer reservePeer mldsa handle application).run
              (before.1.1, (before.1.2, before.2))) := by
    intro application
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed, StateT.run, Functor.map_map]
    congr 1
    funext result
    rcases result with ⟨outcome, frontAfter, viewAfter, trackerAfter, flagAfter⟩
    cases flagAfter <;> rfl
  rw [reshape (some right), reshape (some left)]
  exact core.map _

/-- Every flagged typed callback keeps a raised flag raised. -/
theorem typed_flag (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : FlagState n KemSK ProviderState P mldsa)
    (flagged : before.2.2 = true) :
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed setup codec route wire sign seed scalar
      candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer query).run before), result.2.2.2 = true := by
  intro result member
  rcases query with coin | command
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed, StateT.run, support_map,
      Set.mem_image] at member
    obtain ⟨found, _, rfl⟩ := member
    exact flagged
  · cases command with
    | build handle application =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.frontend,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.evaluateNative, StateT.run, Functor.map_map, support_map,
        Set.mem_image] at member
      obtain ⟨found, reached, rfl⟩ := member
      exact forall_mem_support_simulateQ_run_of_bad DICT (fun state => state.2.2 = true)
        (fun query state flagged result member => dictionary_flag setup codec route wire sign seed scalar candidate provider query state
          flagged result member) _ flagged found reached
    | _ =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed, StateT.run, support_map,
        Set.mem_image] at member
      obtain ⟨found, _, rfl⟩ := member
      exact flagged

end Flagged

#guard_full_output_values masked_build includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application, RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.resume_demand, target_hash, service_run]
#guard_full_output_values typed_masked includes [frontend_masked, masked_build]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.maskFlag' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.maskFlag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.observe_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.observe_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.target_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.target_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.service_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.service_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.masked_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.masked_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.frontend_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.frontend_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_flag
