-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish
/-! Ideal step for the Beacon material stage, installation and abort continuations of the initial-payload left-or-right proof.

The Beacon continuations are not public queries of their own: they run inside one ordinary Finish query, after the Beacon has authenticated the registration response and the material demand has been answered. This module states their step facts in the closure stack of the flattened ideal family `LorIdealStepFrame.family`, where `LorIdealStepFinishLow.Observed observe work` says that the observed result of `work` and the projected closure state after it depend on the starting closure state only through `LorIdealStepFinishLow.lowProject` (which forgets every application byte of the random-replay history beyond its length and assigned-identifier prefix).

`installed_source` and `installed_step` treat the literal installation, refusal and abort continuation that follows the opening of the selected hidden record (`BeaconMaterialFrontend.installed` with the Beacon stage environment). Its observed law, through `IdealBeaconInstall.observe` (Rust-level reply bit, application-erased owner and environment), depends on the opened record only through the public corrected Finish result `publicFinish` and on the owner only through its application-erased view `IdealApplication.selected`; this holds both in the stage source evaluation and after lowering through the closure stack. It combines `IdealBeaconInstall.installed` with the exact stage law `IdealStageEvaluation.program_source`. `selected_step` is the same fact for the whole selected Beacon client stage (charges, raw opening of the selected record, installation, refusal and abort), from `IdealBeaconClient.source_law`; it generalises `LorIdealStepFinishLow.selected_observed` to two owners with the same application-erased view. `abort_step` covers the controller's abort continuation (refused demand, failed or refused preparation), which is observed exactly. `beacon_step` is the masked cross-form step of `LorMaskedProjection.masked_projection_cross` for every Finish query of the family, which is where all these continuations run; it is `LorIdealStepFinish.finish_query_step`, whose proof already discharges the Beacon branches through `LorIdealStepFinishLow.branch_observed`, `complete_observed` and `after_observed`.

All statements are exact equalities or equalities in distribution of the actual source executions. No cryptographic assumption, loss term, execution premise or challenge invariant is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow (Context lowProject low Observed)
open RegistrationNativePlatformPublicAdapterInitialPayloadReceiver (publicFinish)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-! ### The installation continuation of the selected hidden slot -/

/-- The literal installation, refusal and abort continuation of the selected hidden slot after its record opening, as a stage program. -/
noncomputable def install {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current : SelectedOwner source) (slot : Slot n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)
      ((RustM (Option Pqxdh.Bytes) × SelectedOwner source) × EnvState Auxiliary) :=
  ((RegistrationNativePlatformBeaconMaterialFrontend.installed RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment
    owner (fun _ => .hidden slot) result).run current).run env

private theorem install_safe {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current : SelectedOwner source)
    (slot : Slot n) (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    AllQueriesSatisfy (install owner current slot result env) RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed := by
  unfold install
  rw [← RegistrationNativePlatformBeaconMaterialFrontend.installed_run]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.environment_program_safe _

private theorem rest_safe {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current : SelectedOwner source) (slot : Slot n)
    (result : RustM (core.result.Result RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.CompletedPublic pqxdh.BeaconAborted))
    (env : EnvState Auxiliary) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest owner current slot result env)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed :=
  (isQueryBound_map_iff _ _ () _ _).mpr (install_safe owner
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current) slot
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.restore result) env)

private theorem install_rest {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current : SelectedOwner source)
    (slot : Slot n) (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe <$> install owner current slot result env =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest owner current slot (publicFinish result) env :=
  RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.installed _ owner current slot result env

private theorem rest_owner {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current current' : SelectedOwner source)
    (sameOwner : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current') (slot : Slot n)
    (result : RustM (core.result.Result RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.CompletedPublic pqxdh.BeaconAborted))
    (env : EnvState Auxiliary) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest owner current slot result env =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest owner current' slot result env := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest
  rw [sameOwner]

private theorem source_congr {A : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (allowed : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed)
    (before before' : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState n)
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project before =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project before') :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto) work).run before =
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto) work).run before' := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.program_source decode crypto work allowed before,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.program_source decode crypto work allowed before', same]

private theorem install_normal {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (owner current : SelectedOwner source) (slot : Slot n) (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState n) :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto)
        (install owner current slot result env)).run before =
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto)
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.rest owner current slot (publicFinish result) env)).run before := by
  rw [← install_rest, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- In the stage source evaluation, the installation, refusal and abort continuation of the selected hidden slot has an observed law that depends on the opened record only through the public corrected Finish result, on the owner only through its application-erased view, and on the World, reduction and receive state only through the ideal projection. -/
theorem installed_source {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (owner current current' : SelectedOwner source)
    (sameOwner : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current') (slot : Slot n)
    (result result' : RustM RegistrationBeaconRecordExecutor.Result) (samePublic : publicFinish result = publicFinish result')
    (env : EnvState Auxiliary) (before before' : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState n)
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project before =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project before') :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto)
        (install owner current slot result env)).run before =
      Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
          RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode crypto)
          (install owner current' slot result' env)).run before' := by
  rw [install_normal, install_normal, samePublic, rest_owner owner current current' sameOwner]
  exact source_congr decode crypto _ (rest_safe owner current' slot (publicFinish result') env) before before' same

private theorem reshape {Y Z : Type} (observe : Y → Z)
    (outer : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) (tracker : Tracker n)
    (run : ProbComp (Y × RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState n)) :
    Prod.map observe (lowProject (KemSK := KemSK) (ProviderState := ProviderState)) <$>
        ((fun result => (result.1, (((outer, result.2.1), tracker), result.2.2))) <$> run) =
      (fun result => (result.1, (((outer, result.2.1), tracker), result.2.2))) <$>
        (Prod.map observe RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$> run) := by
  simp only [Functor.map_map]
  rfl

section Closure
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder)

local notation "LOW" => low setup codec route wire sign seed scalar candidate provider nonces decode

/-- Lowered through the closure stack of the ideal family, the installation, refusal and abort continuation of the selected hidden slot has an observed law that depends on the opened record only through the public corrected Finish result, on the owner only through its application-erased view, and on the closure state only through `lowProject`. -/
theorem installed_step {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current current' : SelectedOwner source)
    (sameOwner : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current') (slot : Slot n)
    (result result' : RustM RegistrationBeaconRecordExecutor.Result) (samePublic : publicFinish result = publicFinish result')
    (env : EnvState Auxiliary) (state state' : Context n KemSK ProviderState) (same : lowProject state = lowProject state') :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe lowProject <$>
        LOW (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK))
          (install owner current slot result env)) state =
      Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe lowProject <$>
        LOW (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK))
          (install owner current' slot result' env)) state' := by
  obtain ⟨⟨closeState, tracker⟩, known, history⟩ := state
  obtain ⟨⟨closeState', tracker'⟩, known', history'⟩ := state'
  simp only [lowProject, Prod.map, Prod.mk.injEq, id_eq] at same
  obtain ⟨⟨sameClose, sameTracker⟩, sameKnown, sameHistory⟩ := same
  subst sameClose sameTracker sameKnown
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_low,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_low, reshape, reshape,
    installed_source decode setup.source.crypto owner current current' sameOwner slot result result' samePublic env
      (closeState.2, (known, history)) (closeState.2, (known, history'))
      (by simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project, sameHistory])]

private theorem compile_congr {A : Type} (work work' : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (equal : work = work') (allowed : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed)
    (allowed' : AllQueriesSatisfy work' RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile work allowed =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile work' allowed' := by
  subst equal
  rfl

private theorem public_owner {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current current' : SelectedOwner source)
    (sameOwner : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current')
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.publicProgram owner current ready reference env =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.publicProgram owner current' ready reference env := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.publicProgram
  apply bind_congr
  intro opened
  exact compile_congr _ _ (rest_owner owner current current' sameOwner _ _ _) _ _

/-- The selected Beacon client stage (charges, raw opening of the selected record, installation, refusal and abort), lowered through the closure stack, has an observed law that depends on the owner only through its application-erased view and on the closure state only through `lowProject`. -/
theorem selected_step {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current current' : SelectedOwner source)
    (sameOwner : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected current')
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary)
    (state state' : Context n KemSK ProviderState) (same : lowProject state = lowProject state') :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe lowProject <$>
        LOW (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK))
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env)) state =
      Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe lowProject <$>
        LOW (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK))
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current').run env)) state' := by
  obtain ⟨⟨closeState, tracker⟩, known, history⟩ := state
  obtain ⟨⟨closeState', tracker'⟩, known', history'⟩ := state'
  simp only [lowProject, Prod.map, Prod.mk.injEq, id_eq] at same
  obtain ⟨⟨sameClose, sameTracker⟩, sameKnown, sameHistory⟩ := same
  subst sameClose sameTracker sameKnown
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_low,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_low, reshape, reshape,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.source_law,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.source_law,
    public_owner owner current current' sameOwner ready reference env]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project, sameHistory]

/-- The controller's abort continuation (refused material demand, failed or refused preparation) is observed through every observation. -/
theorem abort_step (ownerScalar : Option PqxdhJointGapDh.ScalarBytes) {Auxiliary X Y : Type} {source : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner source) (env : EnvState Auxiliary) (value : X)
    (observe : (X × SelectedOwner source) × EnvState Auxiliary → Y) :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode observe
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar)
        ((((RegistrationNativePlatformBeaconMaterialFrontend.abort
          (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) owner *>
            (pure value : RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary
              (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK)) X)).run current).run env))) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embedded_observed setup codec route wire sign seed scalar candidate
    provider nonces decode ownerScalar observe _
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.abort_safe owner current env value)

end Closure

/-! ### The family-level step -/

section Family
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)

local notation "FAMILY" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode

/-- The masked cross-form step of `LorMaskedProjection.masked_projection_cross` for every Finish query of the ideal family, the public query inside which the Beacon material stage, installation, refusal and abort continuations run: under any two bits and from any two states with the same projection, the masked projected one-query laws are equal. -/
theorem beacon_step (s : Slot n) (bit bit' : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (finish : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.FinishQuery query)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state') :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$> (FAMILY bit query).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$> (FAMILY bit' query).run state' :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_query_step setup checks codec route wire source sign seed scalar
    candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    writer selectedSlot knownKeys placeholder serverKeyId bounds decode s bit bit' query finish state state' same

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.installed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.installed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.installed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.installed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.selected_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.selected_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.abort_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.abort_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.beacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBeacon.beacon_step
