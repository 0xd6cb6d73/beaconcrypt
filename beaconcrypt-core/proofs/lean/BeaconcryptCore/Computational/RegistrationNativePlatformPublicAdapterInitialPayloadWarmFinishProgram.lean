-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower

/-! The complete corrected Finish materialization has an exact native dictionary over the same backend, World and shared cache. Its source equality erases only unused operational component history and the previously named private record-request instrumentation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage (normalize)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (project world)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (localView restoreChoice)
variable {n : Nat} {ι KemSK ProviderState Reader Response Auxiliary : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table actualDemand)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (LocalResult)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View demand)

abbrev PrefixResult (mldsa : RegistrationNativeMldsa.Source) (Auxiliary : Type) :=
  (RustM (RegistrationBeaconReferenceCompiler.Preparation RegistrationBeaconReferenceRoot.Ready) × SelectedOwner mldsa) × EnvState Auxiliary

private theorem prefix_program {X : Type} (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding work) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ordinaryScalar) work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding]

noncomputable def prepared {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) :
    StateT (View n KemSK ProviderState) ProbComp (PrefixResult mldsa Auxiliary) :=
  simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native setup codec route wire sign seed scalar candidate provider key)
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation setup ordinaryScalar)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.compilePrefix
        (((RegistrationBeaconReferenceCompiler.finishPreparation setup mldsa packet).run current).run env)))

/-- Literal response authentication and reference preparation have the same full native/backend/World/cache outcome. -/
theorem prepared_source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) (before : Source n KemSK ProviderState) :
    Prod.map id view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared setup mldsa packet).run current).run env))).run before =
      (prepared setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet current env).run (view before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared prepared
  dsimp only [StateT.run]
  rw [prefix_program setup ordinaryScalar]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation_source setup codec route wire sign seed scalar candidate provider key
    ordinaryScalar _ before

private theorem prepared_image {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) (before : State n KemSK ProviderState)
    (result : PrefixResult mldsa Auxiliary × Source n KemSK ProviderState)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared setup mldsa packet).run current).run env))).run
        (embed (table selectedSlot key knownKeys nonces) before))) :
    ∃ after : State n KemSK ProviderState, result.2 = embed (table selectedSlot key knownKeys nonces) after := by
  obtain ⟨represented, _, same⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage.program
    setup codec route wire sign seed scalar candidate provider (table selectedSlot key knownKeys nonces) key _ before result supported
  exact ⟨represented.2, congrArg Prod.snd same⟩

noncomputable def continued {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) :
    StateT (View n KemSK ProviderState) ProbComp (LocalResult mldsa Auxiliary) := do
  let result ← prepared setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet current env
  RegistrationBeaconReferenceCompiler.Preparation.after (pure (localView (((.ok none : RustM (Option Pqxdh.Bytes)), result.1.2), result.2)))
    (fun prepared => RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.after setup codec route wire sign seed scalar candidate provider
      current result.1.2 prepared result.2) result.1.1

/-- Preparation and every subsequent failure, refusal or complete Finish branch compose on the same internally maintained source representation. -/
theorem continued_source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) (before : State n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((do let result ← RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared setup mldsa packet
                RegistrationBeaconReferenceCompiler.Preparation.after (pure (RustM.ok none : RustM (Option Pqxdh.Bytes)))
                  (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after setup.source wire.frameWrite selectedSlot knownKeys current)
                  result).run current).run env))).run
        (embed (table selectedSlot key knownKeys nonces) before) =
      (continued setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet current env).run
        (view (embed (table selectedSlot key knownKeys nonces) before)) := by
  unfold continued
  simp only [StateT.run_bind, simulateQ_bind, map_bind]
  rw [← prepared_source setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet current env
    (embed (table selectedSlot key knownKeys nonces) before), bind_map_left]
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨⟨⟨answer, nextOwner⟩, nextEnv⟩, afterSource⟩ reached
  obtain ⟨after, same⟩ := prepared_image setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet
    selectedSlot knownKeys nonces current env before (_,afterSource) reached
  dsimp only at same
  subst afterSource
  cases answer with
  | fail error =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.source setup codec route wire sign seed scalar candidate provider key
      ordinaryScalar selectedSlot knownKeys nonces current nextOwner (.fail error) nextEnv after
  | div =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.source setup codec route wire sign seed scalar candidate provider key
      ordinaryScalar selectedSlot knownKeys nonces current nextOwner .div nextEnv after
  | ok outcome => cases outcome with
    | rejected =>
      simp only [RegistrationBeaconReferenceCompiler.Preparation.after, StateT.run_pure, simulateQ_pure, map_pure, Prod.map_apply]
      rfl
    | finished ready =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.source setup codec route wire sign seed scalar candidate provider key
        ordinaryScalar selectedSlot knownKeys nonces current nextOwner (.ok ready) nextEnv after

noncomputable def native {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) :
    StateT (View n KemSK ProviderState) ProbComp (LocalResult mldsa Auxiliary) :=
  match current.phase with
  | .initSent pending _ => match pending.aborted_state with
    | .fail error => pure (localView (((.fail error : RustM (Option Pqxdh.Bytes)), current),env))
    | .div => pure (localView (((.div : RustM (Option Pqxdh.Bytes)),current),env))
    | .ok _ => continued setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet current env
  | _ => pure (localView (((.ok none : RustM (Option Pqxdh.Bytes)),current),env))

/-- The entire corrected Finish, including phase guards and all original authentication, root, opening and installation failures, has the same native source interpretation. -/
theorem source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (packet : Option registration.ResponsePacket)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (current : SelectedOwner mldsa) (env : EnvState Auxiliary) (before : State n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish setup wire selectedSlot knownKeys mldsa packet).run current).run env))).run
        (embed (table selectedSlot key knownKeys nonces) before) =
      (native setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet current env).run
        (view (embed (table selectedSlot key knownKeys nonces) before)) := by
  cases phase : current.phase with
  | fresh | freshWithCoins scalar | established completed | aborted aborted =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, native,
      StateT.run_bind, StateT.run_get, pure_bind, phase, StateT.run_pure, simulateQ_pure, map_pure]
    rfl
  | initSent pending oneTime =>
    cases aborted : pending.aborted_state with
    | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, native,
        StateT.run_bind, StateT.run_get, pure_bind, phase, aborted, StateT.run_pure, simulateQ_pure, map_pure]
      rfl
    | ok erased =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, native,
        StateT.run_bind, StateT.run_get, pure_bind, phase, aborted] using
        continued_source setup codec route wire sign seed scalar candidate provider key ordinaryScalar packet
          selectedSlot knownKeys nonces current env before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.prepared_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.prepared_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.continued_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.continued_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.source
