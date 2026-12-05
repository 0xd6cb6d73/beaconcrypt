-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService

/-! Native eager demand and literal Server source service factor through the actual backend, World and common cache. The erased component journal is write-only for these native bodies; source state and samplers are retained exactly. This operational factorization supplies no table-independence or secrecy assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)

abbrev View (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState ×
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRO.QueryCache)

def restore (before : View n KemSK ProviderState) : Source n KemSK ProviderState :=
  (before.1, (before.2.1, { AdaptiveCtxDynamicKnownKeys.initialSource with cache := before.2.2 }))

omit primitive in
/-- Restoring only unused component bookkeeping preserves every native backend, World and cache coordinate. -/
theorem view_restore (before : View n KemSK ProviderState) : view (restore before) = before := rfl

noncomputable def demand (message : RegistrationNativeRelatedFamily.Message) :
    StateT (View n KemSK ProviderState) ProbComp (Option (RegistrationNativePairedChoice.Choice n)) := fun before =>
  (fun result => (result.1, view result.2)) <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.actualDemand setup codec route wire sign seed scalar candidate provider message).run (restore before)

omit primitive in
/-- The literal source eager material service never reads component histories; its complete native state/cache projection is exact. -/
theorem demand_source (message : RegistrationNativeRelatedFamily.Message) (before : Source n KemSK ProviderState) :
    (fun result => (result.1, view result.2)) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.actualDemand setup codec route wire sign seed scalar candidate provider message).run before =
      (demand setup codec route wire sign seed scalar candidate provider message).run (view before) := by
  simp only [demand, RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.actualDemand,
    StateT.run, Functor.map_map, view, restore]

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def service (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) :
    StateT ((PublicState P × Bool) × View n KemSK ProviderState) ProbComp
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := fun before => do
  let found ← (demand setup codec route wire sign seed scalar candidate provider message).run before.2
  match found.1 with
  | none => pure (.ok (.Err control), (before.1, found.2))
  | some selected =>
    (fun result => (result.1, ((result.2.1, before.1.2), (found.2.1, result.2.2)))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate
        RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects
        (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial selected)).run
          (before.1.1, found.2.2)

/-- Complete source demand/publication/install has exactly this native dictionary; only unused component history is omitted. -/
theorem service_source (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (localState : PublicState P × Bool) (before : Source n KemSK ProviderState) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.native setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer control initial message localState before =
      (service setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer control initial message).run (localState, view before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.native service
  have factored := demand_source setup codec route wire sign seed scalar candidate provider message before
  dsimp only [StateT.run] at factored ⊢
  rw [← factored]
  simp only [bind_map_left]
  apply bind_congr
  rintro ⟨selected, after⟩
  cases selected <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.view_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.view_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.service_source
