-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! The entire corrected warm Finish is restored to its original owner/environment/platform wrapper. The observer explicitly clears only the private fine record-request journal; every protocol, receipt, application, platform, stop and shared-cache field is retained. The incoming local state remains literal and is not silently normalized. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish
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
variable {P E : Type}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (LocalResult localView)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View)

/-- Clear only the write-only fine record-request journal in the local frontend. -/
def cleanLocal {mldsa : RegistrationNativeMldsa.Source}
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P :=
  (({before.1.1 with environment := RegistrationBeaconReferenceNativeRecord.erase before.1.1.environment},before.1.2),before.2)

def project {mldsa : RegistrationNativeMldsa.Source}
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.ActualState n KemSK ProviderState P mldsa) :
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa :=
  (cleanLocal before.1,view before.2)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

def install {mldsa : RegistrationNativeMldsa.Source} (index : Nat)
    (owner : RegistrationNativePublicOwners.Owner mldsa)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (result : LocalResult mldsa RegistrationServerRoleBackend.State × View n KemSK ProviderState) :=
  let updated := {before.1.1 with
    beacons := before.1.1.beacons.set index {owner with view := result.1.1.2}
    environment := result.1.2}
  (result.1.1.1,(((updated,before.1.2),before.2),result.2))

noncomputable def native (mldsa : RegistrationNativeMldsa.Source) (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) ProbComp
      (RustM (Option Pqxdh.Bytes)) := fun before =>
  match before.1.1.1.beacons[index]? with
  | none => pure (.ok none,(cleanLocal before.1,before.2))
  | some owner => install index owner before.1 <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.native setup codec route wire sign seed scalar candidate provider key
        owner.scalar packet owner.view before.1.1.1.environment).run before.2

/-- Actual frontend Finish restores the same returned owner, full environment and application result beside unchanged platform/stop fields; only the named private journal is projected. -/
theorem source (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (mldsa : RegistrationNativeMldsa.Source) (index : Nat) (packet : Option registration.ResponsePacket)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire mldsa selectedSlot knownKeys index packet)).run
        (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (native setup codec route wire sign seed scalar candidate provider key mldsa index packet).run
        (localState,view (embed (table selectedSlot key knownKeys nonces) before)) := by
  cases found : localState.1.1.beacons[index]? with
  | none =>
    simp only [native, evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish,
      StateT.run, found, simulateQ_pure]
    rfl
  | some owner =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.source setup codec route wire sign seed scalar candidate provider key
      owner.scalar packet selectedSlot knownKeys nonces owner.view localState.1.1.environment before
    have observed := congrArg (Functor.map (install index owner localState)) actual
    simpa only [native, install, project, cleanLocal, evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish,
      found, StateT.run, map_apply, simulateQ_map, Functor.map_map, localView,
      RegistrationBeaconReferenceNativeRecord.erase, Prod.map, id_eq] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.source
