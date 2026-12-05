-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
/-! Live views and reads use opaque root and directional chain handles. Policy is checked before the cell query, public owners are mapped to physical owners, and the original native uniform-counter mask stays at request boundaries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
/-! Concrete view/read callbacks. Both Get-like requests apply the original uniform-counter mask before answering. Public owner indices are mapped through worldOwner, and protected reads remain literal cell queries. -/
section ViewRead
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

noncomputable def kernelH (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (before : NativeH n source P) : Option KernelH :=
  match owner with
  | .serverPeer identifier => before.server.world.world.server.bind fun server =>
      (server.records.server.peers identifier).map (·.kernel)
  | .beacon index => (before.beacons[index]?).bind fun beacon =>
      match before.server.world.world.owners[beacon.worldOwner]? with
      | some (.established _ current) => some current
      | _ => none

noncomputable def viewH (before : NativeH n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Handle :=
  ⟨before.parsedAccepts,
    fun scope => (kernelH
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) before).map
        (fun current => current.control.send_sequence.val),
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.beacons,
    fun handle => (before.server.sessions[handle]?).join.map fun ready => before.roots ready.reference⟩

noncomputable def kemOfH (before : NativeH n source P) (index : Nat) : Option Nat :=
  (before.beacons[index]?).bind fun owner =>
    if RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner then some owner.kemHandle else none

noncomputable def policyH {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (before : NativeH n source P) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Bool
  | .beacon index .kem => decide (index = target.2.val) &&
      (before.beacons[index]?).any RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive
  | .tokenRoot handle | .tokenInput handle =>
      RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        transcript handle target.1.val && (before.server.sessions[handle]?).join.isSome
  | _ => false

noncomputable def emitHandleH (handle : Handle) :
    OracleComp (CellService.Spec + unifSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :=
  match handle with
  | .known chain => pure (.value (some (.chain chain)))
  | .root => do
      let reply ← (CellService.Spec + unifSpec).query (.inl .revealRoot)
      match reply with
      | .stopped => pure .stopped
      | .value root => pure (.value (some (.chain (RawCtxFreshChainCut.concreteChain root))))
  | .lineage direction index => do
      let reply ← (CellService.Spec + unifSpec).query (.inl (.reveal direction index))
      match reply with
      | .stopped => pure .stopped
      | .value chain => pure (.value (some (.chain (RawCtxFreshChainCut.concreteChain chain))))

noncomputable def skippedH (current : KernelH) (sequence : U64) : core.option.Option RatchetMaterial :=
  (refined_receive_key_total current sequence).choose

noncomputable def readAfterPolicyH {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : NativeH n source P) :
    OracleComp (CellService.Spec + unifSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :=
  if policyH target transcript before request then pure .policy else
  match request with
  | .identity .server => pure (.value (some (.identity created.seed)))
  | .mldsa .server => pure (.value (some (.mldsa credential.secret)))
  | .identity (.beacon index) => pure (.value ((before.beacons[index]?).map fun owner => .identity owner.identitySeed))
  | .mldsa (.beacon _) => pure (.value none)
  | .beacon index .kem => pure (.kem (kemOfH before index))
  | .beacon index field => pure (.value ((before.beacons[index]?).bind fun owner =>
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
        (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool KemSK) field owner))
  | .tokenRoot handle => match (before.server.sessions[handle]?).join with
      | none => pure (.value none)
      | some ready => emitHandleH (before.roots ready.reference)
  | .tokenInput handle => pure (.value ((before.server.sessions[handle]?).join.map fun ready =>
      .rootInput ready.agreement.pending.root_key_input))
  | .sendChain owner => match kernelH owner before with
      | none => pure (.value none)
      | some current => emitHandleH (chainHandle current.send_chain)
  | .receiveChain owner => match kernelH owner before with
      | none => pure (.value none)
      | some current => emitHandleH (chainHandle current.receive_chain)
  | .skipped owner sequence => pure (.value ((kernelH owner before).bind fun current =>
      match skippedH current sequence with
      | .None => none
      | .Some material => some (.material material)))

noncomputable def viewQueryH :
    StateT (WordStateH n source P KemSK × RootCacheH) (OracleComp (CellService.Spec + unifSpec))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View Handle) := fun before =>
  let current := maskNativeH before.1.1
  pure (viewH current, ((current, before.1.2), before.2))

noncomputable def readQueryH {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    StateT (WordStateH n source P KemSK × RootCacheH) (OracleComp (CellService.Spec + unifSpec))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) := fun before => do
  let current := maskNativeH before.1.1
  let reply ← readAfterPolicyH created credential target transcript request current
  pure (reply, ((current, before.1.2), before.2))
end ViewRead

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemOfH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemOfH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.policyH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.policyH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.emitHandleH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.emitHandleH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.skippedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.skippedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readAfterPolicyH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewQueryH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewQueryH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH
