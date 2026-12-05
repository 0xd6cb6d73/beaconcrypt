-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordRootCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore
/-! The live Word state stores root references and direction-indexed chain handles. Its mathematical projection restores the full original native state, provider state and original root trace. No interpretation function is supplied to an executable callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)

abbrev ChainH := RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction ×
  RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle

def chainHandle (chain : ChainH) : Handle := CellService.ofLib chain.1 chain.2

abbrev KernelH := RefinedRatchet ChainH ChainH RatchetMaterial
abbrev WorldH (n : Nat) := RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.State n KernelH

def knownKernel (kernel : ConcreteRatchetKernel) : KernelH :=
  RawCtxChainInterpretation.mapChains
    (fun chain => (RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction.serverToBeacon,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.known chain))
    (fun chain => (RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction.serverToBeacon,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.known chain)) kernel.refined

noncomputable def renderKernel (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (kernel : KernelH) : ConcreteRatchetKernel :=
  ⟨RawCtxChainInterpretation.mapChains
    (fun chain => CellService.realize source (CellService.ofRoot source root) (chainHandle chain))
    (fun chain => CellService.realize source (CellService.ofRoot source root) (chainHandle chain)) kernel⟩

theorem render_knownKernel (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (kernel : ConcreteRatchetKernel) : renderKernel source root (knownKernel kernel) = kernel := by
  simp only [renderKernel, knownKernel, RawCtxChainInterpretation.mapChains, chainHandle,
    CellService.ofLib, CellService.realize]

/-- One direction of the existing single-lineage service, forwarded to the direction-indexed service. -/
def lineageCells (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) :
    QueryImpl RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.CellSpec
      (OracleComp (CellService.Spec + unifSpec))
  | .known address => (CellService.Spec + unifSpec).query (.inl (.known address))
  | .step index => (CellService.Spec + unifSpec).query (.inl (.step direction index))
  | .reveal index => (CellService.Spec + unifSpec).query (.inl (.reveal direction index))

/-- Kernel chains are known inputs or indexed lineages, so this operation has no root-handle branch. -/
noncomputable def chainStep (chain : ChainH) :
    OracleComp (CellService.Spec + unifSpec) (ChainH × RatchetMaterial) :=
  Prod.map (fun next => (chain.1, next)) id <$>
    simulateQ (lineageCells chain.1)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step chain.2)

structure EnvironmentH (n : Nat) where
  auxiliary : RegistrationServerRoleBackend.State
  requests : List RegistrationAgreementExecutor.Request
  recordRequests : List RegistrationWorldAgreement.RecordCall
  world : WorldH n
  signing : List RegistrationSigningShared.Receipt

noncomputable def renderEnvironment {n : Nat} (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : EnvironmentH n) : RegistrationServerRootCompiler.Local n :=
  ⟨before.auxiliary, before.requests, before.recordRequests,
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
      (renderKernel source root) before.world, before.signing)⟩

structure NativeH (n : Nat) (source : RegistrationNativeMldsa.Source) (P : Type) where
  server : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n)
  beacons : RegistrationNativeBeaconFrontend.State source
  parsedAccepts : Nat
  roots : RegistrationNativeSecretWord.Key → Handle
  platform : P

noncomputable def renderNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (before : NativeH n source P) :
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P) :=
  (⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore
      (fun key => (CellService.realize crypto (CellService.ofRoot crypto root) (before.roots key)).bytes)
      (renderEnvironment crypto root) before.server,
    before.beacons, before.parsedAccepts⟩, before.platform)

def maskWorldH {n : Nat} (before : WorldH n) : WorldH n :=
  { before with primitive := ({ before.primitive.1 with uniform := 0 }, before.primitive.2) }

def maskNativeH {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : NativeH n source P) : NativeH n source P :=
  { before with server := { before.server with world :=
      { before.server.world with world := maskWorldH before.server.world.world } } }

theorem maskNativeH_idempotent {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : NativeH n source P) : maskNativeH (maskNativeH before) = maskNativeH before := rfl

theorem render_maskNativeH {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (before : NativeH n source P) :
    renderNative crypto root (maskNativeH before) =
      (RegistrationNativeKemServerState.mask (renderNative crypto root before).1,
        (renderNative crypto root before).2) := rfl

structure WordReadH (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) where
  before : NativeH n source P × RegistrationNativeSecretWordKemProvider.State KemSK
  original : agreement.RootKdfRequest
  word : RegistrationNativeSecretWord.Word
  reply : Option Handle

abbrev WordStateH (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  NativeH n source P × (RegistrationNativeSecretWordKemProvider.State KemSK × List (WordReadH n source P KemSK))

noncomputable def renderRead {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (entry : WordReadH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) KemSK :=
  ⟨(renderNative crypto root entry.before.1, entry.before.2), entry.original, entry.word,
    match entry.reply with
    | none => .None
    | some handle => .Some (CellService.realize crypto (CellService.ofRoot crypto root) handle).bytes⟩

noncomputable def renderWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (before : WordStateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (renderNative crypto root before.1, (before.2.1, before.2.2.map (renderRead crypto root)))

abbrev StateH (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  WordStateH n source P KemSK × RootCacheH

noncomputable def projW {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (before : StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache :=
  (renderWord crypto root before.1, projectRootCache crypto root before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainHandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.knownKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.knownKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_knownKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_knownKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lineageCells' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lineageCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvironmentH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvironmentH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderEnvironment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderEnvironment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskWorldH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskWorldH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH_idempotent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_maskNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_maskNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WordReadH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WordReadH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WordStateH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WordStateH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projW

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projW includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootCache]
