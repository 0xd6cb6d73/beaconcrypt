-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld
/-! The original World effects run over opaque installed kernels. Typed cell-derived installation retains the original admission and administrative accounting. Legacy hidden slots keep their original seed cache and used markers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
/-! Literal World effects over opaque installed kernels. Legacy hidden slots retain the original independently sampled byte seed cache and used markers; cell-root installations use the separate typed known-kernel callbacks. -/
section WorldEffects
open PqxdhRecordLiftInterface
variable {n : Nat}

noncomputable def sampledH {Value : Type} (work : ProbComp Value) :
    StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)) Value := fun before => do
  let result ← simulateQ coins ((simulateQ PqxdhRecordLiftWorld.countCoin work).run before.primitive.1.uniform)
  pure (result.1, { before with
    primitive := ({ before.primitive.1 with uniform := result.2 }, before.primitive.2) })

def unusedH (before : WorldH n) (role : Role) : KernelRef n → Bool
  | .known _ => true
  | .hidden slot => !(before.used slot role)

def markUsedH (before : WorldH n) (role : Role) : KernelRef n → WorldH n
  | .known _ => before
  | .hidden slot => { before with
      used := Function.update before.used slot (Function.update (before.used slot) role true) }

noncomputable def resolveH (role : Role) : KernelRef n →
    StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)) KernelH
  | .known current => pure (knownKernel current)
  | .hidden slot => fun before => do
      let result ← (sampledH ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds)).run before
      pure (knownKernel (PqxdhRecordLiftWorld.kernel role result.1.1), { result.2 with seeds := result.1.2 })

noncomputable def installServerRefH (keyId : U64) (binding : PeerBinding) (ref : KernelRef n) :
    StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)) Bool := fun before =>
  match before.server with
  | none => pure (false, before)
  | some server =>
      if (server.records.server.peers keyId).isNone && unusedH before .server ref then do
        let resolved ← (resolveH .server ref).run before
        let current := markUsedH resolved.2 .server ref
        let peers := Function.update server.records.server.peers keyId
          (some ⟨binding.identity, resolved.1, binding.associatedArray server.records.server.identity⟩)
        pure (true, { current with
          server := some { server with
            records := { server.records with server := { server.records.server with peers := peers } } } })
      else pure (false, before)

def beaconReadyH (before : WorldH n) (owner : Nat) : Bool :=
  match before.owners[owner]? with
  | some (.inactive .initSent) => true
  | _ => false

noncomputable def installBeaconRefH (owner : Nat) (shell : BeaconShell) (ref : KernelRef n) :
    StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)) Bool := fun before =>
  if beaconReadyH before owner && unusedH before .beacon ref then do
    let resolved ← (resolveH .beacon ref).run before
    let current := markUsedH resolved.2 .beacon ref
    pure (true, { current with owners := current.owners.set owner (.established shell resolved.1) })
  else pure (false, before)

noncomputable def capabilityH : QueryImpl (CapabilitySpec n)
    (StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)))
  | .peerPresent keyId => fun before => pure
      ((before.server.bind fun server => server.records.server.peers keyId).isSome, before)
  | .ownerPresent owner => fun before => pure ((before.owners[owner]?).isSome, before)
  | .appendOwner _ _ phase => fun before => pure
      (before.owners.length, { before with owners := before.owners ++ [.inactive phase] })
  | .advanceOwner owner phase => fun before =>
      match before.owners[owner]? with
      | some (.inactive previous) =>
          if PqxdhRecordLiftWorld.LegalAdvance previous phase then
            pure (true, { before with owners := before.owners.set owner (.inactive phase) })
          else pure (false, before)
      | _ => pure (false, before)
  | .installServer keyId binding ref => installServerRefH keyId binding ref
  | .installBeacon owner shell ref => installBeaconRefH owner shell ref
  | .hash bytes => fun before => do
      let result ← (sampledH ((CtxRomAuth.ctxRandomOracle ((), bytes)).run before.primitive.2)).run before
      pure (result.1.1, { result.2 with primitive := (result.2.primitive.1, result.1.2) })

def chargeKindH (kind : EffectKind) (before : WorldH n) : WorldH n :=
  let charged := Function.update before.primitive.1.effects kind (before.primitive.1.effects kind + 1)
  { before with primitive := ({ before.primitive.1 with effects := charged }, before.primitive.2) }

noncomputable def effectsH : QueryImpl (EnvEffects n)
    (StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec))) := fun query before =>
  match query with
  | .inl coin => (sampledH (unifSpec.query coin : ProbComp _)).run
      (chargeKindH (effectKind query) before)
  | .inr request => (capabilityH request).run (chargeKindH (effectKind query) before)

/-- Cell-derived known kernels keep the same vacant-peer check and touch no legacy seed or used-slot coordinate. -/
def installServerKernelH (keyId : U64) (binding : PeerBinding) (kernel : KernelH) (before : WorldH n) :
    Bool × WorldH n :=
  let current := chargeKindH .administrative before
  match current.server with
  | none => (false, current)
  | some server =>
      if (server.records.server.peers keyId).isNone then
        let peers := Function.update server.records.server.peers keyId
          (some ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩)
        (true, { current with
          server := some { server with
            records := { server.records with server := { server.records.server with peers := peers } } } })
      else (false, current)

/-- Typed cell-derived Beacon installation keeps the original initSent guard, shell and prior raw-attempt counter. -/
def installBeaconKernelH (owner : Nat) (shell : BeaconShell) (kernel : KernelH) (before : WorldH n) :
    Bool × WorldH n :=
  let current := chargeKindH .administrative before
  if beaconReadyH current owner then
    (true, { current with owners := current.owners.set owner (.established shell kernel) })
  else (false, current)
end WorldEffects

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.unusedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.unusedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerRefH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerRefH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconRefH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconRefH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerKernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerKernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconKernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconKernelH
