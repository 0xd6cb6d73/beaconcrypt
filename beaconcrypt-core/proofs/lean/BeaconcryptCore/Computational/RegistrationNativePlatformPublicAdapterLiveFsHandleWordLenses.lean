-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend
/-! Live Word state lenses keep the reached World, platform state and private provider coordinates when committing local frontend and Beacon state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section Lenses
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

abbrev EnvH := RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
abbrev HM := StateT (StateH n source P KemSK) (OracleComp (CellService.Spec + unifSpec))

def envPartH (before : EnvironmentH n) : EnvH :=
  ⟨before.auxiliary, before.requests, before.recordRequests, before.signing⟩

def withEnvH (before : EnvironmentH n) (after : EnvH) : EnvironmentH n :=
  { before with
    auxiliary := after.auxiliary
    requests := after.requests
    recordRequests := after.recordRequests
    signing := after.receipts }

theorem envPart_withEnvH (before : EnvironmentH n) (after : EnvH) :
    envPartH (withEnvH before after) = after := by cases after; rfl

theorem withEnvH_world (before : EnvironmentH n) (after : EnvH) :
    (withEnvH before after).world = before.world := rfl

def frontendPartH (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State :=
  ⟨before.control, before.pin, before.consumed, before.sessions, ()⟩

def withFrontendH
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n))
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n) :=
  ⟨after.control, after.pin, after.consumed, after.sessions, before.world⟩

theorem frontendPart_withFrontendH
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n))
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    frontendPartH (withFrontendH before after) = after := by cases after; rfl

noncomputable def nativeWorkH
    (work : StateT (NativeH n source P) (OracleComp (CellService.Spec + unifSpec)) Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := fun before =>
  (fun result => (result.1, ((result.2, before.1.2), before.2))) <$> work.run before.1.1

noncomputable def worldWorkH
    (work : StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)) Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value :=
  nativeWorkH fun before =>
    (fun result => (result.1, { before with server := { before.server with world := { before.server.world with world := result.2 } } })) <$> work.run before.server.world.world

noncomputable def platformWorkH (work : StateT P ProbComp Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value :=
  nativeWorkH fun before =>
    (fun result => (result.1, { before with platform := result.2 })) <$>
      simulateQ coins (work.run before.platform)

noncomputable def getNativeH : HM (n := n) (source := source) (P := P) (KemSK := KemSK) (NativeH n source P) :=
  nativeWorkH fun before => pure (maskNativeH before, maskNativeH before)

noncomputable def putNativeH (after : NativeH n source P) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit :=
  nativeWorkH fun _ => pure ((), maskNativeH after)

/-- Local Beacon fields are committed only after the body reaches its current World and platform state. -/
noncomputable def beaconWorkH
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := do
  let before ← getNativeH
  let result ← (work.run before.beacons).run (envPartH before.server.world)
  let current ← getNativeH
  putNativeH { current with
    beacons := result.1.2
    server := { current.server with world := withEnvH current.server.world result.2 } }
  pure result.1.1

/-- Root-free frontend commit preserves the environment reached by its service callbacks. -/
noncomputable def frontendWorkH
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := do
  let before ← getNativeH
  let result ← work.run (frontendPartH before.server)
  let current ← getNativeH
  putNativeH { current with server := withFrontendH current.server result.2 }
  pure result.1
end Lenses

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPart_withEnvH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPart_withEnvH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPartH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPartH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPart_withFrontendH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPart_withFrontendH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendWorkH
