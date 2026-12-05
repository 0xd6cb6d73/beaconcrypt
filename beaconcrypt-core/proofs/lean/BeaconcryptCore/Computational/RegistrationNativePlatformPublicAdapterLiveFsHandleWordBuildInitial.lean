-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInitial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule
import BeaconcryptCore.Computational.RegistrationSeedErasure
/-! Server first-record preparation keeps the original KDF bookkeeping and public continuation fields. Fixed typed replies supply only the public template; the actual cell-derived material and opaque advanced kernel replace both secret payload fields before any source suffix executes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section BuildInitial
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Append the original record kind and its role-specific native KDF charge while retaining every unrelated coordinate. -/
noncomputable def recordKindH (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit :=
  nativeWorkH fun before =>
    let world := before.server.world.world
    let counters := if chargeKdf then
      { world.primitive.1 with
        native := Function.update world.primitive.1.native RawCtxMixedOwner.CallKind.kdf
          (world.primitive.1.native .kdf + 1) }
      else world.primitive.1
    pure ((), { before with server := { before.server with world :=
      { before.server.world with
        recordRequests := before.server.world.recordRequests ++ [kind]
        world := { world with primitive := (counters, world.primitive.2) } } } })

/-- Root lookup reads the actual private reference table without rendering a root or changing the source state. -/
noncomputable def referenceHandleH (reference : RegistrationNativeSecretWord.Key) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Handle := fun before =>
  pure (before.1.1.roots reference, before)

private def template64H : pqxdh.concrete.InitialRatchetKdfResponse :=
  RawCtxSelectedInitialConstructor.response64
    ((List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput) ++ (List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput))

private def template76H : RatchetKdfResponse :=
  RawCtxKdfRequestTable.fullResponse (List.Vector.replicate 76 0)

/-- The original typed resumes supply the public state, context, logical position and wire sequence; both secret payload fields come from the actual opaque birth. -/
def initialPendingH (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM KernelH × RatchetMaterial) :
    RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)) := do
  let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
    template64H template76H
  match result with
  | .Err control => pure (.Err control)
  | .Ok pending => do
      let kernel ← born.1
      pure (.Ok { RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project
        (fun _ => kernel) pending with material := born.2 })

/-- The actual first-record cell preparation records initial KDF then ratchet KDF with exactly the Server's one native charge. -/
noncomputable def serverScheduleH (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Spec KernelH)
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun request => do
  recordKindH .initialKdf false
  recordKindH .ratchetKdf true
  let rootHandle ← referenceHandleH request.1
  let born ← StateT.lift (prepareBirthH kdf false rootHandle)
  match born with
  | none => pure .div
  | some value => pure (initialPendingH request.2 value)

end BuildInitial
#guard_full_output_values initialPendingH includes [RegistrationSeedErasure.selected,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project]
#guard_full_output_values serverScheduleH includes [prepareBirthH, recordKindH, referenceHandleH]
#guard_full_output_values serverScheduleH excludes [renderNative, renderKernel]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.referenceHandleH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.referenceHandleH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialPendingH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialPendingH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH
