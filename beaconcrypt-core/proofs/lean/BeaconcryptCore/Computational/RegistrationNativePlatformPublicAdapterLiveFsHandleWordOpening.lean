-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordOpeningPayload
/-! The first Beacon opening retains the actual initial request and frame-admission gates before any ratchet or cell work. A root-free public template supplies only phase metadata; the reached commitment suffix receives the actual opaque chains, material and rebuilt transcript. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section Opening
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}

/-- Every Rust failure and divergence keeps its literal result through the opening controller. -/
noncomputable def continueOpenH (action : RustM A)
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH :=
  match action with
  | .ok value => next value
  | .fail error => pure (.fail error)
  | .div => pure .div

/-- An actual negative candidate result remains negative before any later callback is reached. -/
noncomputable def continueOpenResultH (action : RustM (core.result.Result A pqxdh.BeaconAborted))
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH :=
  match action with
  | .ok (.Ok value) => next value
  | .ok (.Err aborted) => pure (.ok (.Err aborted))
  | .fail error => pure (.fail error)
  | .div => pure .div

/-- The reached first-receive commitment uses the actual cell material and distinct old/next opaque addresses before hash and opening. -/
noncomputable def openingCellH (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (committed : registration.BeaconRecordCommitment) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH := do
  let rootHandle ← beaconBaseH (liftObservedH (referenceHandleH ready.reference))
  match initialChainsH setup.source rootHandle with
  | none => pure .div
  | some (first, second) =>
      let born ← beaconBaseH (liftObservedH (StateT.lift (prepareBirthH setup.source true rootHandle)))
      match born with
      | none => pure .div
      | some (kernel, material) => continueOpenH kernel fun advanced => do
          let pending := firstOpeningPendingH committed first second advanced material
          continueOpenH (openingTranscriptH pending material) fun transcript =>
            simulateQ (beaconRecordsH setup wire)
              (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript)

/-- Only the admitted source first-receive KDF phase reaches its ratchet marker and opaque cell step. -/
noncomputable def openingKdfH (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (pending : registration.BeaconRecordKdf) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH :=
  continueOpenH pending.request fun request => do
    let reply ← beaconRecordsH setup wire (.ratchetKdf request)
    continueOpenResultH (pending.resume reply) fun phase =>
      match phase with
      | .CommitmentRequested committed => openingCellH setup wire ready committed
      | .KdfRequested _ | .AeadRequested _ => pure (openingRejectedH ready)

/-- Literal initial request/resume and malformed-frame rejection occur before the ratchet marker and cell work. -/
noncomputable def openingInitialH (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH :=
  continueOpenH (registration.begin_beacon_completion
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)) fun initial =>
    continueOpenH initial.request fun request => do
      let reply ← beaconRecordsH setup wire (.initialKdf request)
      continueOpenResultH (initial.resume reply) fun phase =>
        match phase with
        | .KdfRequested pending => openingKdfH setup wire ready pending
        | .CommitmentRequested _ | .AeadRequested _ => pure (openingRejectedH ready)

end Opening
#guard_full_output_values openingInitialH includes [registration.begin_beacon_completion, beaconRecordsH]
#guard_full_output_values openingCellH includes [prepareBirthH, firstOpeningPendingH, openingTranscriptH,
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment]
#guard_full_output_values openingInitialH excludes [primitiveH, serverScheduleH, renderKernel, renderNative]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenResultH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenResultH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingCellH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingCellH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingKdfH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingKdfH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingInitialH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingInitialH
