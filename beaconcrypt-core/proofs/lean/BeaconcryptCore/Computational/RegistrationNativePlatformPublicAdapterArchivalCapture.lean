-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAcceptObserver

/-! A classical archival projection of the actual current source observations. The archive contains only Ed identity seeds and DH scalars. It deliberately omits current ML signing credentials, KEM secrets, DH outputs, roots, chains, skipped keys, application data and caller RNG. The existing source operation log already captures actual returned objects and the actual accept-generator observation before later callbacks can erase them. Repeated boundary snapshots may repeat an earlier scalar; this projection asserts neither exact legacy reveal equivalence nor a confidentiality bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects)
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (BeaconField Secret beaconSecret)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}

inductive Address where
  | serverIdentity
  | beaconIdentity (owner : Nat)
  | beaconPrekey (owner : Nat)
  | beaconOneTime (owner : Nat)
  | serverEphemeral
  deriving DecidableEq

inductive ClassicalSecret where
  | identity (value : PqxdhJointIdentity.IdentitySeed)
  | dh (value : PqxdhJointGapDh.ScalarBytes)
  deriving DecidableEq

abbrev Entry := Address × ClassicalSecret
abbrev Archive := List Entry
abbrev Reveal := Finset Entry

/-- The post client sees neither boundary timing, ordering nor repeated copies of an earlier value. The full boundary history stays private. -/
def disclose (archive : Archive) : Reveal := archive.toFinset

omit material platform ed in
theorem disclose_append (first second : Archive) :
    disclose (first ++ second) = disclose first ∪ disclose second := by
  simp only [disclose, List.toFinset_append]

omit material platform ed in
theorem disclose_repeat (archive : Archive) : disclose (archive ++ archive) = disclose archive := by
  simp only [disclose, List.toFinset_append, Finset.union_self]

def scalar (address : Address) : Option (Secret source KemSK) → Archive
  | some (.dh value) => [(address, .dh value)]
  | _ => []

noncomputable def beaconFields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (owner : Nat) (value : beaconcrypt_public_wrapper.beacon.Beacon) : Archive :=
  [(.beaconIdentity owner, .identity (view.edSecret value.identity_key.secret_key))] ++
    scalar (.beaconPrekey owner) (beaconSecret view .prekey value.state) ++
    scalar (.beaconOneTime owner) (beaconSecret view .oneTime value.state)

noncomputable def fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (objects : Objects R) : Archive :=
  [(.serverIdentity, .identity (view.edSecret (platform.arcView objects.server.identity).identity_key.secret_key))] ++
    (List.range objects.nextOwner).flatMap (fun owner =>
      match objects.beacons owner with
      | none => []
      | some value => beaconFields view owner value)

/-- This is the existing actual-generator observation, not a read from a KEM pool or an inferred scalar. -/
def ephemeral (backend : RegistrationNativePlatformSdkReification.Backend n KemSK) : Archive :=
  match backend.auxiliary.ephemeral with
  | none => []
  | some value => [(.serverEphemeral, .dh value)]

noncomputable def event (view : AdapterPublicWrapperState.MaterialView source KemSK) :
    Event n KemSK R P → Archive
  | .opened _ before => fields view (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)
  | .closed _ (.ok (_, objects)) after => fields view objects ++ ephemeral after.1
  | .closed _ (.fail _) after | .closed _ .div after => ephemeral after.1
  | .stage _ => []

noncomputable def capture (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (log : Log n KemSK R P) : Archive := log.flatMap (event view)

/-- Every earlier captured boundary survives an arbitrary later source-log suffix. -/
theorem capture_append (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (before after : Log n KemSK R P) :
    capture view (before ++ after) = capture view before ++ capture view after := by
  simp only [capture, List.flatMap_append]

/-- A later nonnormal callback still contributes its actual reached generator observation. -/
theorem failure_capture (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (after : RegistrationNativePlatformSdkReification.Backend n KemSK × P) (error : Error) :
    event view (.closed query (.fail error) after : Event n KemSK R P) = ephemeral after.1 ∧
    event view (.closed query .div after : Event n KemSK R P) = ephemeral after.1 := ⟨rfl, rfl⟩

omit platform in
/-- The archived scalar is exactly the private view of the key pair returned by the actual generator. -/
theorem generated_scalar (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK)
    (pair : beaconcrypt_crypto.crypto_kx.KeyPair) (rng : R) :
    ephemeral (RegistrationNativePlatformPublicAdapterAcceptObserver.generated view before (.ok (.Ok pair, rng))) =
      [(.serverEphemeral, .dh (view.kxSecret pair.secret_key))] := rfl

/-- The archive adds observation data without changing any canonical source result or physical terminal state. -/
noncomputable def annotate {A : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) :=
  (result, capture view result.2.2.2)

/-- Startup identities are present even when the client makes no callback. Final live source fields are included only from the actual normal result. -/
noncomputable def complete {A : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (initial : Objects R) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) : Archive :=
  fields view initial ++ capture view result.2.2.2 ++
    (match result.1 with
    | .ok (_, objects) => fields view objects
    | .fail _ | .div => [])

noncomputable def completeAnnotate {A : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (initial : Objects R) (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) :=
  (result, complete view initial result)

omit platform in
/-- Per-owner capture has one identity seed and at most two retained DH scalars. This counts copied secret values, not execution time. -/
theorem beaconFields_length (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (owner : Nat) (value : beaconcrypt_public_wrapper.beacon.Beacon) :
    (beaconFields view owner value).length ≤ 3 := by
  cases state : value.state <;> simp [beaconFields, scalar, beaconSecret, state]

/-- Boundary enumeration copies at most three values per created owner and one Server identity. -/
theorem fields_length (view : AdapterPublicWrapperState.MaterialView source KemSK) (objects : Objects R) :
    (fields view objects).length ≤ 1 + 3 * objects.nextOwner := by
  have count (indices : List Nat) :
      (indices.flatMap (fun owner => match objects.beacons owner with
        | none => [] | some value => beaconFields view owner value)).length ≤ 3 * indices.length := by
    induction indices with
    | nil => simp
    | cons owner rest ih =>
      cases found : objects.beacons owner with
      | none =>
        simp only [List.flatMap_cons, found, List.nil_append, List.length_cons]
        omega
      | some value =>
        have bounded := beaconFields_length view owner value
        simp only [List.flatMap_cons, found, List.length_append, List.length_cons]
        omega
  have bounded := count (List.range objects.nextOwner)
  simp only [List.length_range] at bounded
  simp only [fields, List.length_append, List.length_cons, List.length_nil]
  omega

theorem annotate_erase {A : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P A) :
    (annotate view result).1 = result := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.capture_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.capture_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.failure_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.failure_capture

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.generated_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.generated_scalar

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.annotate_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.annotate_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.beaconFields_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.beaconFields_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.fields_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.fields_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_repeat
