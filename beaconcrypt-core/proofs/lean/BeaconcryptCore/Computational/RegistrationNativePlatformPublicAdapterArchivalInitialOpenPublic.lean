-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference
/-! The actual post-KDF Beacon opening and commitment suffixes do not read their retained agreement root. The executable interface accepts the existing root-reference public completion and opaque chains, with a fixed unused root in its source template. Private source restoration alone receives Roots. These exact local equations do not assert independence of other retained fields or a reached uniform cut. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Beacon)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel (Pending kernel)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed outcome nativeCompleted)
open RegistrationRecordPrimitives (Spec)
variable {Send Receive : Type}

def native (roots : Roots) (ready : Beacon) : agreement.BeaconAgreement :=
  ⟨ready.candidate, ready.binding, ⟨roots ready.reference⟩, ready.applicationCiphertext⟩

def template (ready : Beacon) : agreement.BeaconAgreement :=
  ⟨ready.candidate, ready.binding, ⟨Std.Array.repeat 32#usize 0#u8⟩, ready.applicationCiphertext⟩

def program (ready : Beacon) (pending : Pending Send Receive) :
    OracleComp Spec (RustM (core.result.Result (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program (template ready) pending

/-- Every primitive request and final source admission is independent of the already consumed agreement root. -/
theorem program_root (roots : Roots) (ready : Beacon) (pending : Pending Send Receive) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program (native roots ready) pending =
      program ready pending := by
  rfl

/-- Private restoration recovers the entire actual opening program while the executable receives neither the root map nor chain interpretations. -/
theorem program_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (roots : Roots) (ready : Beacon) (pending : Pending Send Receive) :
    RegistrationBeaconRecordExecutor.program (.AeadRequested
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.native send receive (native roots ready) pending)) =
      outcome (nativeCompleted (kernel send receive)) <$> program ready pending := by
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program_source, program_root]

def commitment (ready : Beacon) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    OracleComp Spec (RustM (core.result.Result (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program (template ready) pending transcript

/-- Hash mismatch, missing hash and actual opening branches all omit the consumed agreement root. -/
theorem commitment_root (roots : Roots) (ready : Beacon) (pending : Pending Send Receive)
    (transcript : commitment.CommitmentTranscript) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program (native roots ready) pending transcript =
      commitment ready pending transcript := by
  rfl

/-- The full actual hash-before-opening source program reconstructs from the same root-free public completion and opaque chains. -/
theorem commitment_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (roots : Roots) (ready : Beacon) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    RegistrationBeaconRecordExecutor.program (.CommitmentRequested
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native send receive (native roots ready) pending transcript)) =
      outcome (nativeCompleted (kernel send receive)) <$> commitment ready pending transcript := by
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program_source, commitment_root]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.program_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.program_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment_source
