-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution
/-! A concrete public initial-payload client uses only the publication's pins and the handles/bytes returned by actual source Create, Bundle and Accept. It then dispatches one equal-length nonempty challenge. No private object, packet, session or retained token is constructed by the client. This definition alone does not establish successful reachability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec Admissible)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard

def left : Slice U8 := (Std.Array.repeat 1#usize 1#u8).to_slice
def right : Slice U8 := (Std.Array.repeat 1#usize 2#u8).to_slice

/-- The public challenge alternatives have the exact admitted equal nonempty length. -/
theorem admissible : Admissible left right := by decide

noncomputable def client (publication : RegistrationNativeExperiment.Public) : OracleComp Spec Bool := do
  let created ← Spec.query (.inl (.inr (.create (array 32#usize publication.identity.ed25519).to_slice
    publication.mldsaPublic.to_slice publication.serverKeyId)))
  match created with
  | none => pure false
  | some owner =>
    let bundled ← Spec.query (.inl (.inr (.bundle owner)))
    match bundled with
    | none => pure false
    | some raw =>
      if fits : raw.length ≤ Usize.max then
        let accepted ← Spec.query (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits))))
        match accepted with
        | none => pure false
        | some session =>
          let _ ← Spec.query (.inr (.build session left right))
          pure true
      else pure false

noncomputable def profile (bit : Bool) : StateT Unit ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.commonProfile (n := 1)
    configuration objects ensureInit serverEd 0 0#u64 () bit client
    (fun _ outcome => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible
      crypto (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) outcome.2.2.2)

/-- The public client is interpreted by the literal initialized current source, preserving its full source log under the existing erasure. -/
theorem source (bit : Bool) :
    profile bit = RegistrationNativePlatformPublicAdapterInitialPayloadExecution.profile (n := 1)
      configuration 0 0#u64 () bit client
      (fun _ output => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible
        crypto (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterInitialPayloadLogErasure.eraseOutcome output).2.2.2) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.common_source
    configuration objects ensureInit serverEd 0 0#u64 () bit client _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.admissible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.source
