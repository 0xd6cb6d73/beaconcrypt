-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Exact startup and registration-prefix decomposition of the source public client, preserving its original full ledger and source poststates before later ordinary sends. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup


open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom run_bind run_pure run_ordinary)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux (finishClient finishLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
local notation "Response" => PqxdhServerRegistrationPublication.Response

/-- The actual source prefix retains its Server construction and runs the same original public four-call client. -/
theorem created_run (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    createdOutcomes (n := n) sharedTag hmac bounds = (do
      let initialized ← RegistrationNativeExperiment.start (n := n) (taggedSetup sharedTag hmac) control ensureInit 0 0#u64
      match initialized with
      | none => pure none
      | some initial =>
        let result ← runFrom sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state ()
        pure (some (initial.created, result))) := by
  simp only [run_ordinary]
  rfl

/-- The actual Finish public program retains the complete incoming prefix ledger and original typed callback. -/
theorem finish_run (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : Created) (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (ledger : Ledger) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (finishClient edPin mlPin keyId) before previous = (do
      let prior ← runFrom sharedTag hmac created owned bounds ledger (prefixClient edPin mlPin keyId) before previous
      match prior.1.1.1 with
      | none => pure (((none, prior.1.1.2), prior.1.2), prior.2)
      | some response =>
        if response.serialized.length ≤ Usize.max then
          let after ← ((implementation sharedTag hmac created owned
            (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run prior.1.2).run prior.2
          pure (((RegistrationNativeRawAdapter.resultOption after.1.1, finishLedger prior.1.1.2 response after.1.1), after.1.2), after.2)
        else pure (((none, prior.1.1.2), prior.1.2), prior.2)) := by
  unfold runFrom
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.typed_client]
  simp only [simulateQ_bind, StateT.run_bind]
  apply bind_congr
  rintro ⟨⟨⟨response, prior⟩, native⟩, platform⟩
  cases response with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some response =>
    dsimp only
    split_ifs
    · simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, bind_pure_comp]
      rfl
    · simp only [simulateQ_pure, StateT.run_pure]

private theorem message_size : CborSizing.maxMessageSize ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  | inr bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]

/-- The actual decoded response internally satisfies the public slice conversion bound. -/
theorem response_fits {encoded : Pqxdh.Bytes} {packet : registration.ResponsePacket}
    (decoded : RegistrationNativeWire.readResponse wire encoded = some packet) : encoded.length ≤ Usize.max := by
  unfold RegistrationNativeWire.readResponse at decoded
  split_ifs at decoded with fits
  · exact fits.trans message_size

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.created_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.created_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.finish_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.response_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.response_fits
