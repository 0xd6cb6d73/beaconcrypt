-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterPinArrays
/-! Two operational facts for the registration prefix of the record reachability fixture. First, the honest public four-call registration client (Create with the published pins, Bundle, Accept of the returned bytes, Build with the source default one-byte application) is an ordinary public-adapter client, and its ledger-free raw typed parser tree is exactly the control's typed Create/Bundle/Accept/Build program, with the Build reply seen through the original raw adapter projection. Second, every supported actual native startup of the tagged control (the experiment's own startup sampler, not a supplied state) has the empty owner and replay tables, the initial counter, the matching ML pin and an empty Server peer store that the typed Build success proof needs; this is derived from the literal caller-RNG constructor through its exact native marginal. Nothing here is a freshness, secrecy or positivity claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeRawAdapter (TypedSpec resultOption responseOption)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore)

private theorem message_size : CborSizing.maxMessageSize ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  | inr bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]

private theorem one_fits : ([0xff] : Pqxdh.Bytes).length ≤ Usize.max :=
  (by decide : ([0xff] : Pqxdh.Bytes).length ≤ CborSizing.maxMessageSize).trans message_size

/-- The source default Build application: the single byte 0xff that Build uses when the client supplies no payload. -/
def payload : Slice U8 :=
  ⟨([0xff] : Pqxdh.Bytes).map ProtocolComposition.concreteByte, by simpa only [List.length_map] using one_fits⟩

/-- The default application has length one, as the typed Build success proof requires. -/
theorem payload_length : payload.val.length = 1 := rfl

private theorem application_default : RegistrationNativeRawAdapter.application none = some payload := by
  unfold RegistrationNativeRawAdapter.application
  simp only [Option.getD_none]
  rw [dite_eq_left one_fits]
  rfl

private theorem ml_pin (bytes : Std.Array U8 1952#usize) :
    RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice bytes.to_slice) = some bytes := by
  unfold RegistrationNativeWire.parseMldsaPin
  have width : (TranscriptAuthParts.absSlice bytes.to_slice).length = 1952 := by
    simp only [TranscriptAuthParts.absSlice, List.length_map, Std.Array.to_slice]
    exact bytes.property
  rw [dite_eq_left width]
  congr 1
  apply Subtype.ext
  exact congrArg (fun value : Slice U8 => value.val) (AdapterPublicConcreteCodecs.input_roundtrip bytes.to_slice)

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The honest public registration prefix: Create with the published pins, Bundle the new owner, Accept the returned bytes and Build the accepted session with the default application. Every input is a public reply or a published pin. -/
noncomputable def prefixClient (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    OracleComp (Ordinary .P) (Option PqxdhServerRegistrationPublication.Response) := do
  let created ← (Ordinary .P).query (.inr (.create edPin.to_slice mlPin.to_slice keyId))
  match created with
  | none => pure none
  | some owner =>
    let bundled ← (Ordinary .P).query (.inr (.bundle owner))
    match bundled with
    | none => pure none
    | some raw =>
      if fits : raw.length ≤ Usize.max then
        let accepted ← (Ordinary .P).query (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))
        match accepted with
        | none => pure none
        | some session => (Ordinary .P).query (.inr (.build session none))
      else pure none

local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

private theorem core_step (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) :
    simulateQ (RegistrationNativeRawAdapter.adapter wire) (core .P selected) =
      RegistrationNativeInterface.project .P (.inl (nativeCore selected)) <$> RegistrationNativeRawAdapter.adapter wire (nativeCore selected) := by
  simp only [core, simulateQ_map, simulateQ_spec_query]

private theorem create_step (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    simulateQ (RegistrationNativeRawAdapter.adapter wire) (core .P (.inr (.create edPin.to_slice mlPin.to_slice keyId))) =
      resultOption <$> (TypedSpec.query (.inr (.create edPin mlPin keyId)) : OracleComp TypedSpec _) := by
  rw [core_step]
  simp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
    RegistrationNativePlatformPublicAdapterPinArrays.pin, ml_pin]
  rfl

private theorem bundle_step (owner : Nat) :
    simulateQ (RegistrationNativeRawAdapter.adapter wire) (core .P (.inr (.bundle owner))) =
      resultOption <$> (TypedSpec.query (.inr (.bundle owner)) : OracleComp TypedSpec _) := by
  rw [core_step]
  simp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]
  rfl

private theorem accept_step (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max) (packet : registration.InitPacket)
    (parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet) :
    simulateQ (RegistrationNativeRawAdapter.adapter wire)
      (core .P (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) =
      resultOption <$> (TypedSpec.query (.inr (.accept packet)) : OracleComp TypedSpec _) := by
  rw [core_step]
  have read : RegistrationNativeWire.readInit wire raw = some packet := parsed
  simp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
    plaintext_bytes, read]
  rfl

private theorem reject_step (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max)
    (parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = none) :
    simulateQ (RegistrationNativeRawAdapter.adapter wire)
      (core .P (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) = pure none := by
  rw [core_step]
  have read : RegistrationNativeWire.readInit wire raw = none := parsed
  simp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
    plaintext_bytes, read, map_pure]
  rfl

private theorem build_step (session : Nat) :
    simulateQ (RegistrationNativeRawAdapter.adapter wire) (core .P (.inr (.build session none))) =
      responseOption <$> (TypedSpec.query (.inr (.build session (some payload))) : OracleComp TypedSpec _) := by
  rw [core_step]
  simp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
    Option.map_none]
  rw [application_default, Functor.map_map]
  rfl

/-- The ledger-free raw typed parser tree of the honest public registration prefix is the control's typed Create/Bundle/Accept/Build program with the default application, seen through the original raw Build projection; every failure branch is the same in both trees. -/
theorem compiled (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativeRawAdapter.compile wire (simulateQ (core .P) (prefixClient edPin mlPin keyId)) =
      responseOption <$> RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId payload := by
  unfold RegistrationNativeRawAdapter.compile prefixClient
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program
  simp only [simulateQ_bind, simulateQ_spec_query]
  rw [create_step, bind_map_left, map_bind]
  apply bind_congr
  intro created
  rcases created with (_ | owner) | error | _
  · simp only [resultOption, simulateQ_pure, map_pure]
    rfl
  · simp only [resultOption, simulateQ_bind, simulateQ_spec_query]
    rw [bundle_step, bind_map_left, map_bind]
    apply bind_congr
    intro bundled
    rcases bundled with (_ | raw) | error | _
    · simp only [resultOption, simulateQ_pure, map_pure]
      rfl
    · simp only [resultOption]
      by_cases fits : raw.length ≤ Usize.max
      · rw [dite_eq_left fits]
        cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw with
        | none =>
          simp only [simulateQ_bind, simulateQ_spec_query]
          rw [reject_step raw fits parsed, pure_bind]
          simp only [simulateQ_pure, map_pure]
          rfl
        | some packet =>
          simp only [simulateQ_bind, simulateQ_spec_query]
          rw [accept_step raw fits packet parsed, bind_map_left]
          unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program
          rw [map_bind]
          apply bind_congr
          intro accepted
          rcases accepted with (_ | session) | error | _
          · simp only [resultOption, simulateQ_pure, map_pure]
            rfl
          · simp only [resultOption, simulateQ_spec_query]
            rw [build_step]
          · simp only [resultOption, simulateQ_pure, map_pure]
            rfl
          · simp only [resultOption, simulateQ_pure, map_pure]
            rfl
      · have long : ¬raw.length ≤ CborSizing.maxMessageSize := fun short => fits (short.trans message_size)
        rw [dite_eq_right fits]
        simp only [RegistrationNativeWire.readInit, ite_eq_right long, simulateQ_pure, map_pure]
        rfl
    · simp only [resultOption, simulateQ_pure, map_pure]
      rfl
    · simp only [resultOption, simulateQ_pure, map_pure]
      rfl
  · simp only [resultOption, simulateQ_pure, map_pure]
    rfl
  · simp only [resultOption, simulateQ_pure, map_pure]
    rfl

section Startup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit objects serverEd beaconStandard serverStandard)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalGenerators originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto)
attribute [local instance] material platform allocator ed sealing originalGenerators beaconStandard serverStandard
variable {n : Nat}

/-- Every supported outcome of the experiment's own native startup of the tagged control is an initialized state with the control credential, no Beacon owner, an empty replay table, the initial Server counter, the matching ML pin and an empty Server peer store. The facts are transported from the literal caller-RNG constructor through its exact native marginal; no starting state is supplied. -/
theorem startup (sharedTag : RootOutput) (hmac : HmacSha512) (outcome : Option (RegistrationNativeExperiment.Initial n Unit source))
    (present : outcome ∈ support (RegistrationNativeExperiment.start (n := n) (setup sharedTag hmac) source ensureInit 0 0#u64)) :
    ∃ initial, outcome = some initial ∧ initial.credential = credential ∧ initial.state.beacons = [] ∧
      initial.state.server.consumed = [] ∧ initial.state.server.control = ⟨0#u64⟩ ∧
      initial.state.server.pin.public_key = credential.publicKey ∧
      ∃ selected, initial.state.server.world.world.1.server = some selected ∧ ∀ key, selected.records.server.peers key = none := by
  let := originalCrypto sharedTag hmac
  let := originalLocal hmac
  rw [← RegistrationNativePlatformPublicAdapterInitializationPhysical.native (n := n) (setup sharedTag hmac) generator view views objects
    ensureInit (serverEd hmac) RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml (fun _ => rfl) (fun _ => rfl)
    () 0 0#u64 (), support_map] at present
  obtain ⟨packet, _sampled, returned⟩ := present
  obtain ⟨ready, normal, owned, owners, _pool, _sessions, consumed, counter, matching, _configured, selected, found, vacant, _sourceVacant⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields sharedTag hmac packet
  refine ⟨ready.initial, ?_, owned, owners, consumed, counter, matching, selected, found, vacant⟩
  rw [← returned]
  simp only [AdapterServerConstructorRunner.nativeView, normal, Option.map_some]

end Startup

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup
