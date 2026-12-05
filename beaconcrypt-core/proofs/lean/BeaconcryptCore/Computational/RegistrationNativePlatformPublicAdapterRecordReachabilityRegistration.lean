-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace
/-! The registration prefix of the record reachability fixture on the actual live-disclosure execution of the deliberately insecure tagged control. The honest adversary uses only its publication: it creates Beacon 0 with the published pins, bundles it, has the Server accept the returned bytes and builds the accepted session with the default one-byte application. On the named high live-disclosure profile (`modeProfile`, mode P) of the tagged control, every supported outcome of the actual startup and ordinary source execution has: Build returned the Server peer identifier 1 to the adversary, the Server peer store holds peer 1, Beacon 0 is pending in phase InitSent with its coherent pending binding, its stored prekey is the Diffie-Hellman public key of its stored scalar, and its KEM pool row holds the matching public key. The event that the adversary sees peer 1 has strictly positive probability under the original samplers. This is operational liveness of the registration prefix for a control instance; it states no freshness or secrecy, and it adds no hypothesis on the control primitives and no whole-run premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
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

local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "Ledger" => RegistrationNativeLedger.State
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Response" => PqxdhServerRegistrationPublication.Response
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The honest registration prefix of a high live-disclosure adversary in mode P: the public four-call client on the published Ed pin, ML pin and Server key identifier, embedded without any read, test or fresh call. -/
noncomputable def registrationPrefix (publication : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P) (Option Response) :=
  simulateQ (embed (mldsa := control) (KemSK := Unit) .P)
    (prefixClient (array 32#usize publication.identity.ed25519) publication.mldsaPublic publication.serverKeyId)

/-- The actual source execution behind the profile: the experiment's own startup sampler, then the original typed ordinary experiment with the tagged control's configured leaves on the client's original mode program, keeping the client value, the complete ledger, the native poststate and the platform state. -/
noncomputable def outcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    ProbComp (Option (((Option Response × Ledger) × Native) × Unit)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  do
    let initialized ← RegistrationNativeExperiment.start (n := n) (taggedSetup sharedTag hmac) control ensureInit 0 0#u64
    match initialized with
    | none => pure none
    | some initial =>
      let result ← (RegistrationNativePlatformOrdinaryExperiment.run (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation initial.created control initial.credential
        (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
        (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
        (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds .P
        (RegistrationNativePlatformPublicAdapterInterface.compile .P (simulateQ (modeEmbed .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))
        initial.state).run ()
      pure (some result)

/-- For every observer of the adversary's value and the complete ledger, the named high live-disclosure profile of the tagged control on the registration prefix is that observer applied to the actual source outcomes (false when startup fails). -/
theorem observed (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (decision : Option Response × Ledger → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P registrationPrefix
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => decision value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)).run () =
      (fun outcome => (outcome.any fun result => decision result.1.1, ())) <$> outcomes (n := n) sharedTag hmac bounds := by
  refine (congrArg (fun profile => StateT.run profile ())
    (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source_ordinary (n := n) sharedTag hmac 0 0#u64 bounds .P
      (fun publication => prefixClient (array 32#usize publication.identity.ed25519) publication.mldsaPublic publication.serverKeyId)
      decision)).trans ?_
  unfold RegistrationNativePlatformOrdinaryExperiment.profile outcomes
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
  apply bind_congr
  intro initialized
  cases initialized with
  | none => simp only [StateT.run_pure, map_pure, Option.any_none]
  | some initial => simp only [StateT.run_map, Functor.map_map, Option.any_some]

/-- The registration-prefix outcome: the adversary saw Build return Server peer 1, the Server peer store holds peer 1, and Beacon 0 is pending in InitSent with its coherent pending binding, its prekey/scalar relation and its matching KEM pool row. -/
def Reached (sharedTag : RootOutput) (hmac : HmacSha512) (outcome : Option (((Option Response × Ledger) × Native) × Unit)) : Prop :=
  ∃ result, outcome = some result ∧
    (∃ encoded, result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧ ∃ current peer,
      result.1.2.server.world.world.1.server = some current ∧ current.records.server.peers 1#u64 = some peer) ∧
    ∃ owner initial oneTime pair, result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent initial oneTime ∧
      initial.control.expected_server_binding = initial.binding.server_pin.binding ∧
      owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).dh.publicKey owner.prekeyScalar) ∧
      result.1.2.pool.keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic

/-- Every supported outcome of the actual startup and ordinary source execution of the registration prefix is reached: startup succeeds, Build installs and returns peer 1, and Beacon 0 is ready for Finish. No starting state, success or correspondence premise is supplied. -/
theorem prefix_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (outcome : Option (((Option Response × Ledger) × Native) × Unit))
    (supported : outcome ∈ support (outcomes (n := n) sharedTag hmac bounds)) : Reached sharedTag hmac outcome := by
  unfold outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, rfl, owned, owners, consumed, counter, matching, selected, found, vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨result, called, rfl⟩ := continued
  have projected : ((result.1.1.1, result.1.2), result.2) ∈ support
      (((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac initial.created initial.credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))).run
            initial.state).run ()) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary sharedTag hmac initial.created initial.credential bounds .P
      (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state (),
      support_map]
    exact Set.mem_image_of_mem _ called
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled, simulateQ_map, StateT.run_map, StateT.run_map,
    support_map] at projected
  obtain ⟨typed, typedCall, typedEq⟩ := projected
  have value : RegistrationNativeRawAdapter.responseOption typed.1.1 = result.1.1.1 := congrArg (fun entry => entry.1.1) typedEq
  have state : typed.1.2 = result.1.2 := congrArg (fun entry => entry.1.2) typedEq
  have typedOwned := typedCall
  rw [owned] at typedOwned
  obtain ⟨encoded, reply, current, peer, server, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success sharedTag hmac initial.created
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length
      initial.state consumed counter matching selected found vacant () typed typedOwned
  obtain ⟨owner, pending, oneTime, foundOwner, phase⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase.pending sharedTag hmac initial.created
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload initial.state () typed typedOwned
  rw [owners, List.length_nil] at foundOwner
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.initialized
    (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveRegistration
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePeer
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased
    (RegistrationNativePlatformConcreteSource.helper RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets)
    ensureInit 0 0#u64 initial started
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload)
    typed.1.2 () typed.2 typed.1.1 typedCall
  have member := List.mem_of_getElem? foundOwner
  have coherent := maintained.2 owner member
  obtain ⟨pair, row, key⟩ := maintained.1.1.2 owner member
  refine ⟨result, rfl, ?_⟩
  rw [← value, ← state]
  refine ⟨⟨encoded, by rw [reply]; rfl, current, peer, server, installed⟩, owner, pending, oneTime, pair, foundOwner, phase, ?_,
    maintained.1.2 owner member, row, key⟩
  simpa only [phase, RegistrationNativeBeaconCoherence.PhaseCoherent] using coherent

/-- The public completion observer: the adversary's Build reply names Server peer 1. -/
def completed (value : Option Response × Ledger) : Bool :=
  value.1.any fun response => response.keyId == 1#u64

/-- The actual profile's registration completion has strictly positive probability under the original samplers: the deterministic zero-coin path of the actual source execution is a supported, reached outcome. -/
theorem prefix_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P registrationPrefix
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => completed value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)).run' ()] {true} := by
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [StateT.run'_eq, observed sharedTag hmac bounds completed, Functor.map_map, support_map]
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (outcomes (n := n) sharedTag hmac bounds)
  obtain ⟨result, normal, ⟨encoded, reply, _installed⟩, _pending⟩ := prefix_reached sharedTag hmac bounds _ supported
  refine ⟨_, supported, ?_⟩
  rw [normal]
  simp only [Option.any_some, completed, reply, beq_self_eq_true]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.registrationPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.registrationPrefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.outcomes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.observed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.Reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.Reached
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_reached
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.completed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_positive
