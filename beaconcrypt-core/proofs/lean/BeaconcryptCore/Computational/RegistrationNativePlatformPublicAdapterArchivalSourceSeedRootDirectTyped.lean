-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer
/-! Direct field frames for the changed-root source model. Its root/cache interface cannot alter the actual Native coordinate. Concrete native get/put and Current services keep their literal source semantics; later controller proofs discharge all use of put and known-only installation internally. No invariant is transported by a security distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native Ambient)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (RootSpec State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E Cache A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (root : QueryImpl RootSpec (StateT Cache ProbComp)) (exposed : Bool)

variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : Checks) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "actualAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "service" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup actualAmbient selected pairs publicKey challenge candidate root exposed

open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase (Keeps fields)
open RegistrationNativePlatformPublicAdapterArchivalWordLiteral (compile)

def Other : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.create _ _ _) | .inr (.bundle _) | .inr (.accept _) | .inr (.finish _ _) => False
  | _ => True

omit primitive in
private theorem other_known (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : Other query) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query)
      (RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed]
  | inr command =>
    cases command <;> first
      | exact False.elim allowed
      | simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
          RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.trusted,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed,
          RegistrationNativeSeedDelayFrames.ReadsSeed, map_eq_bind_pure_comp]

private theorem other_keeps (clientWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : Other query)
    (literal : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    Keeps (simulateQ service (compile (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks clientWire query)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks clientWire query literal))) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.program_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _
    (RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_safe _ _ (other_known setup checks clientWire query allowed))

/-- Every literal actual typed callback preserves source seeds/use directly under arbitrary root/cache replies, both KEM modes and all failures/refusals. -/
theorem query (clientWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks clientWire query)) := by
  cases query with
  | inl coin =>
    exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire (.inl coin) trivial trivial
  | inr command =>
    cases command with
    | accept packet =>
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer.accept setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer packet
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.finish setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire clientWire) index packet
    | create edPin mlPin keyId =>
      change Keeps (simulateQ service (compile
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
          (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.beacon
            (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId))))
          (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal _
            (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal setup edPin mlPin keyId))))
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.beacon_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal setup edPin mlPin keyId)
        (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.create_quiet setup edPin mlPin keyId)
    | bundle index =>
      change Keeps (simulateQ service (compile (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup index))
          (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal setup index)))
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle.bundle setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer index
    | build handle application =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.build handle application)) trivial trivial
    | hmac key message =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.hmac key message)) trivial trivial
    | hash message =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.hash message)) trivial trivial
    | serverSend key plaintext =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.serverSend key plaintext)) trivial trivial
    | serverRaw raw =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.serverRaw raw)) trivial trivial
    | beaconSend owner plaintext =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.beaconSend owner plaintext)) trivial trivial
    | beaconRaw owner raw =>
      exact other_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer clientWire
        (.inr (.beaconRaw owner raw)) trivial trivial

/-- Arbitrary adaptive typed programs preserve the same concrete source fields without an incoming frame or whole-source equation premise. -/
theorem program (clientWire : RegistrationNativeWire.Wire) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) :
    Keeps (simulateQ service (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks clientWire) work)) := by
  simpa only [QueryImpl.simulateQ_compose] using RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.program_keeps
    (service ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks clientWire)
    (query setup selected pairs publicKey challenge candidate root exposed checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer clientWire) work

/-- The actual low parser retains the direct field frame under arbitrary root replies on every source branch. -/
theorem low_program (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) :
    Keeps (simulateQ service (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks) work)) := by
  have parsed : simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
          (simulateQ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter work)) := by
    change simulateQ (QueryImpl.compose (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
      (QueryImpl.compose (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter)) work = _
    simp only [QueryImpl.simulateQ_compose]
  rw [parsed]
  exact program setup selected pairs publicKey challenge candidate root exposed checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer RegistrationNativeConcreteCodec.wire _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.low_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectTyped.low_program
