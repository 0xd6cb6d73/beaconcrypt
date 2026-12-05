-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAuthSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete

/-! The concrete source Accept keeps its repeated pin hash and full authentication before actual reserve/agreement/one-use retention. Freshness is the real empty replay store supplied by initialized startup, never root-input injectivity. This local theorem does not assume callback success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard


variable {n : Nat} {Reader Response : Type}
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
attribute [local irreducible] RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain
  RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformSourceBuild.pin
  RegistrationNativePlatformSourceAccept.afterPin RegistrationNativePlatformSourceAccept.accept
  RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program RegistrationNativeServerPinRecompute.native

/-- With the actual initially empty replay store, the literal postauthentication source suffix returns the newly retained session handle for every original coin draw. -/
theorem afterAuthentication (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Server) (empty : before.consumed = []) (previous : Unit)
    (result : (RustM (Option Nat) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformServerSdk.afterAuthentication coins setup checks
      (StateT.lift configuration.reserveRegistration) configuration.agreement.representation created packet authenticated).run before).run previous)) :
    result.1.1 = .ok (some before.sessions.length) := by
  have reserved : (StateT.lift configuration.reserveRegistration : StateT Server (StateT Unit ProbComp) Bool) = pure true := rfl
  have normal : (RegistrationNativePlatformServerSdk.afterAuthentication coins setup checks
      (StateT.lift configuration.reserveRegistration) configuration.agreement.representation created packet authenticated).run before = (do
        let agreed ← simulateQ coins ((RegistrationServerNativeSource.agree setup checks configuration.agreement.representation created packet authenticated).run before)
        match agreed.1 with
        | .fail error => pure (.fail error, agreed.2)
        | .div => pure (.div, agreed.2)
        | .ok (.ServerComplete accepted) => simulateQ coins ((RegistrationServerNativeSource.retain created accepted).run agreed.2)
        | .ok _ => pure (.ok none, agreed.2)) := by
    simp only [RegistrationNativePlatformServerSdk.afterAuthentication, reserved, StateT.run_bind,
      StateT.run_get, pure_bind, empty, List.contains_nil, Bool.false_eq_true, ite_false,
      ite_true]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error => rfl
    | div => rfl
    | ok effect => cases effect <;> rfl
  rw [normal] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨agreed, called, continued⟩ := supported
  have original := RegistrationNativePlatformHashReceipt.native_support coins _ agreed.1 previous agreed.2 called
  obtain ⟨accepted, completed⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.agree
    created packet authenticated before empty agreed.1 original
  obtain ⟨_control, _pin, sameConsumed, sameSessions⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementComplete.agree_frame created packet authenticated before agreed.1 original
  rw [completed] at continued
  change result ∈ support ((simulateQ coins ((RegistrationServerNativeSource.retain created accepted).run agreed.1.2)).run agreed.2) at continued
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreementSuccess.retain created accepted agreed.1.2
    (sameConsumed.trans empty)] at continued
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
  rw [continued, sameSessions]

/-- Complete current authentication reaches the actual fresh agreement and one-use token suffix on every supported outcome. -/
theorem afterPin (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : Server) (empty : before.consumed = []) (previous : Unit)
    (result : (RustM (Option Nat) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.afterPin coins setup codec checks
      (StateT.lift configuration.reserveRegistration) route source.verify configuration.agreement.representation created packet (.ok (.Some pin))).run before).run previous)) :
    result.1.1 = .ok (some before.sessions.length) := by
  simp only [RegistrationNativePlatformSourceAccept.afterPin, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨checked, called, continued⟩ := supported
  obtain ⟨successful, sameConsumed, sameSessions⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAuthSource.authenticate
      coins codec route pin packet identity keys identityRead tupleRead before previous checked called
  obtain ⟨events, authenticated, completed⟩ := successful
  rw [completed] at continued
  have retained := afterAuthentication created packet authenticated checked.1.2 (sameConsumed.trans empty) checked.2 result continued
  rw [sameSessions] at retained
  exact retained

/-- The actual repeated pin hash, full authentication, reservation, agreement and retention return the same new session coordinate from the genuine empty replay store. -/
theorem accept (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : Server) (empty : before.consumed = []) (previous : Unit)
    (result : (RustM (Option Nat) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.accept coins setup codec checks
      configuration.reserveRegistration route source.verify configuration.agreement.representation created packet).run before).run previous)) :
    result.1.1 = .ok (some before.sessions.length) := by
  simp only [RegistrationNativePlatformSourceAccept.accept, RegistrationNativePlatformSourceAccept.acceptWith,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨pin, completed, sameConsumed, sameSessions, _binding, _publicKey⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAuthSource.pin coins before previous hashed called
  rw [completed] at continued
  have retained := afterPin codec route created pin packet identity keys identityRead tupleRead hashed.1.2
    (sameConsumed.trans empty) hashed.2 result continued
  rw [sameSessions] at retained
  exact retained

/-- The literal configured typed Accept callback increments its public attempt counter and returns the same source-generated session handle. -/
theorem configured (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : RegistrationNativeExperiment.State n Unit source) (empty : before.server.consumed = []) (previous : Unit)
    (result : (RustM (Option Nat) × RegistrationNativeExperiment.State n Unit source) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.implementation
      created owned (.inr (.accept packet))).run before).run previous)) :
    result.1.1 = .ok (some before.server.sessions.length) := by
  change result ∈ support (do
    let inner ← ((RegistrationNativePlatformSourceAccept.accept coins setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      checks configuration.reserveRegistration RegistrationNativePlatformPublicAdapterRouting.route source.verify
      configuration.agreement.representation created packet).run before.server).run previous
    pure ((inner.1.1, {before with parsedAccepts := before.parsedAccepts + 1, server := inner.1.2}), inner.2)) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  have retained := accept _ RegistrationNativePlatformPublicAdapterRouting.route created packet identity keys identityRead tupleRead
    before.server empty previous inner called
  rw [returned]
  exact retained

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.afterAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.afterAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.afterPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.configured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityAccept.configured
