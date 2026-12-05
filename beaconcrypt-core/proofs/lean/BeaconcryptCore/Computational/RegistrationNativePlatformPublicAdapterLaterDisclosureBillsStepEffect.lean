-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsStepHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAnnotationEffect
/-! Pure archival capture and ordinal annotation preserve each actual low callback category count. Lowering the native environment command then retains every admission failure and uses the original conservative ledger cells. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (packetsBound : ∀ amount previous, ((reservePackets amount).run previous).IsTotalQueryBound qPacket)
    (originalSigning : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (registrationBound : ∀ previous, (reserveRegistration.run previous).IsTotalQueryBound qRegistration)
    (peerBound : ∀ previous, (reservePeer.run previous).IsTotalQueryBound qPeer)
    (bytesBound : ∀ amount previous, ((reserveBytes amount).run previous).IsTotalQueryBound qBytes)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
/-- The actual operational coin and administrative cells, paired with the original conservative hash ledger cells. -/
def LedgerEffect (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (index : Fin 14) : PqxdhRecordLiftInterface.EffectKind → Nat
  | .coin => ![0, 96 + qKeygen, 32 + qPacket, qRegistration + (9 * (32 + qEncap) + 108),
      qPeer + 3 * qSign + 4 * qBytes + 3 * qPacket, 108, 0, 0, 0, 0, 0, 0, 0, 0] index
  | .hash => LedgerHash index
  | .administrative => ![0, 1, 1, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0] index
include keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
/-- Actual native environment command lowering preserves every internally derived category cell, retaining all oversized operand and malformed transport refusals. -/
theorem step_effect (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (kind : PqxdhRecordLiftInterface.EffectKind) (query : RegistrationNativeEntropyInterface.EnvQuery) :
    ∀ before, ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA (n := n) setup checks representation
      writer credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query).run before).IsQueryBoundP
        (fun query => PqxdhRecordLiftInterface.effectKind query = kind)
        (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes
          (RegistrationNativeInterface.queryClass (.inl (.inr query.val))) kind) := by
  intro before
  have bounded := annotated_effect (n := n) (setup := setup) (checks := checks) (representation := representation)
    (credential := credential) (view := view) (failure := failure) (reserveRegistration := reserveRegistration)
    (reservePeer := reservePeer) (reserveBytes := reserveBytes) (reservePackets := reservePackets) (erased := erased)
    (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
    (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound) (packetsBound := packetsBound)
    (originalSigning := originalSigning) (encapBound := encapBound) (registrationBound := registrationBound)
    (peerBound := peerBound) (bytesBound := bytesBound) (functional := functional)
    hidden selectedAccept selected prepared kind
  rcases query with ⟨command, permitted⟩
  cases command with
  | create edPin mlPin keyId =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    split
    · split
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
        apply (bounded _ before).mono
        cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
          RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass,
          RegistrationNativePrimitiveCosts.coinCost,
          RegistrationNativeBuildCosts.adminCost]
      · simp only [simulateQ_pure, StateT.run_pure]; trivial
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | bundle owner =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
    apply (bounded _ before).mono
    cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
      RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass,
      RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost,
      RegistrationNativeBuildCosts.adminCost]
  | accept raw =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    split
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      apply (bounded _ before).mono
      cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
        RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost]
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | build handle payload =>
    cases payload with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
        RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      apply (bounded _ before).mono
      cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
        RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost,
        RegistrationNativeBuildCosts.adminCost]
    | some bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
        RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
      split
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
        apply (bounded _ before).mono
        cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
          RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass,
          RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost,
          RegistrationNativeBuildCosts.adminCost]
      · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | finish owner raw =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    split
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      apply (bounded _ before).mono
      cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
        RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass,
        RegistrationNativePrimitiveCosts.coinCost, RegistrationNativePublicationCosts.hashCost,
        RegistrationNativeBuildCosts.adminCost]
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | hmac key message =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
    apply (bounded _ before).mono
    cases kind <;> simp [LedgerEffect, LedgerHash, LowEffectCost,
      RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
      RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass]
  | hash bytes => exact False.elim permitted
  | serverSend keyId bytes => exact False.elim permitted
  | serverRaw raw => exact False.elim permitted
  | beaconSend owner bytes => exact False.elim permitted
  | beaconRaw owner raw => exact False.elim permitted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LedgerEffect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LedgerEffect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.step_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.step_effect
