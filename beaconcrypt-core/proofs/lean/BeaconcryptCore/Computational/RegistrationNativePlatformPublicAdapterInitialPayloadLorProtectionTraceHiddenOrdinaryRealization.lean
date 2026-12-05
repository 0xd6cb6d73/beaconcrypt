-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords
/-! Free ordinary callback correspondence preserves actual creation, publication, all established record replies and platform effects without selecting a material service. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativePlatformSecretWordOrdinary (State M evaluate handler Ordinary)
variable {n : Nat} {I KemSK Platform E A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem execute_map (observe : A → B)
    (work : RegistrationNativePlatformPublicFrontend.LocalM n KemSK Platform source A)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform) :
    (RegistrationNativePlatformPublicFrontend.executeLocal (observe <$> work)).run before =
      Prod.map observe id <$> (RegistrationNativePlatformPublicFrontend.executeLocal work).run before := by
  change simulateQ RegistrationNativePlatformPublicFrontend.embedLocal ((observe <$> work).run before) =
    Prod.map observe id <$> simulateQ RegistrationNativePlatformPublicFrontend.embedLocal (work.run before)
  simp only [StateT.run_map, simulateQ_map]
  rfl

/-- Every ordinary callback keeps its actual response and complete frontend/platform state under free realization. -/
theorem handler_source [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (implementation : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : TypedSpec.Domain) (ordinary : Ordinary query) (before : State source Platform) :
    simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization (n := n) (KemSK := KemSK) candidate)
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper implementation query).run (evaluate candidate before))) =
    Prod.map id (evaluate candidate) <$>
      ((handler setup source selectedOwner publicPrekey reserveFrame implementation query).run before) := by
  cases query with
  | inl coin => rfl
  | inr query => cases query with
    | create edPin mlPin keyId =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.create
        setup source selectedOwner publicPrekey candidate edPin mlPin keyId before
    | bundle index =>
      simp only [RegistrationNativePlatformPublicFrontend.handler, handler, execute_map,
        StateT.run_map, simulateQ_map]
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.bundle
        setup source selectedOwner publicPrekey candidate implementation index before]
      simp only [Functor.map_map]
      rfl
    | accept _ | build _ _ | finish _ _ => exact ordinary.elim
    | hmac key bytes => rfl
    | hash bytes => rfl
    | serverSend keyId plaintext =>
      simpa only [QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicFrontend.handler, handler] using
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source
          candidate reserveFrame (.inl (.inl (plaintext, keyId))) before
    | serverRaw raw =>
      simpa only [QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicFrontend.handler, handler] using
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source
          candidate reserveFrame (.inl (.inr raw)) before
    | beaconSend index plaintext =>
      simpa only [QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicFrontend.handler, handler] using
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source
          candidate reserveFrame (.inr (index, .inl plaintext)) before
    | beaconRaw index raw =>
      simpa only [QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicFrontend.handler, handler] using
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source
          candidate reserveFrame (.inr (index, .inr raw)) before
#guard_full_output_values handler_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.bundle, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryOwners.create, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRecords.record_source]
#guard_full_output_values handler_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization.handler_source
