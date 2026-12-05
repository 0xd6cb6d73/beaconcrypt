-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBadMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmStartMass
/-! The actual startup's genuine nonce flag is retained while the attacker phase is bounded by literal warm Server-demand repetition. The reached component is transported by the concrete joint startup source law. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient (Result client tracked)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated serverDemands)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (frontBefore initialComponent)
variable {n : Nat} {I KemSK ProviderState Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState) (providerState : ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce)
    (previous : Platform)
    (work : RegistrationNativePublicStartup.Started source →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
local notation "bw" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "inputOf" => RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
local notation "insideOf" => RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))

/-- The genuine original attacker-phase flag at the actual startup result, including the failed startup branch. -/
noncomputable def rawAfter (initialized : Result n source × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) : ProbComp Bool :=
  match initialized.1.1 with
  | none => pure initialized.2.2
  | some started => (fun result => result.2.2) <$>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.originalRun setup
        (RegistrationNativeWire.ledgerCodec wire) route bw (RegistrationNativeMldsa.owned source started.native.credential)
        seed scalar candidate provider key checks source selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces (work started.native)
        (frontBefore started.native previous)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK) providerState,initialized.1.2) {} initialized.2

/-- The literal warm repeated-Server demand test at the same startup return and retained component. -/
noncomputable def warmAfter (initialized : Result n source × SourceState) : ProbComp Bool := by
  classical
  exact match initialized.1.1 with
  | none => pure false
  | some started => (fun result => decide (DemandRepeated inputOf insideOf candidate (serverDemands result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked setup
        (RegistrationNativeWire.ledgerCodec wire) route bw (RegistrationNativeMldsa.owned source started.native.credential)
        seed scalar candidate provider key checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget (work started.native))).run
        ((frontBefore started.native previous,embed (table selectedSlot key knownKeys nonces)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK) providerState,initialized.1.2),initialized.2)),[])


/-- At every actual startup path, the genuine attacker-phase flag is bounded by repeated warm Server demands. All nonce and initial-key conditions are derived from that actual startup. -/
theorem startup_point
    (initialized : Result n source × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : initialized ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (client (n := n) setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed))).run (initialSource,false))) :
    Pr{let flag ← (rawAfter setup checks wire route source seed scalar candidate provider providerState key selectedOwner selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces previous work initialized)}[flag = true] ≤
    Pr{let flag ← (warmAfter setup checks wire route source seed scalar candidate provider providerState key selectedOwner selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces previous work
      (initialized.1,RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase initialized.2.1))}[flag = true] := by
  obtain ⟨clear,fresh⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_clear
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed) key initialized supported
  cases success : initialized.1.1 with
  | none => simp [rawAfter,warmAfter,success,clear]
  | some started =>
      have point := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBadMass.bad_le_repeated
        setup (RegistrationNativeWire.ledgerCodec wire) route bw (RegistrationNativeMldsa.owned source started.native.credential)
        seed scalar candidate provider key checks source selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces (work started.native)
        (frontBefore started.native previous)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK) providerState,initialized.1.2)
        {} initialized.2 (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots_initial inputOf insideOf candidate) clear fresh
      simpa only [rawAfter,warmAfter,success,prEvent_map,decide_eq_true_eq,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed,
        RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.idempotent] using point


local notation "raw" => rawAfter setup checks wire route source seed scalar candidate provider providerState key selectedOwner selectedAccept
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces previous work
local notation "warm" => warmAfter setup checks wire route source seed scalar candidate provider providerState key selectedOwner selectedAccept
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces previous work

private theorem warm_erase (initialized : Result n source) (component : SourceState) :
    warm (initialized,RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase component) =
      warm (initialized,component) := rfl

/-- The genuine original flag after the effectful startup and attacker phase is bounded by repeated warm Server demands after the same tracked startup. No startup success or cleared-state premise is supplied by the caller. -/
theorem startup_bad_le_warm :
    Pr{let flag ← (do
      let initialized ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (client (n := n) setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed))).run (initialSource,false)
      raw initialized)}[flag = true] ≤
    Pr{let flag ← (do
      let initialized ← tracked (n := n) setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed)
      warm ((initialized.1,RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase initialized.2),initialComponent initialized.2))}[flag = true] := by
  have compared := prEvent_bind_mono_of_forall_le_of_support
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (client (n := n) setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed))).run (initialSource,false))
    raw (fun initialized => warm (initialized.1,RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase initialized.2.1))
    (fun flag => flag = true) (fun flag => flag = true)
    (fun initialized supported => startup_point setup checks wire route source ensureInit identityIndex serverKeyId seed scalar candidate
      provider providerState key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder nonces previous work initialized supported)
  have sourced := congrArg (fun distribution => distribution >>= fun (initialized : Result n source × (SourceState × Bool)) =>
      warm (initialized.1,initialized.2.1))
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_source (n := n)
      setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed) key)
  simp only [bind_map_left,warm_erase] at sourced
  exact compared.trans_eq (congrArg (fun (distribution : ProbComp Bool) => Pr{let flag ← distribution}[flag = true]) sourced)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.rawAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.rawAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.warmAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.warmAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.startup_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.startup_point

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.startup_bad_le_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.startup_bad_le_warm
