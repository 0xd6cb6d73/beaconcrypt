-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
/-! The actual post-draw slot program retains its genuine nonce-reuse flag through startup and the original marked client. Its warm repeated-demand bound is transported to the actual native hidden source. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable join)
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)



private noncomputable def markedWork (p : Prefix KemSK) (started : RegistrationNativePublicStartup.Started source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit
      (adversary ⟨setup.joint.publicKeys p.seed,started.credential.publicKey,serverKeyId⟩) {})

private noncomputable def rawFinish (p : Prefix KemSK) (key : CtxRomAuth.CtxKey)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.rawAfter
    setup checks wire route source p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge p.candidate)
    none key t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer s.val knownKeys placeholder nonces
    previous (markedWork setup wire source serverKeyId bounds bit adversary p)

private noncomputable def warmFinish (p : Prefix KemSK) (key : CtxRomAuth.CtxKey)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.warmAfter
    setup checks wire route source p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge p.candidate)
    none key t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer s.val knownKeys placeholder nonces
    previous (markedWork setup wire source serverKeyId bounds bit adversary p)


/-- The genuine original nonce flag after the actual key-free startup and attacker phase, with the prefix and local tables fixed. -/
noncomputable def badAfter (p : Prefix KemSK) (key : CtxRomAuth.CtxKey)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) : ProbComp Bool :=
  (fun result => result.2.2) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.afterDraws setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary
        previous budget t s p knownKeys nonces)).run (initialSource,false)


/-- The fixed-prefix slot program retains exactly the original flag through actual startup and marked compilation. -/
theorem flag_source (p : Prefix KemSK) (key : CtxRomAuth.CtxKey)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    badAfter setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p key knownKeys nonces =
    (do
      let initialized ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := budget.cap 4 + budget.cap 5)
          setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed))).run (initialSource,false)
      rawFinish setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        placeholder bounds bit adversary previous budget t s p key knownKeys nonces initialized) := by
  simp only [badAfter,RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.afterDraws,
    simulateQ_bind,StateT.run_bind,map_bind]
  refine bind_congr fun initialized => ?_
  cases success : initialized.1.1 with
  | none => simp [rawFinish,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.rawAfter,success]
  | some started =>
      simp only [rawFinish,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.rawAfter,success,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack,simulateQ_map,StateT.run_map,Functor.map_map]
      rfl


/-- The actual fixed-prefix slot nonce flag is bounded by actual warm Server-demand repetition, with effectful startup included. -/
theorem bad_le_warm (p : Prefix KemSK) (key : CtxRomAuth.CtxKey)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    Pr{let flag ← (badAfter setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p key knownKeys nonces)}[flag = true] ≤
    Pr{let flag ← (do
      let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
        setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
      warmFinish setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        placeholder bounds bit adversary previous budget t s p key knownKeys nonces
        ((initialized.1,RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase initialized.2),
          RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent initialized.2))}[flag = true] := by
  rw [flag_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.startup_bad_le_warm
    setup checks wire route source ensureInit identityIndex serverKeyId p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge p.candidate)
    none key t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer s.val knownKeys placeholder nonces
    previous (markedWork setup wire source serverKeyId bounds bit adversary p)


private theorem warm_native (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (started : RegistrationNativeHiddenStartup.Started source) (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    Pr{let flag ← (warmFinish setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder bounds bit adversary previous budget t s p (materials s).1
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => (materials cell).1)) (fun cell => (materials cell).2)
      ((some started,RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase reached),
        RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent reached))}[flag = true] =
    Pr{let flag ← (RegistrationNativeG3GuardedCoupling.hidden setup
      (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork
        setup checks wire source serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
        budget t.2 previous p.seed p.scalar p.profile p.candidate materials (some started.native)) reached)}[flag = true] := by
  have point := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource.repeat_source
    setup checks wire route source p.seed p.scalar p.candidate
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge p.candidate)
    t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder budget materials s started.native previous none
    reached converted length (markedWork setup wire source serverKeyId bounds bit adversary p started.native)
  simp only [warmFinish,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.warmAfter,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork,RegistrationNativeG3GuardedCoupling.hidden]
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_self materials s]
  simp only [bind_pure_comp,simulateQ_map,StateT.run_map,Functor.map_map,decide_eq_true_eq]
  simp only [markedWork,RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.initial_source] at point
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary,
    markedWork,RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.initial_source,
    RegistrationNativeFullCompiler.compile,RegistrationNativeRawAdapter.compile,RegistrationNativeLedger.wrap,
    RegistrationNativeInterface.asModeO,RegistrationNativeG3GuardedCoupling.hidden,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.closeBefore,
    simulateQ_map,StateT.run_map,Functor.map_map,prEvent_map] using point


/-- The actual fixed-material slot program's genuine nonce flag is bounded by the literal hidden native Server-repeat event after actual startup. All compiler, publication and returned-state projections are derived internally. -/
theorem bad_le_native (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    Pr{let flag ← (badAfter setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p (materials s).1
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => (materials cell).1))
      (fun cell => (materials cell).2))}[flag = true] ≤
    Pr{let flag ← (do
      let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
        setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
      RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork
          setup checks wire source serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
          budget t.2 previous p.seed p.scalar p.profile p.candidate materials
          (initialized.1.map RegistrationNativeHiddenStartup.Started.native)) initialized.2)}[flag = true] := by
  refine (bad_le_warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer placeholder bounds bit adversary previous budget t s p (materials s).1
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => (materials cell).1))
    (fun cell => (materials cell).2)).trans (prEvent_bind_mono_of_forall_le _ _ _ _ _ fun initialized => ?_)
  rcases initialized with ⟨_ | started,reached⟩
  · simp [warmFinish,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass.warmAfter,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork,RegistrationNativeG3GuardedCoupling.hidden]
  · exact (warm_native setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s converted length p materials started reached).le


/-- The exact actual public-startup native repeat game at one fixed prefix and material table. -/
noncomputable def publicAfter (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) : ProbComp Bool := do
  let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
    (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
  RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork
      setup checks wire source serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
      budget t.2 previous p.seed p.scalar p.profile p.candidate materials initialized.1) initialized.2

/-- The original fixed-material slot flag is bounded by the concrete public-startup native repeat game, with the startup transport proved internally. -/
theorem bad_le_public (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    Pr{let flag ← (badAfter setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s p (materials s).1
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => (materials cell).1))
      (fun cell => (materials cell).2))}[flag = true] ≤
    Pr{let flag ← (publicAfter setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary previous budget t p materials)}[flag = true] := by
  simpa only [publicAfter] using
    (bad_le_native setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s converted length p materials).trans_eq
    (congrArg (fun (distribution : ProbComp Bool) => Pr{let flag ← distribution}[flag = true])
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.startup_source
        setup checks wire route source ensureInit identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds .P (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
        budget t.2 previous p.seed p.scalar p.profile p.candidate materials))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.badAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.flag_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.flag_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.publicAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.publicAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.bad_le_public
