-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The flagged reference run of the initial-payload slot partition.

`LorSlotLaw.reference` is the joint law of public result and challenge-slot tracker that defines the slot partition's components (`LorSlots.component`). `flagged` is the same run with the private success flag of `LorProtectionFlag` beside the tracker: the tracked startup, then on success the flagged tracked native run of the compiled marked client from the post-startup state `pi false (trackedStart …)` over the material table, observed through the network value and the ghost (tracker and flag).

`flagged_reference` proves that dropping the flag from every outcome of `flagged` gives exactly `LorSlotLaw.reference`, jointly in the public result and the tracker. The proof re-derives, as a private lemma, the slot-free native form of the reference attacker phase (the same reduction as the private `LorSlotLaw.observed`, through `WarmCtxSource.client_source` and `LorTrackedFrontend.source_program`), aligns the out-of-range table with the material table and the start state with `LorJoinState.startup_state_materials`, and erases the flag with `LorProtectionFlag.program_erases`. `component_flagged` restates every slot-partition component `LorSlots.component … event o` as the tracker-restricted public event of `flagged`. Their only premises are the configuration resources `Conversion view` and `AeadLength` that `LorSlotLaw.warm_reference` and the slot partition already take. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (knownOf)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost)

/-- At the out-of-range selected index the warm material journal table of a material table's own keys and nonces is that table. -/
private theorem table_cap {n : Nat} (materials : RegistrationNativeG3Tables.MaterialTable n) (key : CtxRomAuth.CtxKey) :
    materials = RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table n key (knownOf fun slot => (materials slot).1)
      (fun slot => (materials slot).2) := by
  funext slot
  have outside : slot.val ≠ n := Nat.ne_of_lt slot.isLt
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table, outside, ite_false, knownOf, slot.isLt,
    _root_.dite_true]

section Client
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
    (previous : Platform) (budget : Budget) (t : Target budget)

/-- The flagged reference run: the tracked startup, then on success the flagged tracked native run of the compiled marked client from the post-startup state over the material table, observed through the network value and the ghost. -/
noncomputable def flagged (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    ProbComp (Option (PublicResult A × Ghost (budget.cap 4 + budget.cap 5))) := do
  let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
  match initialized.1 with
  | none => pure none
  | some started =>
    (fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
        ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩ result.1, result.2.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native setup (RegistrationNativeWire.ledgerCodec wire)
          route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source started.native.credential)
          p.seed p.scalar p.candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
            p.candidate)
          checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased
          helper writer)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit
            (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) {}))).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK)
            (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started.native previous materials initialized.2),
          (({} : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker (budget.cap 4 + budget.cap 5)), false))

/-- The reference attacker phase under the CTX source component is the slot-free tracked native run (the reduction of the private `LorSlotLaw.observed`). -/
private theorem observed (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (p : Prefix KemSK) (selectedSlot : Nat) (key : CtxRomAuth.CtxKey) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.NonceTable (budget.cap 4 + budget.cap 5))
    (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5))
    (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      ((fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
          ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1.1, result.2.2)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks (RegistrationNativeWire.ledgerCodec wire)
          route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
          (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
            p.profile.challenge p.candidate)
          nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          selectedSlot knownKeys placeholder serverKeyId bounds bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
            (none : RegistrationNativeKemSwitchSource.Phase), world) {})).run component =
      (fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
          ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1, result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.native setup
            (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
            (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
              p.profile.challenge p.candidate)
            checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer
            reserveFrame erased helper writer)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit
              (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}))).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous,
              RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed
                (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table selectedSlot key knownKeys nonces)
                ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
                  (none : RegistrationNativeKemSwitchSource.Phase), world), component)), {}) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.source_program setup
      (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
        p.profile.challenge p.candidate)
      checks source t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      placeholder converted length key selectedSlot knownKeys nonces serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
        (none : RegistrationNativeKemSwitchSource.Phase), world) {} component rfl,
    ← RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- Dropping the success flag from every outcome of the flagged reference run gives exactly the reference run `LorSlotLaw.reference`, jointly in the public result and the slot tracker. -/
theorem flagged_reference (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    Option.map (Prod.map id Prod.fst) <$> flagged setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary previous budget t p materials =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.reference setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary
        previous budget t p materials := by
  unfold flagged RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.reference
  rw [map_bind]
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · simp only [map_pure, Option.map_none]
  · dsimp only
    rw [observed setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper
      writer placeholder bounds bit adversary previous budget t converted length, ← table_cap materials default]
    have start : RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK)
          (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started.native previous materials reached) =
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started.native previous,
            RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed materials
              ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
                  (none : RegistrationNativeKemSwitchSource.Phase),
                RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase reached),
              RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent reached)) := rfl
    have erased := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.program_erases setup (RegistrationNativeWire.ledgerCodec wire)
      route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source started.native.credential)
      p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
        p.candidate)
      checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased
      helper writer
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) {}))
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK)
          (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started.native previous materials reached),
        (({} : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker (budget.cap 4 + budget.cap 5)), false))
    dsimp only at erased
    rw [← start, ← erased, Functor.map_map, Functor.map_map]
    rfl

/-- Every slot-partition component is the tracker-restricted public event of the flagged reference run (the flag is ignored). -/
theorem component_flagged (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) (o : Option (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.Slot budget)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component setup checks wire route source ensureInit identityIndex serverKeyId
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget
        t event o =
      (do
        let p ← draw setup budget t
        let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
        (fun outcome => outcome.any fun value => event value.1 && decide (value.2.1.selected = o)) <$>
          flagged setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
            reserveFrame erased helper writer bounds bit adversary previous budget t p materials) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component
  apply bind_congr
  intro p
  apply bind_congr
  intro materials
  rw [← flagged_reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
    reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted length p materials,
    Functor.map_map]
  congr 1
  funext outcome
  cases outcome <;> rfl

end Client

#guard_full_output_values flagged_reference includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.source_program, RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.program_erases]
#guard_full_output_values component_flagged includes [flagged_reference]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.component_flagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.component_flagged
