-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend
/-! Joint selected-slot law of the initial-payload left-or-right bound.

`LorSlotClient.warm` runs the tracked startup and then the complete initial-payload CTX client with selected slot `s`: references to slot `s` go through the CTX component with the table's own key `(materials s).1`, every other slot is read from the table as a known key. `reference` is the same tracked warm run with the out-of-range selected index `budget.cap 4 + budget.cap 5`, so that no slot is selected, every slot is read from the table as a known key and the component key `default` is never used for a seal.

`warm_reference` proves that for every slot `s`, every challenger prefix `p` and every material table, `warm` with slot `s` and `reference` are the same probabilistic computation, jointly in the public result and the private slot tracker. `joint_slot_law` restates this as the equality in distribution `JointSlotLaw` that the slot partition of the left-or-right proof consumes. The proof maps both attacker phases through `WarmCtxSource.client_source` to the warm source program and then, through `LorTrackedFrontend.source_program`, to one slot-free tracked native run started from the projected native state of the embedded material table. That table is the given table in both cases (`LorSlotClient.table_self` at slot `s`, and `table_cap` at the out-of-range index), so both sides are the same native run. The only premises are the configuration resources `Conversion view` and `AeadLength` that `LorSlotClient.warm_stage` and `WarmNetworkSource.network_source` already take. There is no loss term, no cryptographic premise and no caller-supplied execution equality. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (Outcome knownOf warm)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (NonceTable)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open AdaptiveCtxDynamicKnownKeys (SourceState)

/-- At the out-of-range selected index `n`, the warm material journal table of a material table's own known keys and nonces is that material table (the challenger key is never read). -/
private theorem table_cap {n : Nat} (materials : RegistrationNativeG3Tables.MaterialTable n) (key : CtxRomAuth.CtxKey) :
    materials = table n key (knownOf fun slot => (materials slot).1) (fun slot => (materials slot).2) := by
  funext slot
  have outside : slot.val ≠ n := Nat.ne_of_lt slot.isLt
  simp only [table, outside, ite_false, knownOf, slot.isLt, _root_.dite_true]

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

/-- Reference tracked warm run with no selected slot: the tracked startup, then on success the attacker-phase CTX client of `LorSlotClient.warm` with the out-of-range selected index `budget.cap 4 + budget.cap 5`, every slot read from the table as a known key, the table's nonces and the challenger component key `default` (never used for a seal), observed through the network value and the slot tracker. -/
noncomputable def reference (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) : ProbComp (Outcome A budget) := do
  let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
  match initialized.1 with
  | none => pure none
  | some started =>
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto default)
      ((fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
          ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩ result.1.1, result.2.2)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks (RegistrationNativeWire.ledgerCodec wire)
          route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
          (RegistrationNativeMldsa.owned source started.native.credential) p.seed p.scalar p.candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
            p.profile.challenge p.candidate)
          (fun slot => (materials slot).2) t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          (budget.cap 4 + budget.cap 5) (knownOf fun slot => (materials slot).1) placeholder serverKeyId bounds bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) {}
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started.native previous)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
            (none : RegistrationNativeKemSwitchSource.Phase),
            RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase initialized.2) {})).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent initialized.2)

/-- The joint selected-slot law: at every fixed prefix and material table, the tracked warm run with selected slot `s` has the same joint law of public result and private slot tracker as the reference run without a selected slot. -/
def JointSlotLaw : Prop :=
  ∀ (s : Slot budget) (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)),
    warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p materials =ᵈ
      reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t p materials

/-- The observed attacker phase under the source component, for any selected index, challenger key, known-key table and nonces, is the slot-free tracked native run of `LorTrackedFrontend.native` from the projected native state of the embedded warm material journal table, observed through the network value and the tracker. -/
private theorem observed (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (p : Prefix KemSK) (selectedSlot : Nat) (key : CtxRomAuth.CtxKey) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5))
    (component : SourceState) :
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
              RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed (table selectedSlot key knownKeys nonces)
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

/-- For every slot `s`, every challenger prefix and every material table, the tracked warm run with selected slot `s` is the reference run without a selected slot, jointly in the public result and the private slot tracker. The two premises are the existing configuration resources of `LorSlotClient.warm_stage` and `WarmNetworkSource.network_source`. -/
theorem warm_reference (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (s : Slot budget) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p materials =
      reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t p materials := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.warm reference
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · rfl
  · dsimp only
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack
    rw [observed setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t converted length,
      observed setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t converted length,
      ← RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_self materials s,
      ← table_cap materials default]

/-- `JointSlotLaw` holds under the existing configuration resources `Conversion view` and `AeadLength`. -/
theorem joint_slot_law (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    JointSlotLaw setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t := by
  intro s p materials
  rw [warm_reference setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t converted length]

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.JointSlotLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.JointSlotLaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.warm_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.warm_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.joint_slot_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotLaw.joint_slot_law
