-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgePeerHalf
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownCountRun
/-! Peer half of the trace bridge on actual runs (A-FA-17 step V3, R6 for Server peer handles).

`ghost_peer_final` is the peer-handle case of the STEP-V2 §5 target (`BridgeTarget` of the top WK module) at observer crypto `setup.source.crypto` and the canonical concrete wire: on every World-run outcome of the decorated known client whose native LR observer is true, every admitted test handle that is a Server peer handle has a most recent install log entry whose Key is an atom Key received in the final entry state. The conclusion is an `OnTests` statement about the property `∀ keyId, handle = .peer keyId → …`, so that the final assembly can combine it with the owner case under `OnTests` and split on the handle kind.

Ingredients: the true observer gives the canonical session, its first parsed Accept at the target ordinal and the designation `(session, target.2)` of every admitted test (`observer_tests`); the ledger is consistent with the native transcript (`ghost_build_cap`); the token and bundle/birth clauses hold for the same drawn KEM data (`ghost_token_birth_bridge`); the peer clause holds for some record World (`ghost_peer_bridge`); `peer_half` with the bundle alignment at the selected owner (`birth_aligned_target`) gives the atom install; the install anchoring of V1 (`ghost_work_anchored`, under the original public budget) gives membership in the final in-flight list. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativeEntropyRun (Outcome)

/-- Monotonicity of the all-admitted-tests property (local copy of the top module's `onTests_mono`). -/
private theorem peer_onTests_mono (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (transcript : List PqxdhDeploymentInterface.Entry) (property other : PqxdhDeploymentInterface.Handle → Prop)
    (held : RegistrationNativeLorCanonical.OnTests crypto wire serverKeyId transcript property)
    (implies : ∀ handle, property handle → other handle) :
    RegistrationNativeLorCanonical.OnTests crypto wire serverKeyId transcript other :=
  fun before entry after handle left right split query admitted =>
    implies handle (held before entry after handle left right split query admitted)

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Peer-handle case of the STEP-V2 §5 target on actual runs: under the original public budget, on every World-run outcome of the decorated known client (any codec, route and initial World) whose native LR observer at `setup.source.crypto` and the canonical concrete wire is true, every admitted test handle that is a Server peer handle has a most recent install whose Key is an atom Key received in the final entry state. -/
theorem ghost_peer_final {Reader Response : Type}
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (w₀ : World n)
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool) (winning : Bool)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished)
    (hit : RegistrationNativeLorRecordSecurity.observer setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
      budget filter guess target winning finished.2.1 = true) :
    RegistrationNativeLorCanonical.OnTests setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
      finished.2.1.2.ledger.transcript (fun handle => ∀ keyId, handle = .peer keyId →
        ∃ install, finished.2.2.2.find? (fun install => decide (install.handle = handle)) = some install ∧
          install.key.word = .atom ∧ install.key ∈ finished.2.2.1.entry.inFlight) := by
  have bare : some finished ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId target) := by
    have projected : r.1 ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl
        setup codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId target)).run' w₀) := by
      rw [StateT.run'_eq, support_map]
      exact ⟨r, supported, rfl⟩
    rw [← reached]
    exact support_simulateQ_run'_subset _ _ _ projected
  have consistent := (ghost_build_cap configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    bounded target setup.source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
    filter guess winning finished bare hit).1
  have ledger : finished.2.1.2.ledger.transcript = finished.2.1.2.transcript.map RegistrationNativeInterface.Entry.erase :=
    consistent
  obtain ⟨session, ⟨raw, scanned⟩, -, tests⟩ := observer_tests setup.source.crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire) serverKeyId
    budget filter guess target winning finished.2.1 hit
  obtain ⟨initial, prepared, -, drawn, token, birth⟩ := ghost_token_birth_bridge configuration bounds first second budget
    previous ensureInit identityIndex serverKeyId codec route target w₀ r supported finished reached
  obtain ⟨w, peer⟩ := ghost_peer_bridge configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route target w₀ r supported finished reached
  have anchored := ghost_work_anchored configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    bounded target (some finished) bare finished.1 finished.2.1 finished.2.2 rfl
  refine peer_onTests_mono _ _ _ _ _ _ tests fun handle designated keyId isPeer => ?_
  subst isPeer
  rw [ledger] at designated
  obtain ⟨install, found, member, atom⟩ := peer_half target.1.val prepared.publicKey prepared.challenge setup.source.crypto
    source.verify finished.2.1.2.transcript finished.2.2.1.entry finished.2.2.2 w token peer serverKeyId session.val
    target.2.val raw scanned keyId designated
    (birth_aligned_target budget.create target.2 prepared drawn finished.2.1.2.transcript finished.2.2.1.entry birth)
  exact ⟨install, found, atom, (anchored install member).1⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_peer_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_peer_final
