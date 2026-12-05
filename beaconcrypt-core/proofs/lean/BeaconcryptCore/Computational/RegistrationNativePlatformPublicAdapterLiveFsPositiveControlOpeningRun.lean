-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSelectedRootPrefix
/-! The literal initial-opening and first-KDF normalizers expose the same selected opaque cell before the original commitment, hash and AEAD suffix. Every Rust failure, context gate, marker, local state and persistent reached state remains in the actual computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] openingTranscriptH beaconRecordsH commitment.build_commitment_transcript
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- A parsed original frame and the same reached selected root expose one actual first-direction cell derivation and the unchanged commitment suffix, retaining both original record markers. -/
theorem opening_selected_root_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (selected : before.2.1.1.roots ready.reference = .root)
    (parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context)) :
    ∃ receive : RatchetChain,
      ((((openingInitialH setup wire ready).run owners).run environment).run before) =
        (let reachedEnvironment : EnvH := {environment with recordRequests :=
            (environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.initialKdf
              ⟨(RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).root.bytes,
                ratchet.INITIAL_RATCHET_INFO⟩)]) ++
              [RegistrationWorldAgreement.recordCall (.ratchetKdf (RawCtxChainSend.nativeRequest receive))]}
        do
          let derived ← chainStep (.serverToBeacon, .lineage 0)
          let pending := PqxdhServerAuthBeaconFirstOpening.opening
            (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 0) derived.1 derived.2 context
          match openingTranscriptH pending derived.2 with
          | .fail error => pure (((.fail error, owners), reachedEnvironment), before)
          | .div => pure (((.div, owners), reachedEnvironment), before)
          | .ok transcript =>
            ((((simulateQ (beaconRecordsH setup wire)
              (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript)).run owners).run
                reachedEnvironment).run before)) := by
  obtain ⟨send, receive, initial⟩ := opening_initial_run setup wire ready owners environment before
  let afterInitial : EnvH := {environment with recordRequests := environment.recordRequests ++
    [RegistrationWorldAgreement.recordCall (.initialKdf
      ⟨(RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).root.bytes, ratchet.INITIAL_RATCHET_INFO⟩)]}
  obtain ⟨transcript, kdf⟩ := opening_kdf_run setup wire ready
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready) send receive context owners afterInitial before
  have chains : initialChainsH setup.source (before.2.1.1.roots ready.reference) =
      some ((.serverToBeacon, .lineage 0), (.beaconToServer, .lineage 0)) :=
    (congrArg (initialChainsH setup.source) selected).trans rfl
  refine ⟨receive, ?_⟩
  rw [initial, parsed]
  simp only [continueOpenH]
  rw [kdf]
  rw [opening_cell_run]
  simp only [chains]
  rfl


/-- Interpreting the literal opaque cell step advances only its indexed chain coordinate and returns the actual world's full retained material. -/
theorem chain_step_world_run
    (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl sourceCrypto world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      (chainStep (direction, .lineage index)) =
      pure ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (PqxdhOrderedChainHybrids.material (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt
          sourceCrypto (world.start direction) (world.cells direction) index))) := by
  let service := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl sourceCrypto world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  have routed : (service ∘ₛ lineageCells direction) (.step index) =
      pure (PqxdhOrderedChainHybrids.material (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt
        sourceCrypto (world.start direction) (world.cells direction) index)) := by
    exact QueryImpl.simulateQ_add_query_left _ _ _
  rw [chainStep, simulateQ_map, ← QueryImpl.simulateQ_compose]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
  change (Prod.map (fun next => (direction, next)) id <$> ((service ∘ₛ lineageCells direction) (.step index) >>= fun value =>
    pure (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage (index + 1), RawCtxFreshChainCut.concreteMaterial value))) = _
  rw [routed]
  rfl

/-- Both actual control-world directions return the same explicit first material while retaining the distinct opaque next coordinate; this does not realize or reveal any protected chain. -/
theorem control_first_chain_step_run
    (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (selected direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl sourceCrypto (controlWorld selected) stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      (chainStep (direction, .lineage 0)) =
      pure ((direction, .lineage 1), RawCtxFreshChainCut.concreteMaterial (controlWord 1, List.Vector.replicate 12 0)) := by
  rw [chain_step_world_run]
  have material : PqxdhOrderedChainHybrids.material (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt
      sourceCrypto ((controlWorld selected).start direction) ((controlWorld selected).cells direction) 0) =
      (controlWord 1, List.Vector.replicate 12 0) := by
    by_cases same : direction = selected
    · simp only [controlWorld, same, ite_true, RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt, List.getD_cons_zero]
      exact congrArg Prod.fst (controlCell_slots 1)
    · simp only [controlWorld, same, ite_false, RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt, List.getD_cons_zero]
      exact congrArg Prod.fst (controlCell_slots 1)
  rw [material]


/-- The actual first uncached opening's original commitment transcript has sequence one and a successful source builder, for arbitrary real material/context and distinct opaque chains. -/
theorem first_opening_transcript_total (send receive next : ChainH)
    (material : RatchetMaterial) (context : record.OpenFrameContext) :
    ∃ transcript, openingTranscriptH
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) material = .ok transcript := by
  obtain ⟨transcript, built⟩ := BeaconcryptCore.PanicFreedom.build_commitment_transcript_ok
    material.key.bytes material.nonce.bytes context.associated_data context.tag 1#u64 context.sender_kid
  have sequence : RawCtxInterpretedOpening.sequence
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) = .ok 1#u64 := rfl
  refine ⟨transcript, ?_⟩
  rw [openingTranscriptH, sequence]
  exact built


/-- Under the actual chosen eager world, selected-root opening reaches its original commitment suffix with the genuine first material and both entered KDF markers. Hash/match/AEAD/install success is deliberately not an input or a conclusion of this computation equality. -/
theorem control_opening_commitment_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (selected : before.2.1.1.roots ready.reference = .root)
    (parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context)) :
    let material := RawCtxFreshChainCut.concreteMaterial (controlWord 1, List.Vector.replicate 12 0)
    let pending := PqxdhServerAuthBeaconFirstOpening.opening
      (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 0) (.serverToBeacon, .lineage 1) material context
    let service := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl setup.source (controlWorld direction) stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
    ∃ (receive : RatchetChain) (transcript : commitment.CommitmentTranscript),
      openingTranscriptH pending material = .ok transcript ∧
      simulateQ service ((((openingInitialH setup wire ready).run owners).run environment).run before) =
        simulateQ service
          ((((simulateQ (beaconRecordsH setup wire)
            (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment ready pending transcript)).run owners).run
              {environment with recordRequests :=
                (environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.initialKdf
                  ⟨(RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).root.bytes,
                    ratchet.INITIAL_RATCHET_INFO⟩)]) ++
                  [RegistrationWorldAgreement.recordCall (.ratchetKdf (RawCtxChainSend.nativeRequest receive))]}).run before) := by
  dsimp only
  obtain ⟨receive, opened⟩ := opening_selected_root_run setup wire ready context owners environment before selected parsed
  obtain ⟨transcript, built⟩ := first_opening_transcript_total
    (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 0) (.serverToBeacon, .lineage 1)
    (RawCtxFreshChainCut.concreteMaterial (controlWord 1, List.Vector.replicate 12 0)) context
  refine ⟨receive, transcript, built, ?_⟩
  rw [opened]
  dsimp only
  rw [simulateQ_bind, control_first_chain_step_run, pure_bind]
  rw [built]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_selected_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.opening_selected_root_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_step_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.chain_step_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_chain_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_chain_step_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_opening_transcript_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_opening_transcript_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_opening_commitment_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_opening_commitment_run
