-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishRun

/-! Project the original admitted Bundle publication at the same owner index. The outgoing signing history, literal hash requests and stateful encoder are retained; hidden established owners outside that index keep their exact prior views. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual chronological signature append retains every other owner coordinate. -/
def bundleViewedEd (message : Pqxdh.Bytes) (signature : PqxdhEd25519EufCma.Ed25519Signature) (owner : OwnerViewType n source P) : OwnerViewType n source P :=
  (owner.1, owner.2.1, owner.2.2.1, owner.2.2.2.1, owner.2.2.2.2.1, owner.2.2.2.2.2.1,
    owner.2.2.2.2.2.2.1, owner.2.2.2.2.2.2.2.1, owner.2.2.2.2.2.2.2.2 ++ [.signed message signature])

/-- Appending the actual signature history commutes with the owner application projection. -/
theorem bundle_owner_ed_view (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (message : Pqxdh.Bytes) (signature : PqxdhEd25519EufCma.Ed25519Signature) :
    beaconOwnerView direction position before {owner with edHistory := owner.edHistory ++ [.signed message signature]} =
      bundleViewedEd (n := n) (source := source) (P := P) message signature (beaconOwnerView direction position before owner) := rfl

/-- The original outgoing Bundle callback uses the saved identity seed and original request only. -/
noncomputable def erasedBundleOutgoing {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (identity : PqxdhJointIdentity.IdentitySeed) :
    QueryImpl RegistrationBeaconInitExecutor.Spec
      (StateT (List (OwnerViewType n source P)) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)))
  | .inl (.hash request) => StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
      (.inl (.inl (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))))))
  | .inl (.sign _ _ _) => pure .None
  | .inr request => by
      classical
      exact if request.public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys identity).ed25519 then do
        let message := TranscriptAuthParts.absSlice request.message
        let signature := setup.joint.sign identity message
        modify fun owners => match owners[index]? with
          | none => owners
          | some owner => owners.set index (bundleViewedEd (n := n) (source := source) (P := P) message signature owner)
        pure (RegistrationAuthenticationShared.openedBytes (some (signature.toList ++ message)))
      else pure .None

/-- Every actual outgoing Bundle request projects its same reply and whole reached owner list. -/
theorem bundle_outgoing_view {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (direction : Direction) (position : Nat)
    (before : Native n source P) (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    Prod.map id (projectedOwners direction position before) <$>
      (BeaconBundle.outgoing (n := n) (E := E) setup index saved query).run owners =
    (erasedBundleOutgoing (n := n) (source := source) (P := P) (E := E) setup index saved.identitySeed query).run
      (projectedOwners direction position before owners) := by
  cases query with
  | inl query => cases query <;> rfl
  | inr request =>
      classical
      unfold BeaconBundle.outgoing erasedBundleOutgoing
      dsimp only
      split <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure]
      · unfold projectedOwners
        rw [List.getElem?_map]
        cases found : owners[index]? with
        | none => rfl
        | some owner =>
            simp only [Option.map_some, Prod.map_apply, id_eq, List.map_set, bundle_owner_ed_view]
      · rfl

/-- The original Init encoder retains the exact request and every underlying writer effect. -/
def erasedBundleEncoder {E : Type} (view : registration.InitView) :
    StateT (List (OwnerViewType n source P)) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
      (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  StateT.lift (simulateQ RegistrationNativePlatformGenericBundle.writerLift
    (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestExtraction.encodeInit
      (E := E) (m := BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.initPacket view)).run)

/-- Projecting detached owners does not replace or marginalize the original encoder computation. -/
theorem bundle_encoder_view {E : Type} (direction : Direction) (position : Nat) (before : Native n source P)
    (view : registration.InitView) (owners : RegistrationNativeBeaconFrontend.State source) :
    Prod.map id (projectedOwners direction position before) <$>
      (BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK) view).run owners =
      (erasedBundleEncoder (n := n) (source := source) (P := P) (E := E) (KemSK := KemSK) view).run
        (projectedOwners direction position before owners) := by
  simp only [BeaconBundle.encoder, erasedBundleEncoder, StateT.run_lift, map_bind, map_pure]
  rfl

/-- The two original publication callback families form one literal free program. -/
abbrev BundlePublicationSpec := RegistrationBeaconInitExecutor.Spec +
  (registration.InitView →ₒ RustM (core.option.Option (alloc.vec.Vec U8)))

/-- The complete original publication uses only these proved outgoing and exact encoder callbacks. -/
theorem bundle_publication_view {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (direction : Direction) (position : Nat)
    (before : Native n source P) (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    Prod.map id (projectedOwners direction position before) <$>
      (RegistrationNativePlatformBeaconPublication.begin
        (BeaconBundle.outgoing (n := n) (E := E) setup index saved)
        BeaconBundle.encoder control inputs coins pin).run owners =
      (RegistrationNativePlatformBeaconPublication.begin
        (erasedBundleOutgoing (n := n) (source := source) (P := P) (E := E) setup index saved.identitySeed)
        erasedBundleEncoder control inputs coins pin).run (projectedOwners direction position before owners) := by
  let actual : QueryImpl BundlePublicationSpec
      (StateT (RegistrationNativeBeaconFrontend.State source) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)))
    | .inl query => BeaconBundle.outgoing setup index saved query
    | .inr view => BeaconBundle.encoder view
  let erased : QueryImpl BundlePublicationSpec
      (StateT (List (OwnerViewType n source P)) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)))
    | .inl query => erasedBundleOutgoing setup index saved.identitySeed query
    | .inr view => erasedBundleEncoder view
  have transfer {A : Type} (work : OracleComp BundlePublicationSpec A)
      (owners : RegistrationNativeBeaconFrontend.State source) :
      Prod.map id (projectedOwners direction position before) <$> (simulateQ actual work).run owners =
        (simulateQ erased work).run (projectedOwners direction position before owners) := by
    induction work using OracleComp.inductionOn generalizing owners with
    | pure value => rfl
    | query_bind query next ih =>
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
        have step : Prod.map id (projectedOwners direction position before) <$> (actual query).run owners =
            (erased query).run (projectedOwners direction position before owners) := by
          cases query with
          | inl query => exact bundle_outgoing_view setup index saved direction position before query owners
          | inr view => exact bundle_encoder_view direction position before view owners
        rw [← step]
        simp only [bind_map_left]
        apply bind_congr
        intro result
        exact ih result.1 result.2
  let work : OracleComp BundlePublicationSpec _ := RegistrationNativePlatformBeaconPublication.begin
    (fun query => liftM (BundlePublicationSpec.query (.inl query)))
    (fun view => liftM (BundlePublicationSpec.query (.inr view))) control inputs coins pin
  have same := transfer work owners
  simp only [work, RegistrationNativePlatformBeaconPublication.begin_interpret, simulateQ_spec_query, actual, erased] at same
  exact same

/-- Actual successful Bundle publication replaces only the selected phase by its original pending value and scalar. -/
def bundleSetInitSent (index : Nat) (pending : registration.BeaconPending)
    (scalar : PqxdhJointGapDh.ScalarBytes) (owners : List (OwnerViewType n source P)) : List (OwnerViewType n source P) :=
  match owners[index]? with
  | none => owners
  | some owner => owners.set index (owner.1, owner.2.1, owner.2.2.1, owner.2.2.2.1,
      owner.2.2.2.2.1, owner.2.2.2.2.2.1, owner.2.2.2.2.2.2.1, .inl (.initSent pending scalar),
      owner.2.2.2.2.2.2.2.2)

/-- The selected initSent transition carries no completed application and preserves all other owner views. -/
theorem bundle_init_sent_view (direction : Direction) (position index : Nat) (before : Native n source P)
    (pending : registration.BeaconPending) (scalar : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    projectedOwners direction position before (finishPhaseOwners index (.initSent pending scalar) owners) =
      bundleSetInitSent (n := n) (source := source) (P := P) index pending scalar
        (projectedOwners direction position before owners) := by
  unfold projectedOwners finishPhaseOwners bundleSetInitSent
  rw [List.getElem?_map]
  cases found : owners[index]? with
  | none => rfl
  | some owner => simp only [Option.map_some, List.map_set]; rfl

/-- The original owner-only Bundle controller on entering kept owners; every publication and writer outcome remains literal. -/
noncomputable def erasedBundleProgram {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    StateT (List (OwnerViewType n source P)) (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
      (RustM (Option (alloc.vec.Vec U8))) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.ok none)
  | some viewed => match viewedBundleChoice (n := n) (source := source) (P := P) viewed with
    | none => pure (.ok none)
    | some supplied => do
      let saved := disclosureOwner (n := n) (source := source) (P := P) viewed
      let oneTime ← match supplied with
        | some scalar => pure scalar
        | none => simulateQ (fun query => StateT.lift (m := OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
            (.inl (.inl (.inl query)))))) PqxdhJointGapDh.sampleScalar
      let published ← RegistrationNativePlatformBeaconPublication.begin
        (erasedBundleOutgoing setup index saved.identitySeed) erasedBundleEncoder
        ⟨saved.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup saved)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ saved.pin
      match published with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok finished) => do
        modify (bundleSetInitSent (n := n) (source := source) (P := P) index finished.pending oneTime)
        let _ ← StateT.lift ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
          (.inl (.inl (.inr (.advanceOwner saved.worldOwner .initSent)))))
        pure (.ok (some finished.encoded))

/-- The original optional scalar sampler retains its exact draws and transports the same full detached owner list. -/
theorem bundle_coin_view {E A : Type} (direction : Direction) (position : Nat) (before : Native n source P)
    (work : ProbComp A) (owners : RegistrationNativeBeaconFrontend.State source) :
    Prod.map id (projectedOwners direction position before) <$>
      (simulateQ (fun query => StateT.lift (m := OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
        (.inl (.inl (.inl query)))))) work).run owners =
      (simulateQ (fun query => StateT.lift (m := OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
        (.inl (.inl (.inl query)))))) work).run (projectedOwners direction position before owners) := by
  induction work using OracleComp.inductionOn generalizing owners with
  | pure value => rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_lift,
        map_bind, bind_assoc, pure_bind]
      apply bind_congr
      intro value
      exact ih value owners

/-- The complete original owner-only Bundle program factors through entering kept owners without an admission or phase certificate. -/
theorem bundle_program_view {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    Prod.map id (projectedOwners direction position before) <$>
      (BeaconBundle.program (n := n) (source := source) (E := E) setup index).run owners =
      (erasedBundleProgram (n := n) (source := source) (P := P) (E := E) setup index).run
        (projectedOwners direction position before owners) := by
  unfold BeaconBundle.program erasedBundleProgram
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none =>
      simp only [found, projectedOwners, List.getElem?_map, Option.map_none, StateT.run_pure, map_pure]
      rfl
  | some saved =>
      have viewedFound : (projectedOwners direction position before owners)[index]? =
          some (beaconOwnerView direction position before saved) := by
        simp only [projectedOwners, List.getElem?_map, found, Option.map_some]
      rw [viewedFound]
      dsimp only
      rw [bundle_choice_view]
      cases phaseEq : saved.phase <;>
        simp only [bundleChoice, phaseEq, StateT.run_pure, map_pure]
      case initSent => rfl
      case established => rfl
      case aborted => rfl
      all_goals
        have admitted : (bundleChoice saved).isSome = true := by simp only [bundleChoice, phaseEq]; rfl
        rw [bundle_owner_admitted direction position before saved admitted]
        simp only [StateT.run_bind, map_bind]
      case fresh =>
        rw [← bundle_coin_view direction position before]
        simp only [bind_map_left]
        apply bind_congr
        rintro ⟨oneTime, current⟩
        simp only [Prod.map_apply, id_eq]
        rw [← bundle_publication_view setup index saved direction position before]
        simp only [bind_map_left]
        apply bind_congr
        rintro ⟨published, current⟩
        cases published with
        | fail error => simp only [StateT.run_pure, map_pure]; rfl
        | div => simp only [StateT.run_pure, map_pure]; rfl
        | ok result =>
            cases result with
            | Err previous => simp only [StateT.run_pure, map_pure]; rfl
            | Ok finished =>
                change (do
                  let value ← (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
                    (.inl (.inl (.inr (.advanceOwner saved.worldOwner .initSent))))) :
                      OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) _)
                  pure ((.ok (some finished.encoded) : RustM (Option (alloc.vec.Vec U8))), projectedOwners direction position before
                    (finishPhaseOwners index (.initSent finished.pending oneTime) current))) = _
                rw [bundle_init_sent_view]
                rfl
      case freshWithCoins oneTime =>
        rw [← bundle_publication_view setup index saved direction position before]
        simp only [bind_map_left]
        apply bind_congr
        rintro ⟨published, current⟩
        cases published with
        | fail error => simp only [StateT.run_pure, map_pure]; rfl
        | div => simp only [StateT.run_pure, map_pure]; rfl
        | ok result =>
            cases result with
            | Err previous => simp only [StateT.run_pure, map_pure]; rfl
            | Ok finished =>
                change (do
                  let value ← (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
                    (.inl (.inl (.inr (.advanceOwner saved.worldOwner .initSent))))) :
                      OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) _)
                  pure ((.ok (some finished.encoded) : RustM (Option (alloc.vec.Vec U8))), projectedOwners direction position before
                    (finishPhaseOwners index (.initSent finished.pending oneTime) current))) = _
                rw [bundle_init_sent_view]
                rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleViewedEd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleViewedEd

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_owner_ed_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_owner_ed_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleOutgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleOutgoing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_outgoing_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_outgoing_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleEncoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleEncoder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_encoder_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_encoder_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BundlePublicationSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BundlePublicationSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_publication_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_publication_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleSetInitSent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleSetInitSent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_init_sent_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_init_sent_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_coin_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_coin_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_publication_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_coin_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_owner_admitted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleProgram includes [
  BeaconcryptCore.Computational.PqxdhJointGapDh.sampleScalar,
  BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication.begin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleOutgoing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleViewedEd,
  BeaconcryptCore.Refinement.RegistrationInputs.hashBytes,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.openedBytes]
