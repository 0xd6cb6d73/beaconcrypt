-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame
/-! The literal current Init publication uses only fresh phase tags and credential fields. Earlier completed applications are never consulted by signing, encoding, phase updates or native World requests. The proof includes all Rust resumes, encoder failures and repeated-bundle refusals. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication (phase nativeOwner)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame
open RegistrationWorldAgreementCompiler (EnvState)
variable {source : RegistrationNativeMldsa.Source} {Auxiliary A E : Type}
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {n : Nat} {KemSK I : Type} {base : OracleSpec I}

/-- The actual native phase setter commutes with the application quotient for every new non-established phase. -/
theorem phase_frame
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (index : Nat) (next : RegistrationNativeBeaconFrontend.Phase) (fixed : phase next = next) :
    Frame (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.updatePhase (mldsaSource := source) (Auxiliary := Auxiliary) index next)) := by
  have translated : RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.updatePhase (mldsaSource := source) (Auxiliary := Auxiliary) index next) =
      (modify (fun owners : Owners source => match owners[index]? with
        | none => owners
        | some current => owners.set index { current with phase := next }) : M source Auxiliary m Unit) := by
    funext owners env
    rfl
  rw [translated]
  apply modify_frame
  intro owners
  unfold project
  simp only [List.getElem?_map]
  cases found : owners[index]? with
  | none => simp only [Option.map_none]
  | some current => simp only [Option.map_some, List.map_set, nativeOwner, fixed]

/-- The original stateful source encoder is lifted beneath owner storage and cannot inspect its retained application. -/
theorem encoder_frame
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (view : registration.InitView) :
    Frame (RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := Auxiliary) writer view) :=
  lift_frame _

noncomputable def complete
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (supplied : Option PqxdhJointGapDh.ScalarBytes) :
    M source Auxiliary m (RustM (Option (alloc.vec.Vec U8))) := do
  let oneTime ← match supplied with
    | some scalar => pure scalar
    | none =>
        RegistrationNativePlatformGenericBundle.liftLegacy implementation
          (RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar)
  let published ← RegistrationNativePlatformBeaconPublication.begin
    (fun query => RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
    (RegistrationNativePlatformGenericBundle.encoderWith writer) ⟨owner.pin.binding⟩
    (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
    RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
    let _ ← RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
    pure (.ok (some finished.encoded))

/-- Every actual admitted Init publication branch preserves the source quotient, including rejection and failed encoding. -/
theorem complete_frame
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (supplied : Option PqxdhJointGapDh.ScalarBytes) :
    Frame (complete (Auxiliary := Auxiliary) implementation writer setup index owner supplied) := by
  unfold complete
  cases supplied <;> apply bind_frame
  all_goals try first | exact sample_frame implementation _ | exact pure_frame _
  all_goals
    intro oneTime
    apply bind_frame
    · exact publication_frame _ _ (fun query => outgoing_frame implementation setup index owner query)
        (fun view => encoder_frame writer view) _ _ _ _
    · intro published
      cases published with
      | fail error | div => exact pure_frame _
      | ok result => cases result with
        | Err previous => exact pure_frame _
        | Ok finished =>
          exact bind_frame _ _ (phase_frame implementation index (.initSent finished.pending oneTime) rfl) (fun _ =>
            bind_frame _ _ (effect_frame implementation _) (fun _ => pure_frame _))

def coins : RegistrationNativeBeaconFrontend.Phase → Option (Option PqxdhJointGapDh.ScalarBytes)
  | .fresh => some none
  | .freshWithCoins scalar => some (some scalar)
  | _ => none

noncomputable def visit
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) : M source Auxiliary m (RustM (Option (alloc.vec.Vec U8))) :=
  match coins owner.phase with
  | none => pure (.ok none)
  | some supplied => complete implementation writer setup index owner supplied

omit [LawfulMonad m] in
private theorem visit_unchanged
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    visit (Auxiliary := Auxiliary) implementation writer setup index (nativeOwner owner) = visit implementation writer setup index owner := by
  cases owner with
  | mk pin identity scalar prekeyPublic kemHandle kemPublic worldOwner beforePhase history =>
    cases beforePhase <;> rfl

private theorem visit_frame
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    Frame (visit (Auxiliary := Auxiliary) implementation writer setup index owner) := by
  unfold visit
  cases chosen : coins owner.phase with
  | none => exact pure_frame _
  | some supplied => exact complete_frame implementation writer setup index owner supplied

private theorem lookup_frame
    (index : Nat) (missing : A) (action : RegistrationNativeBeaconFrontend.Owner source → M source Auxiliary m A)
    (framed : ∀ owner, Frame (action owner)) (unchanged : ∀ owner, action (nativeOwner owner) = action owner) :
    Frame (do let owners ← get; match owners[index]? with | none => pure missing | some owner => action owner) := by
  intro owners env
  simp only [StateT.run_bind, StateT.run_get, pure_bind, project, List.getElem?_map]
  cases found : owners[index]? with
  | none => simp only [Option.map_none, StateT.run_pure, map_pure]; rfl
  | some owner =>
    simp only [Option.map_some, unchanged]
    exact framed owner owners env

/-- The complete literal current bundle callback preserves the application quotient for every owner and all actual phase/refusal/signing/encoder branches. -/
theorem bundle_frame
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    Frame (RegistrationNativePlatformGenericBundle.bundle implementation setup source
      (RegistrationNativePlatformGenericBundle.encoderWith writer) index : M source Auxiliary m _) := by
  have equation : RegistrationNativePlatformGenericBundle.bundle implementation setup source
      (RegistrationNativePlatformGenericBundle.encoderWith writer) index =
      ((do let owners ← get; match owners[index]? with
        | none => pure (.ok none)
        | some owner => visit implementation writer setup index owner) : M source Auxiliary m (RustM (Option (alloc.vec.Vec U8)))) := by
    unfold RegistrationNativePlatformGenericBundle.bundle
    apply bind_congr
    intro owners
    cases found : owners[index]? with
    | none => rfl
    | some owner =>
      cases owner with
      | mk pin identity scalar prekeyPublic kemHandle kemPublic worldOwner beforePhase history =>
        cases beforePhase <;> simp only [visit, coins, complete]
        all_goals
          apply bind_congr
          intro oneTime
          apply bind_congr
          intro published
          cases published with
          | fail error | div => rfl
          | ok result => cases result <;> rfl
  rw [equation]
  simpa only [bind_pure] using
    (lookup_frame index (.ok none) _ (visit_frame implementation writer setup index) (visit_unchanged implementation writer setup index))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.phase_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.phase_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.encoder_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.encoder_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.complete_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.complete_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.bundle_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.bundle_frame
