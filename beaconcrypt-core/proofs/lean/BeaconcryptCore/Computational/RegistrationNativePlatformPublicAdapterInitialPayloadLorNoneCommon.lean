-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun
/-! Common law of the no-slot component of the initial-payload left-or-right proof.

The slot partition (`LorSlots`) splits the hidden game by the private tracker that records which initial-key slot the challenge Build used. Its `none` component keeps the runs in which the public result is an eligible frozen challenge at target `t` and the tracker recorded no slot. `LorIdealRun.guardNone` is the view of that component: the public result of such a run, and `none` for every other run. `none_common` proves that this view has the same law under both challenge bits, on the slot partition's own run `LorSlots.run` with the real initial-key materials (no CTX replacement).

The proof has three steps.
- `LorSlots.run` draws the challenger prefix and the material table and then runs `LorSlotLaw.reference`, which is the flagged reference run `LorProtectionReference.flagged` with its private success flag dropped (`flagged_reference`).
- On every supported outcome of the flagged run, a frozen eligible challenge with no recorded slot has its flag down (`LorProtection.none_refused`, the protection corollary). So the no-slot view equals the same view in which every run with a raised flag is blanked (`view_blank`).
- The attacker phase of the flagged run is the flattened flagged family of `LorNoneCommonFamily` (`family_run`), and the blanked view is a function of its flag-blanked, ledger-forgetting projected outcome (`blank_factor`). `LorNoneCommonFamily.family_common` shows that this outcome has the same law under both bits: before the challenge both runs are equal, the challenge preparation of the two equal-length alternatives is the same, a challenge Build with an answered material demand raises the flag and is blanked, and a challenge Build without one returns the Server's previous control state and retains no application. The startup and every other draw take no bit.

Premises: the drawn challenger prefix is quantified internally; the theorem takes the per-publication `InitialPayloadInterface.Respects` budget of the protection corollary and the configuration resources `Conversion view` and `AeadLength` of the slot partition, at the concrete wire, route and packet writer of the protection corollary. There is no cryptographic, success, probability or execution premise and no loss term. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)

/-- The no-slot view with every raised-flag outcome blanked. -/
noncomputable def blank {A : Type} {n : Nat} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (t : Target budget) (o : Option (PublicResult A × Ghost n)) : Option (PublicResult A) :=
  o.bind fun value => if value.2.2 = true then none else
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone crypto wire budget t (some (value.1, value.2.1))

section Main
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget)

local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "packetWriter" => RegistrationNativePlatformConcreteSource.writer reservePackets

local notation "FLAGGED" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged setup checks wire route source
  ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter bounds

/-- On the support of the flagged run, the no-slot view of the erased outcome is the blanked view: a frozen eligible challenge without a recorded slot never has its flag raised. -/
theorem view_blank (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (bit : Bool) (p : Prefix KemSK) (drawn : p ∈ support (draw setup budget t))
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    (fun o => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone setup.source.crypto canonical budget t
        (Option.map (Prod.map id Prod.fst) o)) <$> FLAGGED bit adversary previous budget t p materials =
      blank setup.source.crypto canonical budget t <$> FLAGGED bit adversary previous budget t p materials := by
  simp only [map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun o member => ?_
  rcases o with _ | ⟨result, tracker, flag⟩
  · rfl
  · simp only [Function.comp_apply]
    congr 1
    cases flag with
    | false => rfl
    | true =>
      show RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone setup.source.crypto canonical budget t
          (some (result, tracker)) = none
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone
      simp only [Option.bind_some]
      split_ifs with frozen
      · have down := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.none_refused setup checks source ensureInit
          identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets bounds bit
          adversary previous budget t p drawn bounded materials (fun _ _ => true) false (result, (tracker, true)) member
          (by rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_false]; exact frozen.1) frozen.2
        exact absurd down (fun equal => Bool.noConfusion equal)
      · rfl

omit primitive in
/-- The blanked view of a flagged attacker-phase outcome is a function of the flag-blanked, ledger-forgetting projected outcome of the flattened family. -/
private theorem blank_factor {n : Nat} {ProviderState P : Type} {mldsa : RegistrationNativeMldsa.Source}
    (publication : RegistrationNativeExperiment.Public)
    (work : ProbComp (A × (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor × (RegistrationNativeLedger.State ×
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.FlagState n KemSK ProviderState P mldsa)))) :
    blank setup.source.crypto canonical budget t <$>
        ((fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication result.1,
          result.2.2)) <$>
          ((fun result => (((result.1, result.2.1), result.2.2.1), result.2.2.2)) <$> work)) =
      (fun observed => observed.bind fun value =>
          RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone setup.source.crypto canonical budget t
            (some (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult (publication, (value.1, value.2.1)),
              value.2.2.2.2.1))) <$>
        (maskOut RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.bad <$>
          Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.project <$> work) := by
  simp only [Functor.map_map]
  congr 1
  funext result
  rcases result with ⟨answer, monitor, ledgerState, state, tracker, flag⟩
  cases flag <;> rfl

/-- Common law of the blanked no-slot view of the flagged run: for every challenger prefix and material table, both challenge bits give the same law. -/
theorem flagged_common (bit : Bool) (p : Prefix KemSK) (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    blank setup.source.crypto canonical budget t <$> FLAGGED bit adversary previous budget t p materials =ᵈ
      blank setup.source.crypto canonical budget t <$> FLAGGED false adversary previous budget t p materials := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged
  simp only [map_bind]
  refine EvalDistEq.bind_right _ fun initialized => ?_
  rcases initialized with ⟨_ | started, reached⟩
  · exact EvalDistEq.refl _
  · dsimp only
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_run,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_run, blank_factor, blank_factor]
    refine EvalDistEq.map ?_ _
    cases bit with
    | false => exact EvalDistEq.refl _
    | true => exact (RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_common _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- Common law of the no-slot component: the no-slot view `LorIdealRun.guardNone` of the slot partition's run has the same law under both challenge bits, with the real initial-key materials. -/
theorem none_common (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone setup.source.crypto canonical budget t <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run setup checks wire route source ensureInit identityIndex serverKeyId
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds bit adversary
          previous budget t =ᵈ
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.guardNone setup.source.crypto canonical budget t <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run setup checks wire route source ensureInit identityIndex serverKeyId
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter placeholder bounds false adversary
          previous budget t := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.run
  simp only [map_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun p drawn => ?_
  refine EvalDistEq.bind_right _ fun materials => ?_
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged_reference setup checks wire route source
      ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter
      placeholder bounds bit adversary previous budget t converted length p materials,
    ← RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged_reference setup checks wire route source
      ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter
      placeholder bounds false adversary previous budget t converted length p materials, Functor.map_map, Functor.map_map]
  have toEq : ∀ {Z : Type} {x y : ProbComp Z}, x = y → x =ᵈ y := fun equal => equal ▸ EvalDistEq.refl _
  exact (toEq (view_blank setup checks source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper reservePackets bounds adversary previous budget t bounded bit p drawn materials)).trans
    ((flagged_common setup checks source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper reservePackets bounds adversary previous budget t bit p materials).trans
    (toEq (view_blank setup checks source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper reservePackets bounds adversary previous budget t bounded false p drawn materials)).symm)

end Main

#guard_full_output_values none_common includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.none_refused, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.tracker_some, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged_reference, RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_common, RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonFamily.family_run, RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.typed_masked, RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommonBuild.masked_build, RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.targetEvent_false]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.blank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.blank

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.view_blank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.view_blank

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.flagged_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.flagged_common

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.none_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNoneCommon.none_common
