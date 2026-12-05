-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend
/-! Source-side restoration of the actual eager demand reply. The executable masked demand omits all initial key32 cells; only this source proof reconstruction receives the completed private material table. Every alias, known-cache branch and refusal is retained. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand (State demand known reserve embed)
open PqxdhDeploymentHiddenLayout (Material)
variable {n : Nat}
attribute [local irreducible] PqxdhServerAuthKeySchedule.fromRoot RegistrationNativeRelatedRoot.nativeRoot

/-- This function is source-only reconstruction, not an executable client parameter. -/
def restore (materials : Slot n → Material) : Choice n → RegistrationNativePairedChoice.Choice n
  | .known output => .known output
  | .hidden reference => .hidden ⟨reference.slot, ((materials reference.slot).1, reference.nonce)⟩

/-- The actual eager source demand returns exactly the private table cell at the emitted reference. The complete source table and all other state survive every branch. -/
theorem demand_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (input : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (materials : Slot n → Material) (message : Message) (before : State n) :
    (RegistrationNativeSelectiveHiddenService.demand source input inside candidate message).run (embed materials before) =
      (fun result => (result.1.map (restore materials), embed materials result.2)) <$>
        (demand source input inside candidate (fun slot => (materials slot).2) message).run before := by
  cases prepared : before.prepared message with
  | false =>
    simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
      RegistrationNativeHiddenService.demand, demand, embed, prepared, StateT.run,
      Bool.false_eq_true, ite_false, map_pure, Option.map_none]
  | true =>
    cases realized : input message with
    | none =>
      simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
        RegistrationNativeHiddenService.demand, demand, embed, prepared, StateT.run,
        ite_true, realized, map_pure, Option.map_none]
    | some bytes =>
      cases other : inside bytes && !(RegistrationNativeSelectiveHiddenService.selected inside candidate bytes) with
      | true =>
        cases cached : before.known bytes <;>
          simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.known,
            demand, known, embed, prepared, StateT.run, ite_true, realized, other,
            cached, Functor.map_map, map_pure, Option.map_some,
            restore]
      | false =>
        cases chosen : RegistrationNativeSelectiveHiddenService.selected inside candidate bytes with
        | false =>
          have outside : inside bytes = false := by
            simpa only [chosen, Bool.not_false, Bool.and_true] using other
          simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
            RegistrationNativeHiddenService.demand, demand, embed, prepared, StateT.run,
            ite_true, realized, chosen, outside, Bool.false_and, Bool.false_eq_true, ite_false,
            map_pure, Option.map_some, restore]
        | true =>
          cases found : before.slots bytes with
          | some slot =>
            simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
              RegistrationNativeHiddenService.demand, demand, embed, prepared, StateT.run,
              ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
              RegistrationNativeHiddenService.reserve, reserve, found, RegistrationNativeHiddenService.material,
              map_pure, Option.map_some, restore]
          | none =>
            by_cases room : before.next < n
            · simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
                RegistrationNativeHiddenService.demand, demand, embed, prepared, StateT.run,
                ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
                RegistrationNativeHiddenService.reserve, reserve, found, room,
                dite_true, RegistrationNativeHiddenService.material, map_pure, Option.map_some,
                restore]
            · simp only [RegistrationNativeSelectiveHiddenService.demand, RegistrationNativeSelectiveHiddenService.onHidden,
                RegistrationNativeHiddenService.demand, demand, embed, prepared, StateT.run,
                ite_true, realized, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, chosen,
                RegistrationNativeHiddenService.reserve, reserve, found, room, dite_false,
                map_pure, Option.map_none]

/-- Reconstructing this source-only table agrees exactly with the common selected-component choice restoration. -/
theorem restore_selected (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (key : CtxRomAuth.CtxKey)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (choice : Choice n) :
    restore (fun slot => ((if slot.val = selectedSlot then key else knownKeys slot.val), nonces slot)) choice =
      match choice with
      | .known output => .known output
      | .hidden reference => .hidden ⟨reference.slot,
          ((if reference.slot.val = selectedSlot then key else knownKeys reference.slot.val), reference.nonce)⟩ := by
  cases choice <;> rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The literal current eager backend material callback returns the same restored private source reply while the executable callback emits only its masked reference. No successful-reply premise is used. -/
theorem backend_demand {ι KemSK ProviderState : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : beaconcrypt_core.registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (materials : Slot n → Material) (message : Message)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) :
    (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider
      (.inl (.inr (.inl (.inl message))))).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before) =
      (fun result => (result.1.map (restore materials),
        RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials result.2)) <$>
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider
            (fun slot => (materials slot).2) (.inr message)).run before := by
  have actual := congrArg (fun computation =>
    (fun result => (result.1, ({ (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before).1
      with keys := result.2.1 }, result.2.2))) <$>
      simulateQ PqxdhRecordLiftInterface.effectLift computation)
    (demand_source setup.source (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
      (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar)))
      candidate materials message before.keys)
  simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onKeys,
    RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys,
    RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed,
    embed, StateT.run, simulateQ_map, Functor.map_map] at actual ⊢
  convert actual using 1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.demand_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.demand_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.restore_selected' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.restore_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.backend_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.backend_demand
