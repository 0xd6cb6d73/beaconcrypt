-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete
/-! The warm source journal uses exactly the material table of the actual eager demand service. Restoring a masked source reply derives the selected/known key from that constructed table, including aliases and refused requests; the executable client receives no selected cell. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

def table (selectedSlot : Nat) (key : CtxKey) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce) :
    Slot n → PqxdhDeploymentHiddenLayout.Material :=
  fun slot => ((if slot.val = selectedSlot then key else knownKeys slot.val), nonces slot)

/-- Restoring the source reply reads exactly the selected/known cell of its constructed eager table, with no key equality or successful-demand premise. -/
theorem restore_choice (selectedSlot : Nat) (key : CtxKey) (knownKeys : Nat → CtxKey)
    (nonces : Slot n → CtxNonce) (choice : Choice n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.restore (table selectedSlot key knownKeys nonces) choice =
      RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice := by
  cases choice <;> rfl

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (selectedSlot : Nat) (key : CtxKey) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)

/-- The literal eager source demand returns the same full material reply as source restoration of its masked actual callback. Complete inputs may alias and all known/cache/refusal branches remain actual. -/
theorem native_demand (message : RegistrationNativeRelatedFamily.Message)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) :
    (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider
      (.inl (.inr (.inl (.inl message))))).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed (table selectedSlot key knownKeys nonces) before) =
      Prod.map (Option.map (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys)) id <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.actual setup wire sign seed scalar candidate provider (.inr message)).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed (table selectedSlot key knownKeys nonces) before) := by
  have full := RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.backend_demand setup wire sign seed scalar candidate provider
    (table selectedSlot key knownKeys nonces) message before
  have masked := RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.query_source setup wire sign seed scalar candidate provider
    (table selectedSlot key knownKeys nonces) (.inr message) before
  rw [← masked]
  have restored : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource.restore (table selectedSlot key knownKeys nonces) =
      RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys :=
    funext (restore_choice selectedSlot key knownKeys nonces)
  rw [restored] at full
  simpa only [Functor.map_map, Prod.map, id_eq] using full


noncomputable def actualDemand (message : RegistrationNativeRelatedFamily.Message) :
    StateT (Source n KemSK ProviderState) ProbComp (Option (RegistrationNativePairedChoice.Choice n)) := fun before =>
  (fun result => (result.1.1, (result.1.2,
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2.2 with cache := result.2.primitive.2 })))) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route)
      ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider
        (.inl (.inr (.inl (.inl message))))).run before.1)).run (restore before.2.1 before.2.2.cache)

/-- The actual complete warm eager material service yields exactly the full source choice restored from its masked reply, on the same actual World/cache and complete operational journal, without a caller material correspondence. -/
theorem source_demand (message : RegistrationNativeRelatedFamily.Message) (before : State n KemSK ProviderState) :
    (actualDemand setup codec route wire sign seed scalar candidate provider message).run
      (embed (table selectedSlot key knownKeys nonces) before) =
      Prod.map (Option.map (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys)) id <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider (.inr message)).run
          (embed (table selectedSlot key knownKeys nonces) before) := by
  let start := embed (table selectedSlot key knownKeys nonces) before
  have native := native_demand setup wire sign seed scalar candidate provider selectedSlot key knownKeys nonces message before.1.1
  have mapped := congrArg (fun work =>
    (fun result => (result.1.1, (result.1.2,
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2,
        { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase start.2.2 with cache := result.2.primitive.2 })))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route) work).run (restore start.2.1 start.2.2.cache)) native
  simp only [actualDemand, RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual,
    StateT.run, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, start, embed] at mapped ⊢
  convert mapped using 1
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.restore_choice' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.restore_choice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.native_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.native_demand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand
