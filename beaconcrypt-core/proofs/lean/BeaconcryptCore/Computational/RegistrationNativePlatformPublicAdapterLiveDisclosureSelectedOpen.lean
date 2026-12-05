-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
import BeaconcryptCore.Computational.RawCtxSelectedOpenConsumer
/-! Actual ordinary opening callbacks use the existing selected/known scalar CTX service with the same current source hash cache. The original optional plaintext is returned before the source driver's single finish; all source frame/admission facts precede that optional reply. Only native counters and added CTX histories are projected, and no static writer or successful-opening premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RawCtxSelectedMessageKey (Slot interpret)
variable {P E : Type}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl


/-- The literal dynamic native receive embedding has exactly the existing source KDF/hash/open interpretation; no writer branch can occur. -/
theorem source_native (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source setup reserve ∘ₛ RawCtxMixedOwner.receiveLift =
      RawCtxSharedPrimitive.nativeImpl setup.crypto (RawCtxSourceHkdf.kdfImpl setup (Auxiliary := P)) := by
  funext selected before
  rcases selected with request | (bytes | input)
  all_goals simp only [QueryImpl.apply_compose, RawCtxMixedOwner.receiveLift, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source]
  all_goals simp [RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter, QueryImpl.apply_compose,
    RawCtxSharedPrimitive.nativeImpl, RawCtxSharedPrimitive.openingImpl, RawCtxSourceHkdf.kdfImpl,
    StateT.run, pure_apply, bind_pure_comp, Functor.map_map]

/-- The actual current native opening uses the scalar selected/known key-free service on its original source raw context. Rejection, absence and accepted plaintext all preserve the same complete source cache and P. -/
theorem actual_client {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (slot : Nat) (read : RawCtxReceive.FrameDecoder) (expected : U64) (key : PqxdhSecretInputKdf.RootOutput)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedOpening.Opening RatchetChain RatchetChain Slot RawCtxWholeOwner.OpenContext)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (before : SourceState)
    (nonempty : pending.context.raw.isEmpty = false) (decoded : read pending.context.raw = some pending.context.frame)
    (valid : RawCtxReceive.ValidFrame expected pending.context.associatedData pending.context.frame)
    (prepared : RawCtxInterpretedOpening.sequence pending = .ok pending.context.frame.sequence)
    (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload pending.context.frame.payload = some slices) :
    (fun result => (result.1.1, result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RawCtxMixedOwner.receiveLift
          (RawCtxSourceOpen.ownerAdapter (.inr (RawCtxInterpretedOpening.toNative
            (RawCtxInterpretedOpening.mapOpening (interpret key) pending)))))).run (counts, before.cache)).run previous =
      (fun result => (result.1, previous, result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) setup.source.crypto key)
          (RawCtxSelectedOpenConsumer.service slot read expected pending)).run before := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_program setup codec reserve
    (simulateQ RawCtxMixedOwner.receiveLift
      (RawCtxSourceOpen.ownerAdapter (.inr (RawCtxInterpretedOpening.toNative
        (RawCtxInterpretedOpening.mapOpening (interpret key) pending))))) (previous, (counts, before.cache))
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten] at actual
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinaryProject, Functor.map_map, Prod.map, id_eq] at actual
  conv at actual =>
    rhs
    rw [← QueryImpl.simulateQ_compose, source_native]
  exact actual.trans (RawCtxSelectedOpenConsumer.service_source slot read expected key setup.source.crypto
    (RawCtxSourceHkdf.kdfImpl setup.source) pending previous before nonempty decoded valid prepared slices parsed)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen.source_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen.actual_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOpen.actual_client
