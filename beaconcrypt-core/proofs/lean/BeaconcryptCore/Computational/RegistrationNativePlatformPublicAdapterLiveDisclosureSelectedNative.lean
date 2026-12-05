-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceive
/-! One complete dynamic native backend retains the same private response lookup across both record directions, with the real current seal/hash/open/writer and P/cache. Its production instance is exactly the actual current native source after projecting counters. Fixed retained tables here are mathematical comparison context, not a replacement of a mutable hybrid's distribution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative
open PqxdhJointKdfGame RawCtxSelectedParentTable
variable {P E : Type}

noncomputable def native (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT (P × CtxRomAuth.CtxRO.QueryCache) ProbComp)
  | .inl request => pure (RawCtxFunctionalFamily.execute prior request)
  | query => RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source source reserve query

/-- The production private response lookup is internally the literal current source primitive interpreter. -/
theorem production (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    native source reserve (PqxdhJointKdf.productionStream source.crypto) =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source source reserve := by
  funext query
  cases query <;> rfl

/-- Every actual seal leaf keeps the same dynamic writer and common hash cache; changing the private response lookup cannot affect this source suffix. -/
theorem sealing (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    native source reserve prior ∘ₛ RegistrationNativePlatformOrdinaryWorldSeal.inject =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source source.crypto reserve := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source_native]
  funext selected
  rcases selected with input | (bytes | frame)
  all_goals simp only [QueryImpl.apply_compose, RegistrationNativePlatformOrdinaryWorldSeal.inject,
    simulateQ_spec_query, native]

/-- Both source KDF and complete send continuation use the same private lookup and the actual stateful source sealer. -/
theorem send (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    (native source reserve prior ∘ₛ RawCtxMixedOwner.sendAdapter) ∘ₛ RawCtxSourceSend.adapter =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native source.crypto reserve prior := by
  funext selected
  cases selected with
  | inl request =>
    simp only [QueryImpl.apply_compose, RawCtxSourceSend.adapter, RawCtxMixedOwner.sendAdapter,
      RawCtxSourceSeal.nativeAdapter, RawCtxMixedOwner.sendLift, simulateQ_spec_query, native,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native]
  | inr pending =>
    have inclusion : RawCtxMixedOwner.sendLift ∘ₛ RawCtxSourceSeal.sealLift =
        RegistrationNativePlatformOrdinaryWorldSeal.inject := by
      funext selected
      rcases selected with input | (bytes | frame)
      all_goals simp only [QueryImpl.apply_compose, RawCtxSourceSeal.sealLift, RawCtxMixedOwner.sendLift,
        RegistrationNativePlatformOrdinaryWorldSeal.inject, simulateQ_spec_query]
    simp only [QueryImpl.apply_compose, RawCtxSourceSend.adapter, bind_pure_comp, simulateQ_map,
      simulateQ_spec_query, RawCtxMixedOwner.sendAdapter, RawCtxSourceSeal.nativeAdapter,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSend.native]
    rw [← QueryImpl.simulateQ_compose RawCtxMixedOwner.sendLift RawCtxSourceSeal.sealLift, inclusion,
      ← QueryImpl.simulateQ_compose, sealing]

/-- The entire receive route keeps its true source KDF reply and all ordinary opening effects, with no writer request or allocator invocation. -/
theorem receive (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    native source reserve prior ∘ₛ RawCtxMixedOwner.receiveAdapter =
      RawCtxFunctionalFamily.native (A := P) source CborRawCanonicalBuild.canonicalWriter prior ∘ₛ RawCtxMixedOwner.receiveAdapter := by
  have primitives : native source reserve prior ∘ₛ RawCtxMixedOwner.receiveLift =
      RawCtxFunctionalFamily.native (A := P) source CborRawCanonicalBuild.canonicalWriter prior ∘ₛ RawCtxMixedOwner.receiveLift := by
    funext query
    rcases query with request | (bytes | input)
    all_goals simp only [QueryImpl.apply_compose, RawCtxMixedOwner.receiveLift, simulateQ_spec_query]
    · rw [RawCtxFunctionalFamily.private_response]
      rfl
    all_goals simp [native, RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source,
      RawCtxFunctionalFamily.native, RawCtxFunctionalFamily.backend, QueryImpl.compose,
      RawCtxServerServices.nativeLift, RawCtxSelectiveKdfFamily.compiler, RawCtxRetainedTable.viewImpl,
      RawCtxProtocolBackend.backend]
    all_goals funext state
    all_goals simp [RawCtxServerServices.backendImpl, RawCtxMixedShared.sharedImpl, RawCtxMixedShared.sharedAdapter,
      RawCtxSharedPrimitive.nativeImpl, RawCtxSharedPrimitive.openingImpl, QueryImpl.compose, StateT.run]
  funext query
  simp only [QueryImpl.apply_compose, RawCtxMixedOwner.receiveAdapter]
  rw [← QueryImpl.simulateQ_compose, primitives, QueryImpl.simulateQ_compose]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.receive
