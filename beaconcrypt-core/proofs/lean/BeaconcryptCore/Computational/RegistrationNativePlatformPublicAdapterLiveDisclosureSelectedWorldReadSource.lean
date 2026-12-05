-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! The all-field opaque read compiler consumes the maintained actual-source carrier. This local source bridge derives the original current getter internally and does not ask for a kernel or getter equation. A selected-material stop is recorded as its actual full source disclosure and makes material freshness false under every cross-field byte alias. Initialized adaptive maintenance and cryptographic losses are separate consumers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes (State)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads (restore answer)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {source : RegistrationNativeMldsa.Source} {KemSK R P : Type} {n : Nat}
variable (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
variable (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (key : RootOutput)
variable (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
variable (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
variable (world : State n) (previous : P)
variable (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential
  (restore roots scalar frontend pool (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key world), previous))

/-- Every advertised source getter equals the compiled answer's interpretation under the actual maintained source carrier, including disposal and consumed-session refusal. -/
theorem getter (request : Request) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential _ carrier) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.interpret key
        (answer created credential roots scalar frontend pool world request) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source view views joint created credential _ carrier request).trans
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.read_exact
      created credential key roots scalar frontend pool world request)

/-- An emitted value is the literal complete source result. The proof carrier is not exposed to the emitter and no source-kernel equality is a caller premise. -/
theorem admitted (request : Request) (actual : Option (Secret source KemSK))
    (emitted : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit
      (answer created credential roots scalar frontend pool world request) = some actual) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential _ carrier) = actual :=
  (getter view views joint created credential key roots scalar frontend pool world previous carrier request).trans
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit_exact key _ actual emitted)

/-- Recording the exact source read at a stop rules out material freshness permanently; the complete key and nonce occur in the actual disclosed value rather than a fabricated failure reply. -/
theorem stopped (request : Request)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)))
    (facts : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)))
    (target : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Target source)
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
    (apiPosition sourceOrdinal : Nat)
    (protectedKey : RawCtxFreshChainCut.concreteChain key ∈
      RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.blocked crypto target)
    (withheld : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit
      (answer created credential roots scalar frontend pool world request) = none) :
    ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh crypto rules facts target
      (reads ++ [⟨apiPosition, sourceOrdinal, request,
        RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential _ carrier)⟩]) := by
  obtain ⟨nonce, hidden⟩ := (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.stopped_iff _).mp withheld
  have exactRead := getter view views joint created credential key roots scalar frontend pool world previous carrier request
  rw [hidden] at exactRead
  intro fresh
  apply fresh.1 (RawCtxFreshChainCut.concreteChain key) protectedKey
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Derivable.given
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.normalized_known
    (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.all facts) _
    ⟨apiPosition, sourceOrdinal, request,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views request
        (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential _ carrier)⟩
    (by simp)
  rw [exactRead]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.interpret,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.interpret,
    RawCtxSelectedMessageKey.interpret,
    RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.normalize,
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  right
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource.getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource.getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource.admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource.stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadSource.stopped
