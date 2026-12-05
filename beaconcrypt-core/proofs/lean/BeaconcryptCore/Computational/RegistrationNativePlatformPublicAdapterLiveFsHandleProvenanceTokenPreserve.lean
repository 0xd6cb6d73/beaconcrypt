-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceTokenInsert
/-! Every actual token-tag update follows the same supported handle execution. Successful Accept writes its final recorded reference coordinate; no-token outcomes keep the old slots and tags, including failed calls with root receipts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhCorrelatedExtractFamily (Message)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

theorem low_accept_origins (parsed : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (tags : Nat → Option Message) (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (priorInv : InvW cfg.setup.hmac before) (priorChronology : CacheChronology index before)
    (priorOrigins : TokenOrigins before tags)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.accept raw)))).run before)) :
    TokenOrigins result.2 (acceptTagH result.1.1 (reportH before.1.2.2 result.2.1.2.2) tags) := by
  have progress := low_accept_progress cfg index parsed raw before result supported
  cases returned : result.1.1 with
  | none =>
      simpa only [acceptTagH, returned] using tokenOrigins_progress index ([], before) (result.1.2, result.2) tags
        priorOrigins progress (low_accept_none cfg index parsed raw before result supported returned)
  | some token =>
      obtain ⟨ready, _handle, position, sessions, _rooted, lastTag⟩ :=
        low_accept_tag cfg index parsed raw before result token supported returned
      have invariant := RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_inv
        cfg index parsed raw before result priorInv supported
      have chronology := progress.chronology priorChronology
      have known := invariant.live (some ready) (by rw [sessions]; simp) ready rfl
      have origin := known_origin cfg.setup.hmac index (labelsH result.2.1.2.2) result.2.2 chronology
        invariant.cacheKinds ready.reference (result.2.1.1.roots ready.reference) known
      have logged : ∀ coordinate, keyTag ready.reference = some coordinate → coordinate ∈ labelsH result.2.1.2.2 := by
        intro coordinate tagged
        have classified := origin.2
        rw [tagged] at classified
        exact classified.1
      obtain ⟨suffix, reads, _observed⟩ := progress.appended
      have maintained := tokenOrigins_append before result.2 tags ready priorOrigins sessions ⟨suffix, reads⟩ logged
      simpa only [acceptTagH, returned, lastTag, position] using maintained

theorem low_build_origins (parsed token : Nat) (payload : Option (Slice U8)) (before : StateH n source P KemSK)
    (tags : Nat → Option Message)
    (result : (Option PqxdhServerRegistrationPublication.Response × List (Option Handle)) × StateH n source P KemSK)
    (prior : TokenOrigins before tags)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before)) :
    TokenOrigins result.2 tags := by
  have actual := low_build_fields cfg index parsed token payload before result supported
  apply tokenOrigins_survivors before result.2 tags prior
  · intro slot ready live
    exact take_survivor token (frontendPartH before.1.1.server) slot ready (by simpa only [actual.2] using live)
  · obtain ⟨suffix, reads, _observed⟩ := actual.1.appended
    exact ⟨suffix, reads⟩

theorem low_finish_origins (parsed publicIndex : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (tags : Nat → Option Message) (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n source P KemSK)
    (prior : TokenOrigins before tags)
    (supported : result ∈ support ((lowH cfg index parsed (.inl (.inr (.finish publicIndex raw)))).run before)) :
    TokenOrigins result.2 tags := by
  have actual := low_finish_fields cfg index publicIndex parsed raw before result supported
  exact tokenOrigins_progress index ([], before) (result.1.2, result.2) tags prior actual.1 actual.2

theorem low_ordinary_origins (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .ordinary) (before : StateH n source P KemSK)
    (tags : Nat → Option Message)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (prior : TokenOrigins before tags) (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    TokenOrigins result.2 tags := by
  have actual := low_ordinary_fields cfg index parsed query belongs before result supported
  exact tokenOrigins_progress index ([], before) (result.1.2, result.2) tags prior actual.1 actual.2

theorem low_frame_origins (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .frames) (before : StateH n source P KemSK)
    (tags : Nat → Option Message)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (prior : TokenOrigins before tags) (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    TokenOrigins result.2 tags := by
  have actual := low_frame_fields cfg index parsed query belongs before result supported
  exact tokenOrigins_progress index ([], before) (result.1.2, result.2) tags prior actual.1 actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_origins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_build_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_build_origins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_finish_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_finish_origins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_ordinary_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_ordinary_origins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_frame_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_frame_origins
