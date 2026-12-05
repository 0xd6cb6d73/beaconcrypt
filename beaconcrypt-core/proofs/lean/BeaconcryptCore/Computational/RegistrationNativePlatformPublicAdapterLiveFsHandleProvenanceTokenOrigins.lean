-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceBuildFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordCold
/-! The observer retains each live token's exact symbolic-reference tag at its original slot. Stale tags remain chronological source coordinates, so later token consumption requires no erasure or value-based reconstruction. -/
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
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhCorrelatedExtractFamily (Message)

/-- Live slots retain their exact reference tags; every stale atom tag also names a logged source coordinate. -/
structure TokenOrigins (state : StateH n source P KemSK) (tags : Nat → Option Message) : Prop where
  live : ∀ token ready, state.1.1.server.sessions[token]? = some (some ready) → tags token = keyTag ready.reference
  logged : ∀ token coordinate, tags token = some coordinate → coordinate ∈ labelsH state.1.2.2

theorem token_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (state : StateH n source P KemSK) (tags : Nat → Option Message)
    (prior : InvW hmac state) (chronology : CacheChronology index state) (origins : TokenOrigins state tags)
    (token : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (live : state.1.1.server.sessions[token]? = some (some ready)) :
    Origin index (labelsH state.1.2.2) (state.1.1.roots ready.reference, tags token) := by
  rw [origins.live token ready live]
  exact known_origin hmac index (labelsH state.1.2.2) state.2 chronology prior.cacheKinds
    ready.reference (state.1.1.roots ready.reference)
    (prior.live (some ready) (List.mem_of_getElem? live) ready rfl)

/-- Actual cold initialization supplies both empty chronology and token origins internally. -/
theorem cold_origins (index : Nat) (before : RegistrationNativeKemServerState.State n source × P) :
    CacheChronology index (cold (KemSK := KemSK) before) ∧
      TokenOrigins (cold (KemSK := KemSK) before) (fun _ => none) := by
  refine ⟨cacheLog_empty index, ?_, ?_⟩
  · intro token ready live
    simp only [cold, coldNativeH, List.getElem?_nil, reduceCtorEq] at live
  · intro token coordinate tagged
    cases tagged

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenOrigins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.token_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.token_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cold_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cold_origins
