-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceClientKinds
/-! Current client roots and ordered snapshot origins retain source constructor provenance. Actual Build uses the pre-view token reference, Finish uses one paired last-present receipt, and snapshots capture the pre-update root table. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG Low afterLowG View)

structure ClientOrigins (index : Nat) (log : List Message) (state : StateG RootO source KemSK) : Prop where
  roots : ∀ owner info, state.roots owner = some info → Origin index log info.root
  snapshots : ∀ snapshot ∈ state.snapshots, ∀ info, snapshot.origin = some info → Origin index log info.root

theorem clientOrigins_append (index : Nat) (past future : List Message) (state : StateG RootO source KemSK)
    (prior : ClientOrigins index past state) : ClientOrigins index (past ++ future) state :=
  ⟨fun owner info found => origin_append index past future info.root (prior.roots owner info found),
    fun snapshot inside info found => origin_append index past future info.root (prior.snapshots snapshot inside info found)⟩

theorem afterLow_origins (index : Nat) (log : List Message)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (reply : Low.Range query) (obs : ObsO) (view : View RootO)
    (before : StateG RootO source KemSK) (prior : ClientOrigins index log before)
    (tokens : ∀ token root, view.tokens token = some root → Origin index log root)
    (observed : ∀ root, lastO obs = some root → Origin index log root) :
    ClientOrigins index log (afterLowG lastO currentScope query reply obs view before) := by
  constructor
  · intro owner info found
    rcases RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.update_tags
      query reply (lastO obs) view.tokens before.roots owner info found with old | ⟨token, held⟩ | last
    · exact prior.roots owner info old
    · exact tokens token info.root held
    · exact observed info.root last
  · intro snapshot inside info found
    rcases RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.note_tags currentScope query _ _
      before.roots before.snapshots snapshot inside with old | ⟨owner, captured⟩
    · exact prior.snapshots snapshot old info found
    · exact prior.roots owner info (captured.symm.trans found)

theorem viewH_token_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (state : StateH n source P KemSK) (tags : TagsO) (prior : WordInvO hmac index (state, tags))
    (token : Nat) (value : RootO) (found : (tagViewH tags (viewH state.1.1)).tokens token = some value) :
    Origin index (labelsH state.1.2.2) value := by
  simp only [tagViewH, viewH, Option.map_eq_some_iff, Option.join_eq_some_iff] at found
  obtain ⟨handle, ⟨ready, live, rfl⟩, rfl⟩ := found
  exact token_origin hmac index state tags prior.original prior.chronology prior.tokens token ready live

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientOrigins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientOrigins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientOrigins_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.clientOrigins_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.afterLow_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.afterLow_origins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.viewH_token_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.viewH_token_origin
