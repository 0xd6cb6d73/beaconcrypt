-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsCache
/-! A source-derived transition certificate records exact cached, selected and uniform handle outcomes before world interpretation. Cache preservation will follow from this actual handler relation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhCorrelatedExtractFamily (Message)
/-- Inserting only at a missing coordinate preserves every earlier exact handle binding. -/
theorem cacheQuery_extends (before : RootOracleH.QueryCache) (message : Message) (handle : Handle)
    (missing : before message = none) : Extends before (before.cacheQuery message handle) :=
  fun other previous cached =>
    if same : other = message then by
      subst other
      simp only [missing, reduceCtorEq] at cached
    else (QueryCache.cacheQuery_of_ne before handle same).trans cached

/-- Every actual root-cache result is a literal cache hit, the selected fresh root, or a fresh known uniform root. -/
inductive RootMove (index : Nat) (message : Message) (before : RootCacheH) : Handle × RootCacheH → Prop
  | cached (handle : Handle) (found : before.1 message = some handle) : RootMove index message before (handle, before)
  | selected (missing : before.1 message = none) (chosen : before.2 = index) :
      RootMove index message before (.root, (before.1.cacheQuery message .root, before.2 + 1))
  | uniform (sampled : PqxdhSecretInputKdf.RootOutput) (missing : before.1 message = none)
      (unchosen : before.2 ≠ index) :
      RootMove index message before
        (.known (RawCtxFreshChainCut.concreteChain sampled),
          (before.1.cacheQuery message (.known (RawCtxFreshChainCut.concreteChain sampled)), before.2 + 1))

/-- The transition description follows from the actual handler, before any world interpretation or byte comparison. -/
theorem rootH_move (index : Nat) (message : Message) (before : RootCacheH)
    (result : Handle × RootCacheH) (supported : result ∈ support ((rootH index message).run before)) :
    RootMove index message before result := by
  cases found : before.1 message with
  | none =>
      by_cases chosen : before.2 = index
      · simp only [rootH_missing index message before found, ite_eq_left chosen,
          mem_support_pure_iff] at supported
        exact supported.symm ▸ RootMove.selected found chosen
      · simp only [rootH_missing index message before found, ite_eq_right chosen,
          mem_support_bind_iff, mem_support_pure_iff] at supported
        obtain ⟨sampled, _drawn, rfl⟩ := supported
        exact RootMove.uniform sampled found chosen
  | some handle =>
      simp only [rootH_cached index message before handle found, mem_support_pure_iff] at supported
      exact supported.symm ▸ RootMove.cached handle found

/-- Every actual transition retains every previously cached handle. -/
theorem rootMove_extends {index : Nat} {message : Message} {before : RootCacheH}
    {result : Handle × RootCacheH} (move : RootMove index message before result) :
    Extends before.1 result.2.1 :=
  match move with
  | .cached _ _ => extends_refl _
  | .selected missing _ => cacheQuery_extends _ _ _ missing
  | .uniform _ missing _ => cacheQuery_extends _ _ _ missing

/-- Every transition leaves the returned handle stored at its exact family coordinate. -/
theorem rootMove_binding {index : Nat} {message : Message} {before : RootCacheH}
    {result : Handle × RootCacheH} (move : RootMove index message before result) :
    result.2.1 message = some result.1 :=
  match move with
  | .cached _ found => found
  | .selected _ _ => QueryCache.cacheQuery_self _ _ _
  | .uniform _ _ _ => QueryCache.cacheQuery_self _ _ _

/-- The actual free handler preserves all older handle bindings. -/
theorem rootH_extends (index : Nat) (message : Message) (before : RootCacheH)
    (result : Handle × RootCacheH) (supported : result ∈ support ((rootH index message).run before)) :
    Extends before.1 result.2.1 := rootMove_extends (rootH_move index message before result supported)

/-- The actual free handler memoizes its own returned handle without interpreting any root bytes. -/
theorem rootH_binding (index : Nat) (message : Message) (before : RootCacheH)
    (result : Handle × RootCacheH) (supported : result ∈ support ((rootH index message).run before)) :
    result.2.1 message = some result.1 := rootMove_binding (rootH_move index message before result supported)

#guard_full_output_values rootH_extends includes [rootH_move, cacheQuery_extends]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.cacheQuery_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.cacheQuery_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.RootMove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.RootMove

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_move

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootMove_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootMove_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootMove_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootMove_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_binding
