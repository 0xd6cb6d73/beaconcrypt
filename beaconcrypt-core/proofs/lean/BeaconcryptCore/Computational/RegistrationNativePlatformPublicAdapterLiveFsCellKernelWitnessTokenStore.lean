-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo
/-! The actual one-use Server token roster stores opaque root references and restores the original token root privately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (State token restore)
open RegistrationNativePlatformPublicAdapterLiveFsServerView (tokenRoot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {World : Type}

/-- Only a symbolic original root descriptor leaves the one-use session roster. -/
def reference (before : State World) (handle : Nat) : Option RegistrationNativeSecretWord.Key :=
  (before.sessions[handle]?).join.map (·.reference)

/-- Private interpretation restores the same root selected by the literal source token read, including absent slots. -/
theorem token_source (roots : Roots) (render : World → RegistrationServerRootCompiler.Local n)
    (before : State World) (opening : RegistrationNativeKemServerState.State n source) (handle : Nat)
    (server : opening.server = restore roots render before) :
    (reference before handle).map (fun key => (⟨roots key⟩ : ratchet.RatchetChain)) = tokenRoot opening handle := by
  simp only [tokenRoot, server, restore, List.getElem?_map, reference]
  cases found : before.sessions[handle]? with
  | none => rfl
  | some entry => cases entry with
    | none => rfl
    | some ready => rfl

/-- Reconstructing a token uses exactly its reference's recorded root; the public agreement fields remain literal. -/
theorem token_fields (roots : Roots) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    (token roots ready).agreement.root.bytes = roots ready.reference :=
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token_fields roots ready).2.2

/-- The actual Build's local token condition follows from reference-store restoration, without a separate token law. -/
theorem token_related (roots : Roots) (render : World → RegistrationServerRootCompiler.Local n)
    (before : State World) (opening : RegistrationNativeKemServerState.State n source)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (server : opening.server = restore roots render before) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.TokenRelated
      (fun key => (⟨roots key⟩ : ratchet.RatchetChain)) query (reference before) opening := by
  rcases query with ((coin | command) | refused)
  · trivial
  · cases command <;> try trivial
    exact token_source roots render before opening _ server
  · trivial

/-- Successful one-use retention stores this exact reference at the actual newly allocated handle. -/
theorem retain_reference (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before after : State World) (handle : Nat)
    (retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before = .ok (some handle, after)) :
    handle = before.sessions.length ∧ reference after handle = some ready.reference := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at retained
  split at retained <;> try cases retained
  simp [reference]


/-- The actual one-use take returns the stored reference and clears that handle. -/
theorem take_reference (before : State World) (handle : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (taken : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 = some ready) :
    reference before handle = some ready.reference ∧
      reference (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2 handle = none := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at taken ⊢
  split at taken <;> try cases taken
  rename_i actual found
  simp [reference, found, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]


#guard_full_output_values token_related includes [token_source]
#guard_full_output_values reference excludes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_fields


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_related


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.take_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.take_reference
