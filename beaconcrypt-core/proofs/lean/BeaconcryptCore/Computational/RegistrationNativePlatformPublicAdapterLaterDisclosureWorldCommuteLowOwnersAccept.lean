-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersQuiet

/-! The World-external Accept callback preserves the immutable owner-index list and allocates no record World owner. Its actual agreement work updates only the role backend and early KEM provider; authentication uses the shared hash capability, and admission and retention update only registration state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
attribute [local irreducible] RegistrationAuthenticationExecutor.begin RegistrationAuthenticationExecutor.execute registration.begin_init_authentication
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env liftLocal)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P ι : Type} {base : OracleSpec ι}

private def tailIndices (t : Tail n mlSource KemSK P) : List Nat := t.beacons.map (·.worldOwner)

private theorem simulate_key {σ κ α : Type} {spec : OracleSpec κ} (key : σ → List Nat)
    (impl : QueryImpl spec (StateT σ ProbComp))
    (step : ∀ query s r, r ∈ support ((impl query).run s) → key r.2 = key s)
    (work : OracleComp spec α) (s : σ) :
    ∀ r ∈ support ((simulateQ impl work).run s), key r.2 = key s := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value =>
    intro r reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl
  | query_bind query next ih =>
    intro r reached
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, called, continued⟩ := reached
    exact (ih middle.1 middle.2 r continued).trans (step query s middle called)

private theorem pure_key {σ α : Type} (key : σ → List Nat) (reply : σ → α) (update : σ → σ)
    (same : ∀ s, key (update s) = key s) :
    Keeps (n := n) key (fun s => pure (reply s, update s) : StateT σ (Env n) α) := by
  intro s
  refine ⟨?_, allQueriesSatisfy_pure _ _⟩
  intro r reached
  simp only [StateT.run, support_pure, Set.mem_singleton_iff] at reached
  cases reached
  exact same s

private theorem external_key {σ α β : Type} (key : σ → List Nat) (work : σ → Env n α)
    (reply : α → β) (update : σ → α → σ) (same : ∀ s a, key (update s a) = key s)
    (frozen : ∀ s, (work s).AllQueriesSatisfy Frozen) :
    Keeps key (fun s => (fun a => (reply a, update s a)) <$> work s : StateT σ (Env n) β) := by
  intro s
  refine ⟨?_, RegistrationNativeHiddenAllocationCore.mapped _ _ _ (frozen s)⟩
  intro r reached
  change r ∈ support ((fun a => (reply a, update s a)) <$> work s) at reached
  rw [support_map] at reached
  obtain ⟨a, _called, rfl⟩ := reached
  exact same s a

private theorem true_queries {κ α : Type} {spec : OracleSpec κ} (work : OracleComp spec α) :
    work.AllQueriesSatisfy (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih => exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩

/-- The actual response-independent Init authentication program makes only frozen shared-hash requests. -/
theorem auth_frozen (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) crypto verify pin packet).AllQueriesSatisfy Frozen := by
  apply RegistrationNativeHiddenAllocationCore.simulation
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks crypto verify)
    (fun _ => True) Frozen _ (RegistrationAuthenticationExecutor.begin pin packet)
  · exact true_queries _
  · intro query _
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks]
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr rfl) (fun _ => allQueriesSatisfy_pure _ _)
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

/-- Current admission-side queries preserve every source owner index and allocate no World owner. -/
theorem side_indices (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain) :
    Keeps (n := n) (ownerIndices (n := n) (KemSK := KemSK) (mlSource := mlSource))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserveRegistration query) := by
  cases query with
  | view => exact pure_key ownerIndices _ _ (fun _ => rfl)
  | tick => exact pure_key ownerIndices _ _ (fun _ => rfl)
  | pin => exact pure_key ownerIndices _ _ (fun _ => rfl)
  | authenticate pin packet =>
    exact external_key ownerIndices _ _ _ (fun _ _ => rfl) (fun _ => auth_frozen crypto verify pin packet)
  | reserve =>
    exact external_key ownerIndices _ _ _ (fun _ _ => rfl) (fun _ => coins_frozen _)

/-- Presence, literal and fresh-entry lookups change only the entry memo and make no owner allocation. -/
theorem receive_indices (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    Keeps (n := n) (ownerIndices (n := n) (KemSK := KemSK) (mlSource := mlSource) (P := P))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query) := by
  intro before
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run]
  split
  · split
    · refine ⟨?_, allQueriesSatisfy_pure _ _⟩
      intro r reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      rfl
    · refine ⟨?_, RegistrationNativeHiddenAllocationCore.mapped _ _ _ (coins_frozen _)⟩
      intro r reached
      rw [support_map] at reached
      obtain ⟨output, _called, rfl⟩ := reached
      rfl
  · refine ⟨?_, allQueriesSatisfy_pure _ _⟩
    intro r reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl

/-- Replay-aware token retention changes only the source registration frontend. -/
theorem retained_indices (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    Keeps (n := n) (ownerIndices (n := n) (KemSK := KemSK) (mlSource := mlSource) (P := P))
      (liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained (n := n) ready)) := by
  apply keeps_local
  intro before r reached
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain at reached
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front with
  | fail error | div =>
    simp only [actual, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl
  | ok value =>
    rcases value with ⟨handle, front⟩
    simp only [actual, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl

/-- Lifting a kept tail computation through the actual entry-state lens keeps source owner indices. -/
theorem liftOld_indices
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n))) (query : Old.Domain)
    (kept : Keeps tailIndices (old query)) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query) :=
  keeps_zoom ownerIndices tailIndices tail (fun before value => leave tailLens before value)
    (fun _ _ => rfl) (fun _ => rfl) (old query) kept

/-- Every actual Accept leaf keeps owner indices when its tail-level primitive interpretation does. -/
theorem acceptHandler_indices (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n))) (kept : ∀ query, Keeps tailIndices (old query))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac old
      crypto verify reserveRegistration query) := by
  rcases query with ((received | other) | ready) | side
  · exact receive_indices source hmac received
  · exact liftOld_indices old other (kept other)
  · exact retained_indices ready
  · exact side_indices crypto verify reserveRegistration side

section Agreement
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)

private theorem kernel_indices (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : Tail n mlSource KemSK P) (r : _ × Tail n mlSource KemSK P)
    (reached : r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail setup checks
      representation seed selected pairs publicKey challenge exposed query).run before)) : tailIndices r.2 = tailIndices before := by
  rcases query with (other | (provider | key)) | root
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run, support_map] at reached
    obtain ⟨inner, _called, rfl⟩ := reached
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run, support_map] at reached
    obtain ⟨inner, _called, rfl⟩ := reached
    rfl
  · cases exposed
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, Bool.false_eq_true, ite_false,
        StateT.run_lift, bind_pure_comp, support_map] at reached
      obtain ⟨inner, _called, rfl⟩ := reached
      rfl
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, ite_true, StateT.run, support_map] at reached
      obtain ⟨inner, _called, rfl⟩ := reached
      rfl
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl

/-- The concrete World-external Server agreement leaves preserve the immutable owner-index list and emit only frozen coin requests. -/
theorem agreement_indices (query : Old.Domain) :
    Keeps tailIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n)
      (mlSource := mlSource) (P := P) setup checks representation seed selected pairs publicKey challenge exposed query) := by
  apply keeps_local tailIndices
  intro before r reached
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail at reached
  have maintained := simulate_key tailIndices
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail setup checks representation seed
      selected pairs publicKey challenge exposed)
    (kernel_indices setup checks representation seed selected pairs publicKey challenge exposed)
    _ _ r reached
  exact maintained

/-- The actual World-external Accept callback preserves immutable owner indices and performs no World-owner allocation. -/
theorem accept_indices (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept (n := n)
      (mlSource := mlSource) (P := P) setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
        selected pairs publicKey challenge exposed) setup.source.crypto mlSource.verify reserveRegistration packet) := by
  exact keeps_simulate ownerIndices _
    (acceptHandler_indices setup.source setup.hmac _
      (agreement_indices setup checks representation seed selected pairs publicKey challenge exposed)
      setup.source.crypto mlSource.verify reserveRegistration) _

end Agreement
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.auth_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.auth_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.side_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.side_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.receive_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.receive_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.retained_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.retained_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.liftOld_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.liftOld_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.acceptHandler_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.acceptHandler_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.agreement_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.agreement_indices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.accept_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.accept_indices
