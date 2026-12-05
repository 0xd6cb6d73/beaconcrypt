-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildInitialScope
import BeaconcryptCore.Computational.RegistrationNativeStageTrace
/-! A successful literal source Builder prefix reaches its actual complete leaf. The cut retains the full supported intermediate and final state, original pin/map operations and actual moved-token initializer scope. No prior signing event or caller-supplied callback equivalence is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterBuildProgram (Spec)
open AdapterPublicServerBuildTrace (Word Publication)
open AdapterPublicServerBuildBody (Server Reply)
open AdapterPublicWrapperStorage (PeerMap)
open RegistrationNativeStageTrace (Call Path)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable {S : Type}
variable (implementation : QueryImpl Spec (StateT S ProbComp)) (allowed : Spec.Domain → Prop)
variable (publication : Option Publication) (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)

structure Cut (entry : Server) (before after : S) where
  leading : List (Call Spec S)
  selected : Server
  initial : registration.ServerInitialKdf
  middle : S
  published : Publication
  path : Path implementation before leading middle
  called : ((published, .ok (.Some response, current)), after) ∈ support
    ((implementation (.inr (.inr (.inr (selected, initial))))).run middle)
  observed : publication = some published
  permitted : allowed (.inr (.inr (.inr (selected, initial))))
  known : PeerMap
  selectedEq : selected = { entry with known_ids := known }
  reserveBefore : S
  reserveCalled : (.ok (.Ok (), known), middle) ∈ support
    ((implementation (.inr (.inr (.inl entry.known_ids)))).run reserveBefore)

private def returned {A : Type} (result : RustM A) (next : A → OracleComp Spec Word) : OracleComp Spec Word :=
  match result with
  | .fail error => pure (none, .fail error)
  | .div => pure (none, .div)
  | .ok value => next value

private def checked {A Error : Type} (self : Server) (result : RustM (core.result.Result A Error))
    (next : A → OracleComp Spec Word) : OracleComp Spec Word :=
  match result with
  | .fail error => pure (none, .fail error)
  | .div => pure (none, .div)
  | .ok (.Err _) => pure (none, .ok (.None, self))
  | .ok (.Ok value) => next value

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem returned_cut {A : Type} (action : RustM A) (next : A → OracleComp Spec Word)
    (before after : S) (safe : (returned action next).AllQueriesSatisfy allowed)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (returned action next)).run before)) :
    ∃ value, action = .ok value ∧ (next value).AllQueriesSatisfy allowed ∧
      ((publication, .ok (.Some response, current)), after) ∈ support ((simulateQ implementation (next value)).run before) := by
  cases action with
  | fail error | div => simp [returned, simulateQ_pure, StateT.run_pure] at supported
  | ok value => exact ⟨value, rfl, safe, supported⟩

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem checked_cut {A Error : Type} (self : Server) (action : RustM (core.result.Result A Error))
    (next : A → OracleComp Spec Word) (before after : S)
    (safe : (checked self action next).AllQueriesSatisfy allowed)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (checked self action next)).run before)) :
    ∃ value, action = .ok (.Ok value) ∧ (next value).AllQueriesSatisfy allowed ∧
      ((publication, .ok (.Some response, current)), after) ∈ support ((simulateQ implementation (next value)).run before) := by
  cases action with
  | fail error | div => simp [checked, simulateQ_pure, StateT.run_pure] at supported
  | ok result => cases result with
    | Err error => simp [checked, simulateQ_pure, StateT.run_pure] at supported
    | Ok value => exact ⟨value, rfl, safe, supported⟩

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem reserved_cut (self : Server) (initial : registration.ServerInitialKdf) (before after : S)
    (safe : (RegistrationNativePlatformPublicAdapterBuildProgram.reserved self initial).AllQueriesSatisfy allowed)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildProgram.reserved self initial)).run before)) :
    Nonempty (Cut implementation allowed publication response current self before after) := by
  unfold RegistrationNativePlatformPublicAdapterBuildProgram.reserved at safe supported
  rw [allQueriesSatisfy_query_bind_iff] at safe
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
  have nextSafe := safe.2 reply
  change (returned reply _).AllQueriesSatisfy allowed at nextSafe
  change ((publication, .ok (.Some response, current)), after) ∈ support
    ((simulateQ implementation (returned reply _)).run middle) at continued
  obtain ⟨⟨reserved, known⟩, _returned, scopeProof, continued⟩ :=
    returned_cut implementation allowed publication response current reply _ middle after nextSafe continued
  cases reserved with
  | Err error => simp [simulateQ_pure, StateT.run_pure] at continued
  | Ok unitValue =>
    cases unitValue
    have reserveCalled := called
    rw [_returned] at reserveCalled
    rw [allQueriesSatisfy_def, isQueryBound_map_iff, ← allQueriesSatisfy_def, allQueriesSatisfy_query_iff] at scopeProof
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at continued
    obtain ⟨⟨actual, last⟩, completeCalled, same⟩ := continued
    rcases actual with ⟨actualPublication, actualReply⟩
    have first : publication = some actualPublication := (congrArg (fun result => result.1.1) same).symm
    have replyEq : actualReply = .ok (.Some response, current) := congrArg (fun result => result.1.2) same
    have finalEq : last = after := congrArg Prod.snd same
    rw [replyEq, finalEq] at completeCalled
    exact ⟨⟨[⟨.inr (.inr (.inl self.known_ids)), before, reply, middle⟩], {self with known_ids := known}, initial,
      middle, actualPublication, .cons (⟨.inr (.inr (.inl self.known_ids)), before, reply, middle⟩ : Call Spec S) called _ _ (.nil _),
      completeCalled, first, scopeProof, known, rfl, before, reserveCalled⟩⟩

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem adHash_cut (self : Server) (pending : registration.ServerAdHash) (before after : S)
    (safe : (RegistrationNativePlatformPublicAdapterBuildProgram.adHash self pending).AllQueriesSatisfy allowed)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildProgram.adHash self pending)).run before)) :
    Nonempty (Cut implementation allowed publication response current self before after) := by
  change (returned pending.request fun request => do
    let reply ← Spec.query (.inl (.inr request))
    returned reply fun digest => checked self (pending.resume digest)
      (RegistrationNativePlatformPublicAdapterBuildProgram.reserved self)).AllQueriesSatisfy allowed at safe
  change ((publication, .ok (.Some response, current)), after) ∈ support
    ((simulateQ implementation (returned pending.request fun request => do
      let reply ← Spec.query (.inl (.inr request))
      returned reply fun digest => checked self (pending.resume digest)
        (RegistrationNativePlatformPublicAdapterBuildProgram.reserved self))).run before) at supported
  obtain ⟨request, _, safe, supported⟩ := returned_cut implementation allowed publication response current _ _ before after safe supported
  rw [allQueriesSatisfy_query_bind_iff] at safe
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
  obtain ⟨digest, _, safe, continued⟩ := returned_cut implementation allowed publication response current _ _ middle after (safe.2 reply) continued
  obtain ⟨initial, _, safe, continued⟩ := checked_cut implementation allowed publication response current self _ _ middle after safe continued
  obtain ⟨cut⟩ := reserved_cut implementation allowed publication response current self initial middle after safe continued
  exact ⟨⟨⟨.inl (.inr request), before, reply, middle⟩ :: cut.leading,
    cut.selected, cut.initial, cut.middle, cut.published,
    .cons (⟨.inl (.inr request), before, reply, middle⟩ : Call Spec S) called _ _ cut.path,
    cut.called, cut.observed, cut.permitted, cut.known, cut.selectedEq, cut.reserveBefore, cut.reserveCalled⟩⟩

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem lookup_cut (self : Server) (pending : peer.CompletionLookup) (plaintext : Slice U8) (before after : S)
    (safe : (RegistrationNativePlatformPublicAdapterBuildProgram.lookup self pending plaintext).AllQueriesSatisfy allowed)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildProgram.lookup self pending plaintext)).run before)) :
    Nonempty (Cut implementation allowed publication response current self before after) := by
  change (returned pending.request fun identifier =>
    returned (CoreModels.core.slice.Slice.len plaintext) fun size =>
    returned (transport.registration_response_len size identifier) fun optional => match optional with
    | .None => pure (none, .ok (.None, self))
    | .Some _ => do
      let reply ← Spec.query (.inr (.inl (self.known_ids, identifier)))
      returned reply fun occupied => checked self (pending.resume occupied)
        (RegistrationNativePlatformPublicAdapterBuildProgram.adHash self)).AllQueriesSatisfy allowed at safe
  change ((publication, .ok (.Some response, current)), after) ∈ support
    ((simulateQ implementation (returned pending.request fun identifier =>
      returned (CoreModels.core.slice.Slice.len plaintext) fun size =>
      returned (transport.registration_response_len size identifier) fun optional => match optional with
      | .None => pure (none, .ok (.None, self))
      | .Some _ => do
        let reply ← Spec.query (.inr (.inl (self.known_ids, identifier)))
        returned reply fun occupied => checked self (pending.resume occupied)
          (RegistrationNativePlatformPublicAdapterBuildProgram.adHash self))).run before) at supported
  obtain ⟨identifier, _requested, safe, supported⟩ := returned_cut implementation allowed publication response current _ _ before after safe supported
  obtain ⟨size, _sized, safe, supported⟩ := returned_cut implementation allowed publication response current _ _ before after safe supported
  obtain ⟨optional, _admitted, safe, supported⟩ := returned_cut implementation allowed publication response current _ _ before after safe supported
  cases optional with
  | none => simp [simulateQ_pure, StateT.run_pure] at supported
  | some capacity =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    obtain ⟨occupied, _occupied, safe, continued⟩ := returned_cut implementation allowed publication response current _ _ middle after (safe.2 reply) continued
    obtain ⟨pendingHash, _started, safe, continued⟩ := checked_cut implementation allowed publication response current self _ _ middle after safe continued
    obtain ⟨cut⟩ := adHash_cut implementation allowed publication response current self pendingHash middle after safe continued
    exact ⟨⟨⟨.inr (.inl (self.known_ids, identifier)), before, reply, middle⟩ :: cut.leading,
      cut.selected, cut.initial, cut.middle, cut.published,
      .cons (⟨.inr (.inl (self.known_ids, identifier)), before, reply, middle⟩ : Call Spec S) called _ _ cut.path,
      cut.called, cut.observed, cut.permitted, cut.known, cut.selectedEq, cut.reserveBefore, cut.reserveCalled⟩⟩

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
/-- Every actual successful free source Build prefix reaches its supported complete leaf at the moved token's source initializer, retaining the entire source-state prefix and exact complete reply. -/
theorem source_cut (self : Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (before after : S)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before)) :
    Nonempty (Cut implementation (RegistrationNativePlatformPublicAdapterBuildInitialScope.Allowed token self.control)
      publication response current self before after) := by
  let allowed := RegistrationNativePlatformPublicAdapterBuildInitialScope.Allowed token self.control
  have safe : (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data).AllQueriesSatisfy allowed :=
    RegistrationNativePlatformPublicAdapterBuildInitialScope.program self token data
  change (returned (transport.normalize_registration_application data) fun application =>
    returned (beaconcrypt_public_wrapper.server.registration_application_bytes application) fun plaintext => do
      let reply ← Spec.query (.inl (.inl self))
      returned reply fun optional => match optional with
      | .None => pure (none, .ok (.None, self))
      | .Some pin => checked self (peer.begin_completion_lookup self.control pin token.registration plaintext)
        (fun pending => RegistrationNativePlatformPublicAdapterBuildProgram.lookup self pending plaintext)).AllQueriesSatisfy allowed at safe
  change ((publication, .ok (.Some response, current)), after) ∈ support
    ((simulateQ implementation (returned (transport.normalize_registration_application data) fun application =>
      returned (beaconcrypt_public_wrapper.server.registration_application_bytes application) fun plaintext => do
        let reply ← Spec.query (.inl (.inl self))
        returned reply fun optional => match optional with
        | .None => pure (none, .ok (.None, self))
        | .Some pin => checked self (peer.begin_completion_lookup self.control pin token.registration plaintext)
          (fun pending => RegistrationNativePlatformPublicAdapterBuildProgram.lookup self pending plaintext))).run before) at supported
  obtain ⟨application, _normalized, safe, supported⟩ := returned_cut implementation allowed publication response current _ _ before after safe supported
  obtain ⟨plaintext, _plaintext, safe, supported⟩ := returned_cut implementation allowed publication response current _ _ before after safe supported
  rw [allQueriesSatisfy_query_bind_iff] at safe
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
  obtain ⟨optional, _pin, safe, continued⟩ := returned_cut implementation allowed publication response current _ _ middle after (safe.2 reply) continued
  cases optional with
  | none => simp [simulateQ_pure, StateT.run_pure] at continued
  | some pin =>
    obtain ⟨pending, _lookup, safe, continued⟩ := checked_cut implementation allowed publication response current self _ _ middle after safe continued
    obtain ⟨cut⟩ := lookup_cut implementation allowed publication response current self pending plaintext middle after safe continued
    exact ⟨⟨⟨.inl (.inl self), before, reply, middle⟩ :: cut.leading, cut.selected, cut.initial, cut.middle, cut.published,
      .cons (⟨.inl (.inl self), before, reply, middle⟩ : Call Spec S) called _ _ cut.path,
      cut.called, cut.observed, cut.permitted, cut.known, cut.selectedEq, cut.reserveBefore, cut.reserveCalled⟩⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.source_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildCut.source_cut
