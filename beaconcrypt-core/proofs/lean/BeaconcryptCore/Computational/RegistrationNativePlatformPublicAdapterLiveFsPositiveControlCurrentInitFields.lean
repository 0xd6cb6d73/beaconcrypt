-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBindingRetention
/-! Successful actual Current admission retains the binding of the SAME received Init packet in the exact allocated root-reference slot. Every replay, reservation, pin and authentication branch remains in the original computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- A successful actual replay-aware retention stores exactly its supplied Ready at exactly its returned ordinal in the SAME reached frontend. -/
theorem retain_reference_some_lookup (cells : QueryImpl CellSpec ProbComp)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (token : Nat)
    (before after : StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support (simulateQ cells ((retainReferenceH ready).run before))) :
    after.1.1.server.sessions[token]? = some (some ready) := by
  rw [retain_reference_run, simulateQ_pure, mem_support_pure_iff] at supported
  by_cases replay : before.1.1.server.consumed.contains
      (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = true
  · have consumed := RegistrationReplaySchedule.consume_replayed
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready)
      (frontendPartH before.1.1.server).consumed replay
    simp only [retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain, consumed] at supported
    cases (congrArg Prod.fst supported)
  · have absent : before.1.1.server.consumed.contains
        (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = false := Bool.eq_false_iff.mpr replay
    have consumed := RegistrationReplaySchedule.consume_fresh
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready)
      (frontendPartH before.1.1.server).consumed absent
    simp only [retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain, consumed,
      Prod.mk.injEq, RustM.ok.injEq, Option.some.injEq] at supported
    obtain ⟨ordinal, reached⟩ := supported
    subst token
    subst after
    change (before.1.1.server.sessions ++ [some ready])[before.1.1.server.sessions.length]? = some (some ready)
    simp

variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
variable (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)

/-- Any successful SAME actual reference-client run retains exactly the accepted binding in its actual allocated current slot. -/
theorem reference_client_some_binding (reserve : StateT P ProbComp Bool)
    (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit) (token : Nat)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support
      (referenceClientRun cfg reserve exposed index world stop control authenticated before)) :
    ∃ ready, after.2.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding = authenticated.binding := by
  rw [reference_client_run, mem_support_bind_iff] at supported
  obtain ⟨entry, member, finished⟩ := supported
  rcases entry with ⟨reply, middle⟩
  cases reply with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at finished
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at finished
  | ok outcome =>
    cases outcome with
    | native frame => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at finished
    | completed word completion =>
      cases completion with
      | rejected aborted => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at finished
      | beacon ready => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at finished
      | server ready =>
        rw [reference_finish_run] at finished
        obtain ⟨actual, retained, returned⟩ := OracleComp.mem_support_map_peel _ _ finished
        have sameReply : actual.1 = .ok (some token) := (congrArg Prod.fst returned).symm
        have actualEq : actual = (.ok (some token), actual.2) := Prod.ext sameReply rfl
        rw [actualEq] at retained
        have sameState : after.2 = actual.2 := congrArg (fun result => result.2.2) returned
        let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
        refine ⟨ready, ?_, server_h_binding cfg cells exposed index control .Fresh authenticated word ready before middle member⟩
        rw [sameState]
        exact retain_reference_some_lookup cells ready token middle.2 actual.2 retained

/-- Actual Current begin returns a stored capability with exactly the SAME authenticated binding after its original replay query. -/
theorem current_begin_some_binding (authenticated : registration.AuthenticatedInit) (token : Nat)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support
      (currentRun cfg exposed index world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated) before)) :
    ∃ ready, after.2.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding = authenticated.binding := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin,
    current_bind_run, mem_support_bind_iff] at supported
  obtain ⟨view, _read, continued⟩ := supported
  by_cases replay : view.1.consumed.contains (RegistrationReplaySchedule.identifier authenticated)
  · rw [ite_eq_left replay, current_pure_run] at continued
    simp at continued
  · rw [ite_eq_right replay, current_reference_run] at continued
    exact reference_client_some_binding cfg exposed index world stop cfg.reserveRegistration
      view.1.control authenticated token view.2 after continued

/-- Both original replay checks and the actual reservation preserve the SAME accepted binding whenever Current returns a stored token. -/
theorem current_after_authentication_some_binding (authenticated : registration.AuthenticatedInit) (token : Nat)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support
      (currentRun cfg exposed index world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated) before)) :
    ∃ ready, after.2.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding = authenticated.binding := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication,
    current_bind_run, mem_support_bind_iff] at supported
  obtain ⟨view, _read, continued⟩ := supported
  by_cases replay : view.1.consumed.contains (RegistrationReplaySchedule.identifier authenticated)
  · rw [ite_eq_left replay, current_pure_run] at continued
    simp at continued
  · rw [ite_eq_right replay, current_bind_run, mem_support_bind_iff] at continued
    obtain ⟨reserved, _actual, continued⟩ := continued
    cases admitted : reserved.1 with
    | false => rw [admitted, ite_eq_right Bool.false_ne_true, current_pure_run] at continued; simp at continued
    | true =>
      rw [admitted, ite_eq_left rfl] at continued
      exact current_begin_some_binding cfg exposed index world stop authenticated token reserved.2 after continued

/-- The actual Current authentication boundary retains exactly the four raw signed buffers of its SAME packet. -/
theorem current_authentication_init_fields (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      (currentRun cfg exposed index world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary (.authenticate pin packet)) before)) :
    authenticated.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  rw [current_authenticate_run] at supported
  obtain ⟨actual, member, returned⟩ := OracleComp.mem_support_map_peel _ _ supported
  have reply : actual.1 = .ok (events, .Accepted authenticated) := (congrArg Prod.fst returned).symm
  have same : actual = (.ok (events, .Accepted authenticated), actual.2) := Prod.ext reply rfl
  rw [same] at member
  exact authentication_packet_init_fields _ cfg.setup.source.crypto source.verify pin packet events authenticated
    before.2 actual.2 member

/-- The actual pin/authentication/replay/reservation/driver/retention path stores the SAME decoded Init's raw binding fields. -/
theorem current_after_pin_some_init_fields (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (token : Nat)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support
      (currentRun cfg exposed index world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin) before)) :
    ∃ ready, after.2.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, current_pure_run] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, current_pure_run] at supported
  | ok optional =>
    cases optional with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, current_pure_run] at supported
    | some pin =>
      rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
        current_bind_run, mem_support_bind_iff] at supported
      obtain ⟨checked, authenticatedSupport, continued⟩ := supported
      cases actual : checked.1 with
      | fail error => rw [actual, current_pure_run] at continued; simp at continued
      | div => rw [actual, current_pure_run] at continued; simp at continued
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication with
        | Accepted authenticated =>
          rw [actual] at continued
          obtain ⟨ready, found, bound⟩ := current_after_authentication_some_binding cfg exposed index world stop
            authenticated token checked.2 after continued
          have same : checked = (.ok (events, .Accepted authenticated), checked.2) := Prod.ext actual rfl
          rw [same] at authenticatedSupport
          have fields := current_authentication_init_fields cfg exposed index world stop pin packet
            events authenticated before checked.2 authenticatedSupport
          exact ⟨ready, found, (congrArg session.RegistrationBinding.init_fields bound).trans fields⟩
        | _ => rw [actual, current_pure_run] at continued; simp at continued

/-- Original Current pin selection and authentication store the SAME received packet's raw fields in the returned slot. -/
theorem current_accept_some_init_fields (packet : registration.InitPacket) (token : Nat)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support
      (currentRun cfg exposed index world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet) before)) :
    ∃ ready, after.2.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept,
    current_bind_run, mem_support_bind_iff] at supported
  obtain ⟨pin, _member, continued⟩ := supported
  exact current_after_pin_some_init_fields cfg exposed index world stop packet pin.1 token pin.2 after continued

/-- The actual typed-attempt update retains those SAME packet fields through its full reached state. -/
theorem current_typed_some_init_fields (packet : registration.InitPacket) (token : Nat)
    (before after : List (Option Handle) × StateH n source P KemSK)
    (supported : (.ok (some token), after) ∈ support
      (currentRun cfg exposed index world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before)) :
    ∃ ready, after.2.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
    current_bind_run, mem_support_bind_iff] at supported
  obtain ⟨ticked, _actual, continued⟩ := supported
  exact current_accept_some_init_fields cfg exposed index world stop packet token ticked.2 after continued

/-- Every successful actual public H Accept returns a slot holding exactly the SAME decoded packet's four raw signed buffers. -/
theorem accept_h_some_init_fields (packet : registration.InitPacket) (token : Nat) (observed : List (Option Handle))
    (before after : StateH n source P KemSK)
    (supported : ((.ok (some token), observed), after) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge exposed cfg.reserveRegistration index packet).run before))) :
    ∃ ready, after.1.1.server.sessions[token]? = some (some ready) ∧
      ready.agreement.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  rw [accept_h_current_run] at supported
  obtain ⟨actual, member, returned⟩ := OracleComp.mem_support_map_peel _ _ supported
  have reply : actual.1 = .ok (some token) := (congrArg (fun result => result.1.1) returned).symm
  have same : actual = (.ok (some token), actual.2) := Prod.ext reply rfl
  rw [same] at member
  have reached : after = actual.2.2 := congrArg Prod.snd returned
  rw [reached]
  exact current_typed_some_init_fields cfg exposed index world stop packet token ([], before) actual.2 member

/-- Identifying the already known actual allocated slot uses ordinary Option constructor equality, without a key or encoding inverse. -/
theorem accept_h_known_init_fields (packet : registration.InitPacket) (token : Nat) (observed : List (Option Handle))
    (before after : StateH n source P KemSK) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (found : after.1.1.server.sessions[token]? = some (some ready))
    (supported : ((.ok (some token), observed), after) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge exposed cfg.reserveRegistration index packet).run before))) :
    ready.agreement.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  obtain ⟨actual, actualFound, fields⟩ := accept_h_some_init_fields cfg exposed index world stop
    packet token observed before after supported
  have same : actual = ready := Option.some.inj (Option.some.inj (actualFound.symm.trans found))
  exact same ▸ fields

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_reference_some_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_reference_some_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_client_some_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_client_some_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_begin_some_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_begin_some_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_after_authentication_some_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_after_authentication_some_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_authentication_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_authentication_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_after_pin_some_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_after_pin_some_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_accept_some_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_accept_some_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_typed_some_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_typed_some_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_some_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_some_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_known_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_h_known_init_fields
