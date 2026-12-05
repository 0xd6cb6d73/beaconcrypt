-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps
import BeaconcryptCore.Computational.RegistrationNativeKemFullFootprint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicKemBundleCaps
/-! The executable archival KEM compiler preserves concrete indexed creation and zero private-key-reveal bills. Local state reads, the classical archive and post queries add no private KEM capability. These are primitive-query bills rather than runtime bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec Ambient old current)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

abbrev predicate (kind : Kind) := RegistrationNativeKemCompilerFootprint.predicate (Ambient n source E) KemSK kind

/-- The ordinary same-reply KEM embedding preserves each concrete indexed creation/reveal bill. -/
theorem old_bound (kind : Kind) (work : OracleComp (RegistrationNativeKemServerInterface.Spec n source KemSK) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP
      (RegistrationNativeKemCompilerFootprint.predicate (RegistrationNativeKemServerInterface.Ambient n source) KemSK kind) cap) :
    (simulateQ (old (E := E)) work).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded
  intro selected
  rcases selected with selected | (selected | key)
  · simp [old, predicate, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases selected <;> cases kind <;>
      simp [old, predicate, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · simp [old, predicate, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- The actual current callbacks are pool-free ambient work and request no private indexed capability. -/
theorem current_zero (kind : Kind) (selected : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    (current (n := n) (source := source) (KemSK := KemSK) selected).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  simp [current, predicate, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

private theorem get_zero (kind : Kind) :
    (simulateQ (old (E := E)) (RegistrationNativeKemServerInterface.get (n := n) (mlSource := source) (KemSK := KemSK))).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  apply old_bound kind _ 0
  simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

private theorem put_zero (kind : Kind) (after : RegistrationNativeKemServerState.State n source) :
    (simulateQ (old (E := E)) (RegistrationNativeKemServerInterface.put (KemSK := KemSK) after)).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  apply old_bound kind _ 0
  simp [RegistrationNativeKemServerInterface.put, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

private theorem modify_zero (kind : Kind)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    (simulateQ (old (E := E)) (RegistrationNativeKemServerInterface.modify (KemSK := KemSK) change)).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  simp only [RegistrationNativeKemServerInterface.modify, simulateQ_bind]
  exact isQueryBoundP_bind (get_zero kind) (fun before _ => put_zero kind (change before))

private theorem begin_zero (setup : Setup base KemSK) (checks : Checks) (kind : Kind)
    (authenticated : registration.AuthenticatedInit) :
    (simulateQ (old (E := E)) (RegistrationNativeKemSdkCompiler.begin (n := n) (mlSource := source) setup checks authenticated)).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  apply old_bound kind _ 0
  unfold RegistrationNativeKemSdkCompiler.begin
  apply isQueryBoundP_bind (m := 0)
  · simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · intro before _reached
    exact RegistrationNativeKemServerFootprint.agreement_zero setup checks kind _

private theorem afterAuthentication_zero (setup : Setup base KemSK) (checks : Checks) (kind : Kind)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterAuthentication (n := n) (source := source) (E := E)
      setup checks authenticated).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterAuthentication
  apply isQueryBoundP_bind (m := 0) (get_zero kind)
  intro before _reached
  repeat first
    | exact isQueryBoundP_pure _ _ _
    | exact current_zero kind _
    | (apply isQueryBoundP_bind (m := 0) (current_zero kind .reserve); intro admitted _reached)
    | (apply isQueryBoundP_bind (m := 0) (begin_zero setup checks kind authenticated); intro completed _reached)
    | split

private theorem afterPin_zero (setup : Setup base KemSK) (checks : Checks) (kind : Kind)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    (RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterPin (n := n) (source := source) (E := E)
      setup checks packet pin).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterPin
  cases pin with
  | fail error | div => trivial
  | ok optional =>
      cases optional with
      | none => trivial
      | some pin =>
          apply isQueryBoundP_bind (m := 0) (current_zero kind (.authenticate pin packet))
          intro checked _reached
          cases checked with
          | fail error | div => trivial
          | ok output =>
              rcases output with ⟨events, outcome⟩
              cases outcome <;> first
                | exact afterAuthentication_zero setup checks kind _
                | trivial

private theorem accept_zero (setup : Setup base KemSK) (checks : Checks) (kind : Kind)
    (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalKemAccept.accept (n := n) (source := source) (E := E)
      setup checks packet).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemAccept.accept
  exact isQueryBoundP_bind (current_zero kind .pin) (fun pin _ => afterPin_zero setup checks kind packet pin)

private theorem typedAccept_zero (setup : Setup base KemSK) (checks : Checks) (kind : Kind)
    (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalKemAccept.typedAccept (n := n) (source := source) (E := E)
      setup checks packet).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemAccept.typedAccept
  exact isQueryBoundP_bind (modify_zero kind _) (fun _ _ => accept_zero setup checks kind packet)

private theorem trusted_zero (kind : Kind) (selected : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicKemBundleCaps.Native.Allowed selected) :
    (simulateQ (old (E := E)) (RegistrationNativeKemBeaconCompiler.trusted (mlSource := source) selected)).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  apply old_bound kind _ 0
  rcases selected with selected | (selected | (selected | key))
  · simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemCompilerFootprint.predicate,
      isQueryBoundP_query_iff]
  · simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases selected <;> simp_all [RegistrationNativePlatformPublicKemBundleCaps.Native.Allowed,
      RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

private theorem allowed_zero {J A : Type} {spec : OracleSpec J} (kind : Kind) (allowed : J → Prop)
    (implementation : QueryImpl spec (OracleComp (Spec n source E KemSK)))
    (quiet : ∀ selected, allowed selected → (implementation selected).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0)
    (work : OracleComp spec A) (safe : AllQueriesSatisfy work allowed) :
    (simulateQ implementation work).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, isQueryBoundP_pure]
  | query_bind selected next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact isQueryBoundP_bind (quiet selected safe.1) (fun reply _ => ih reply (safe.2 reply))

private theorem bundle_step_zero (kind : Kind)
    (selected : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicKemBundleCaps.Allowed selected) :
    (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source) selected).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  cases selected with
  | inl selected => exact trusted_zero kind selected allowed
  | inr selected => exact current_zero kind (.writer selected)

private theorem bundle_zero (setup : Setup base KemSK) (kind : Kind) (index : Nat) :
    (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := source) (E := E) setup index).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemBundle.program
  apply isQueryBoundP_bind (m := 0) (get_zero kind)
  intro before _reached
  apply isQueryBoundP_bind (m := 0)
  · exact allowed_zero kind RegistrationNativePlatformPublicKemBundleCaps.Allowed
      RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (bundle_step_zero kind) _
      (RegistrationNativePlatformPublicKemBundleCaps.program_free setup index before.beacons
        (RegistrationWorldAgreementCompiler.erase before.server.world))
  · intro result _reached
    apply isQueryBoundP_bind (m := 0) (get_zero kind)
    intro reached _reached
    apply isQueryBoundP_bind (m := 0) (put_zero kind _)
    intro unused _reached
    trivial

/-- Every actual corrected typed callback has its derived indexed creation/reveal bill; only an explicit Create command can create a private row. -/
theorem typed_step (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (kind : Kind) (selected : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler (n := n) (source := source) (E := E)
      setup checks wire selected).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind)
      (if kind = .create ∧ RegistrationNativeRawAdapter.kind selected = 1 then 1 else 0) := by
  cases selected with
  | inl coin =>
      simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
        trusted_zero (n := n) (source := source) (E := E) (KemSK := KemSK) kind (.inl (.inl coin)) trivial
  | inr command =>
      cases command with
      | create edPin mlPin keyId =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            old_bound (n := n) (source := source) (E := E) kind _ _
              (RegistrationNativeKemCompilerFootprint.beacon_bound kind _ _
                (RegistrationNativeKemBeaconFootprint.create_bound setup kind edPin mlPin keyId))
      | finish owner packet =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            old_bound (n := n) (source := source) (E := E) kind _ 0
              (RegistrationNativeKemCompilerFootprint.beacon_bound kind _ 0
                (RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps.finish_zero setup kind
                  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) owner packet))
      | bundle owner =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            bundle_zero (n := n) (source := source) (E := E) setup kind owner
      | accept packet =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            typedAccept_zero (n := n) (source := source) (E := E) setup checks kind packet
      | build session application =>
          simpa only [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, isQueryBoundP_map_iff,
            RegistrationNativeRawAdapter.kind, show (4 : Fin 12) ≠ 1 by decide, and_false, ite_false] using
              current_zero (n := n) (source := source) (KemSK := KemSK) kind (.build session application)
      | hash bytes =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            trusted_zero (n := n) (source := source) (E := E) (KemSK := KemSK) kind (.inl (.inr (.hash bytes))) trivial
      | hmac key message => simp [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind]
      | serverSend key plaintext =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            current_zero (n := n) (source := source) (KemSK := KemSK) kind (.record (.inl (.inl (plaintext, key))))
      | serverRaw raw =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            current_zero (n := n) (source := source) (KemSK := KemSK) kind (.record (.inl (.inr raw)))
      | beaconSend owner plaintext =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            current_zero (n := n) (source := source) (KemSK := KemSK) kind (.record (.inr (owner, .inl plaintext)))
      | beaconRaw owner raw =>
          simpa [RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeRawAdapter.kind] using
            current_zero (n := n) (source := source) (KemSK := KemSK) kind (.record (.inr (owner, .inr raw)))

/-- Arbitrary typed continuations inherit the exact creation/reveal bill from their concrete command predicate. -/
theorem typed_bound (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (kind : Kind) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (fun selected => kind = .create ∧ RegistrationNativeRawAdapter.kind selected = 1) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler (n := n) (source := source) (E := E)
      setup checks wire) work).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded
  exact typed_step setup checks wire kind

/-- Every post client makes zero indexed creation/reveal queries, for all adaptive HMAC/hash/coin replies. -/
theorem post_zero (setup : Setup base KemSK) (kind : Kind)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemPost.free (n := n) (source := source) (E := E) setup) work).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false work 0)
  intro selected
  cases selected with
  | inl coin => exact trusted_zero kind (.inl (.inl coin)) trivial
  | inr selected =>
      cases selected with
      | hmac key message => trivial
      | hash bytes => exact trusted_zero kind (.inl (.inr (.hash bytes))) trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.old_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.old_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.current_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.current_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.typed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.typed_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.post_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps.post_zero
