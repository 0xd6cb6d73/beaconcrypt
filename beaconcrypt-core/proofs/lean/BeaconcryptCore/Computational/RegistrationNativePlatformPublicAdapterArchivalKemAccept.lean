-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition
/-! The complete current Server acceptance controller opens its ordinary indexed KEM leaf after actual pin recomputation, mandatory authentication, replay and stateful reservation. Earlier generated classical scalars and every failure state remain part of the projected execution. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec old implementation current)
open RegistrationNativePlatformPublicAdapterArchivalKemNative (project)
open RegistrationNativePlatformPublicAdapterArchivalKemComposition (Models bind_models pure_models)
variable {n : Nat} {I KemSK P E Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

noncomputable def afterAuthentication (setup : Setup base KemSK) (checks : Checks)
    (authenticated : registration.AuthenticatedInit) : OracleComp (Spec n source E KemSK) (RustM (Option Nat)) := do
  let before ← simulateQ old RegistrationNativeKemServerInterface.get
  if before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
  else do
    let admitted ← current .reserve
    if admitted then do
      let completed ← simulateQ old (RegistrationNativeKemSdkCompiler.begin setup checks authenticated)
      match completed with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.ServerComplete accepted) => current (.retain accepted)
      | .ok _ => pure (.ok none)
    else pure (.ok none)

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "impl" => implementation (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "localNative" => RegistrationNativePlatformPublicAdapterArchivalKemCurrent.native (n := n) setup wire route reserveFrame
  created credential view failure allocation reserveRegistration reservePeer erased helper writer

private def nativeGet : StateT Native (StateT P ProbComp) (RegistrationNativeKemServerState.State n source) :=
  fun before => pure (RegistrationNativeKemServerState.project before, before)

private noncomputable def nativeAfterAuthentication (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) : StateT Native (StateT P ProbComp) (RustM (Option Nat)) := do
  let before ← nativeGet
  if before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
  else do
    let admitted ← localNative .reserve
    if admitted then do
      let completed ← RegistrationNativePlatformExperiment.liftNative RegistrationNativePlatformMldsaProgram.coins
        (RegistrationNativeExperiment.server (RegistrationServerNativeSource.agree setup checks representation created packet authenticated))
      match completed with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.ServerComplete accepted) => localNative (.retain accepted)
      | .ok _ => pure (.ok none)
    else pure (.ok none)

private theorem pure_source (value : Value) :
    Models (project (n := n)) (RegistrationNativePlatformPackedState.pack (pure value : StateT Native (StateT P ProbComp) Value))
      (simulateQ impl (pure value)) := by
  rw [RegistrationNativePlatformPackedState.pure_pack, simulateQ_pure]
  exact pure_models project value

private theorem bind_source (free : OracleComp (Spec n source E KemSK) Value)
    (native : StateT Native (StateT P ProbComp) Value)
    (freeNext : Value → OracleComp (Spec n source E KemSK) Next)
    (nativeNext : Value → StateT Native (StateT P ProbComp) Next)
    (first : Models (project (n := n)) (RegistrationNativePlatformPackedState.pack native) (simulateQ impl free))
    (following : ∀ value, Models (project (n := n)) (RegistrationNativePlatformPackedState.pack (nativeNext value))
      (simulateQ impl (freeNext value))) :
    Models (project (n := n)) (RegistrationNativePlatformPackedState.pack (native >>= nativeNext)) (simulateQ impl (free >>= freeNext)) := by
  rw [RegistrationNativePlatformPackedState.bind_pack, simulateQ_bind]
  exact bind_models project _ _ _ _ first following

private theorem current_models (selected : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Models (project (n := n)) (RegistrationNativePlatformPackedState.pack (localNative selected)) (simulateQ impl (current selected)) :=
  fun before => (RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
    created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
    selected before.1 before.2).symm

private theorem afterAuthentication_models (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Models (project (n := n)) (RegistrationNativePlatformPackedState.pack
      (nativeAfterAuthentication setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer packet authenticated))
      (simulateQ impl (afterAuthentication setup checks authenticated)) := by
  unfold nativeAfterAuthentication afterAuthentication
  apply bind_source
  · exact fun before => (RegistrationNativePlatformPublicAdapterArchivalKemState.get_source setup checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      before.1 before.2).symm
  · intro before
    by_cases repeated : before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated)
    · simp only [repeated, ite_true]
      exact pure_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer _
    · simp only [repeated, Bool.false_eq_true, ite_false]
      apply bind_source
      · exact current_models setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer .reserve
      · intro admitted
        cases admitted with
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact pure_source setup checks wire route representation created credential view failure allocation
              reserveRegistration reservePeer reserveFrame erased helper writer _
        | true =>
            simp only [ite_true]
            apply bind_source
            · exact fun before => (RegistrationNativePlatformPublicAdapterArchivalKemNative.agree_source setup checks wire route
                representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
                packet authenticated before.1 before.2).symm
            · intro completed
              cases completed with
              | fail error | div =>
                  exact pure_source setup checks wire route representation created credential view failure allocation
                    reserveRegistration reservePeer reserveFrame erased helper writer _
              | ok effect =>
                  cases effect <;> first
                    | exact current_models setup checks wire route representation created credential view failure allocation
                        reserveRegistration reservePeer reserveFrame erased helper writer _
                    | exact pure_source setup checks wire route representation created credential view failure allocation
                        reserveRegistration reservePeer reserveFrame erased helper writer _

omit primitive in
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
omit primitive in
private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
omit primitive in
private theorem get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl
omit primitive in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

attribute [local irreducible] RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain RegistrationReplaySchedule.begin

private theorem native_afterAuthentication (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    nativeAfterAuthentication (n := n) setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer packet authenticated =
      RegistrationNativePlatformExperiment.server
        (RegistrationNativePlatformServerSdk.afterAuthentication RegistrationNativePlatformMldsaProgram.coins setup checks
          (StateT.lift reserveRegistration) representation created packet authenticated) := by
  funext before previous
  simp only [nativeAfterAuthentication, nativeGet, RegistrationNativePlatformExperiment.server,
    RegistrationNativePlatformServerSdk.afterAuthentication, StateT.run, bind_apply, pure_apply,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
    RegistrationNativeKemServerState.ofNative, RegistrationNativeKemServerState.maskServer, pure_bind]
  simp only [get_apply, pure_bind, map_apply, RegistrationNativePlatformPublicAdapterArchivalKemCurrent.native]
  by_cases repeated : before.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated)
  · simp only [repeated, ite_true, pure_apply, map_pure, Prod.map, id_eq]
  · simp only [repeated, Bool.false_eq_true, ite_false, bind_apply, StateT.lift, bind_pure_comp,
      map_bind]
    simp only [map_apply, bind_map_left]
    apply bind_congr
    rintro ⟨admitted, platform⟩
    cases admitted with
    | false => simp only [Bool.false_eq_true, ite_false, pure_apply, map_pure, Prod.map, id_eq]
    | true =>
        simp only [Prod.map, id_eq, ite_true, bind_apply, RegistrationNativePlatformExperiment.liftNative,
          RegistrationNativePlatformServerSdk.liftNative,
          RegistrationNativePlatformMldsaProgram.lift_coins, StateT.lift, bind_pure_comp,
          map_bind, bind_map_left]
        simp only [StateT.run, RegistrationNativeExperiment.server, bind_map_left]
        apply bind_congr
        rintro ⟨completed, current⟩
        cases completed with
        | fail error | div => simp only [pure_apply, map_pure, Prod.map, id_eq]
        | ok effect =>
            cases effect <;> simp only [pure_apply, map_pure, Prod.map, id_eq,
              RegistrationNativePlatformExperiment.server, RegistrationNativePlatformServerSdk.liftNative,
              RegistrationNativePlatformMldsaProgram.lift_coins, StateT.run, map_apply]


/-- Replay, stateful reservation, actual KEM agreement and one-use retention retain their exact current source result in the ordinary indexed client. -/
theorem afterAuthentication_source (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Native) (previous : P) :
    (simulateQ impl (afterAuthentication setup checks authenticated)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.server
          (RegistrationNativePlatformServerSdk.afterAuthentication RegistrationNativePlatformMldsaProgram.coins setup checks
            (StateT.lift reserveRegistration) representation created packet authenticated))).run (before, previous) := by
  have same := afterAuthentication_models setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer packet authenticated (before, previous)
  rw [native_afterAuthentication] at same
  exact same.symm

omit primitive in
private theorem server_bind (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value)
    (next : Value → StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Next) :
    RegistrationNativePlatformExperiment.server (KemSK := KemSK) (source := source) (work >>= next) =
      RegistrationNativePlatformExperiment.server work >>= fun value => RegistrationNativePlatformExperiment.server (next value) := by
  funext before
  simp only [RegistrationNativePlatformExperiment.server, StateT.run, bind_apply, map_bind, bind_map_left]

omit primitive in
private theorem server_pure (value : Value) :
    RegistrationNativePlatformExperiment.server (n := n) (KemSK := KemSK) (source := source)
      (pure value : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value) = pure value := by
  funext before
  simp only [RegistrationNativePlatformExperiment.server, StateT.run, pure_apply, map_pure]

noncomputable def afterPin (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) : OracleComp (Spec n source E KemSK) (RustM (Option Nat)) :=
  match pin with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok .None => pure (.ok none)
  | .ok (.Some pin) => do
      let checked ← current (.authenticate pin packet)
      match checked with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (_events, .Accepted authenticated) => afterAuthentication setup checks authenticated
      | .ok _ => pure (.ok none)

private theorem afterPin_models (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Models (project (n := n)) (RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformExperiment.server
        (RegistrationNativePlatformSourceAccept.afterPin RegistrationNativePlatformMldsaProgram.coins setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks
          (StateT.lift reserveRegistration) route source.verify representation created packet pin)))
      (simulateQ impl (afterPin setup checks packet pin)) := by
  unfold afterPin RegistrationNativePlatformSourceAccept.afterPin
  cases pin with
  | fail error | div =>
      rw [server_pure]
      exact pure_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer _
  | ok optional =>
      cases optional with
      | none =>
          rw [server_pure]
          exact pure_source setup checks wire route representation created credential view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer _
      | some pin =>
          rw [server_bind]
          apply bind_source
          · exact current_models setup checks wire route representation created credential view failure allocation
              reserveRegistration reservePeer reserveFrame erased helper writer (.authenticate pin packet)
          · intro checked
            cases checked with
            | fail error | div =>
                rw [server_pure]
                exact pure_source setup checks wire route representation created credential view failure allocation
                  reserveRegistration reservePeer reserveFrame erased helper writer _
            | ok output =>
                rcases output with ⟨events, outcome⟩
                cases outcome <;> first
                  | exact fun before => (afterAuthentication_source setup checks wire route representation created credential view failure allocation
                      reserveRegistration reservePeer reserveFrame erased helper writer packet _ before.1 before.2).symm
                  | rw [server_pure]
                    exact pure_source setup checks wire route representation created credential view failure allocation
                      reserveRegistration reservePeer reserveFrame erased helper writer _

noncomputable def accept (packet : registration.InitPacket) : OracleComp (Spec n source E KemSK) (RustM (Option Nat)) := do
  let pin ← current .pin
  afterPin setup checks packet pin

private theorem accept_models (packet : registration.InitPacket) :
    Models (project (n := n)) (RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformExperiment.server
        (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks
          reserveRegistration route source.verify representation created packet)))
      (simulateQ impl (accept setup checks packet)) := by
  unfold accept RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceAccept.acceptWith
  rw [server_bind]
  exact bind_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _ _ _ _
    (current_models setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer .pin)
    (afterPin_models setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer packet)

/-- The complete current pin-aware mandatory-authentication acceptance controller, including every failed prefix, has its derived ordinary indexed KEM client. -/
theorem accept_source (packet : registration.InitPacket) (before : Native) (previous : P) :
    (simulateQ impl (accept setup checks packet)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformExperiment.server
          (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks
            reserveRegistration route source.verify representation created packet))).run (before, previous) :=
  (accept_models setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer packet (before, previous)).symm

noncomputable def typedAccept (packet : registration.InitPacket) : OracleComp (Spec n source E KemSK) (RustM (Option Nat)) := do
  simulateQ old (RegistrationNativeKemServerInterface.modify fun before => { before with parsedAccepts := before.parsedAccepts + 1 })
  accept setup checks packet

/-- The exact actual corrected typed Accept callback retains its parsed-attempt increment and all native, classical, platform and private KEM poststates through ordinary indexed replies. -/
theorem typed_source (packet : registration.InitPacket) (before : Native) (previous : P) :
    (simulateQ impl (typedAccept setup checks packet)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.accept packet)))).run (before, previous) := by
  have same : Models (project (n := n)) (RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.accept packet))))
      (simulateQ impl (typedAccept setup checks packet)) := by
    unfold typedAccept RegistrationNativePlatformOrdinaryExperiment.handler RegistrationNativePlatformExperiment.handler
    exact bind_source setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer _ _ _ _
      (fun before => (RegistrationNativePlatformPublicAdapterArchivalKemState.increment_source setup checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        before.1 before.2).symm)
      (fun _ => accept_models setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer packet)
  exact (same (before, previous)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterAuthentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept.afterAuthentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept.accept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept.typed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept.typed_source
