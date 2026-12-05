-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBundle
/-! Every corrected typed callback compiles to ordinary indexed KEM replies with actual current pool-free callbacks. The derived program keeps the complete operational Native/platform observation while separating private KEM rows and projecting only the independently billed uniform counter. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Spec old implementation current)
open RegistrationNativePlatformPublicAdapterArchivalKemNative (project)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private def buildReply (result : RustM (Option (U64 × alloc.vec.Vec U8))) : RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result
  RustM.ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

noncomputable def handler (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (OracleComp (Spec n source E KemSK))
  | .inl coin => simulateQ old (RegistrationNativeKemBeaconCompiler.trusted (.inl (.inl coin)))
  | .inr (.create edPin mlPin keyId) => simulateQ old (RegistrationNativeKemBeaconCompiler.beacon
      (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId))
  | .inr (.bundle owner) => RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup owner
  | .inr (.accept packet) => RegistrationNativePlatformPublicAdapterArchivalKemAccept.typedAccept setup checks packet
  | .inr (.build session application) => buildReply <$> current (.build session application)
  | .inr (.finish owner packet) => simulateQ old (RegistrationNativeKemBeaconCompiler.beacon
      (RegistrationNativePlatformBeaconFinish.finish setup source (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) owner packet))
  | .inr (.hmac key message) => pure (setup.hmac.eval key message)
  | .inr (.hash bytes) => simulateQ old (RegistrationNativeKemBeaconCompiler.trusted (.inl (.inr (.hash bytes))))
  | .inr (.serverSend key plaintext) => current (.record (.inl (.inl (plaintext, key))))
  | .inr (.serverRaw raw) => current (.record (.inl (.inr raw)))
  | .inr (.beaconSend owner plaintext) => current (.record (.inr (owner, .inl plaintext)))
  | .inr (.beaconRaw owner raw) => current (.record (.inr (owner, .inr raw)))

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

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

private theorem map_source {A B : Type} (free : OracleComp (Spec n source E KemSK) A)
    (native : StateT Native (StateT P ProbComp) A) (observe : A → B) (before : Native) (previous : P)
    (same : (simulateQ impl free).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack native).run (before, previous)) :
    (simulateQ impl (observe <$> free)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack (observe <$> native)).run (before, previous) := by
  have changed := congrArg (Functor.map (Prod.map observe id)) same
  simpa only [simulateQ_map, RegistrationNativePlatformPackedState.pack, StateT.run, map_apply,
    Functor.map_map, Prod.map, id_eq] using changed

private theorem build_native (session : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build session application)) =
      buildReply <$> RegistrationNativePlatformPublicAdapterArchivalKemCurrent.native setup wire route reserveFrame
        created credential view failure allocation reserveRegistration reservePeer erased helper writer (.build session application) := by
  unfold RegistrationNativePlatformOrdinaryExperiment.handler RegistrationNativePlatformExperiment.handler
    RegistrationNativePlatformPublicAdapterArchivalKemCurrent.native
  exact bind_pure_comp _ _

private theorem hmac_native (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.hmac key message)) =
      pure (setup.hmac.eval key message) := by
  unfold RegistrationNativePlatformOrdinaryExperiment.handler RegistrationNativePlatformExperiment.handler
    RegistrationNativeExperiment.handler RegistrationNativePlatformExperiment.liftNative
  funext before
  simp only [StateT.run_pure, simulateQ_pure]
  rfl

attribute [local irreducible] RegistrationNativePlatformSourceSeal.build
  RegistrationNativePlatformSourceAccept.accept RegistrationServerNativeSource.agree

/-- The exact corrected typed callback has its internally constructed ordinary indexed KEM implementation, including all source and platform failure states. -/
theorem query_source (selected : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : Native) (previous : P) :
    (simulateQ impl (handler setup checks wire selected)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected)).run (before, previous) := by
  cases selected with
  | inl coin =>
      exact RegistrationNativePlatformPublicAdapterArchivalKemNative.trusted_source setup checks wire route representation
        created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        (.inl (.inl coin)) before previous
  | inr command =>
      cases command with
      | build session application =>
          rw [build_native]
          exact map_source setup checks wire route representation created credential view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer _ _ buildReply before previous
            (RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
              created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
              (.build session application) before previous)
      | create edPin mlPin keyId =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemNative.beacon_source setup checks wire route representation
            created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            _ before previous
      | finish owner packet =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemNative.beacon_source setup checks wire route representation
            created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            _ before previous
      | bundle owner =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemBundle.program_source setup checks wire route representation
            created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            owner before previous
      | accept packet =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemAccept.typed_source setup checks wire route representation
            created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            packet before previous
      | hash bytes =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemNative.trusted_source setup checks wire route representation
            created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            (.inl (.inr (.hash bytes))) before previous
      | serverSend key plaintext =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
            created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
            (.record (.inl (.inl (plaintext, key)))) before previous
      | serverRaw raw =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
            created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
            (.record (.inl (.inr raw))) before previous
      | beaconSend owner plaintext =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
            created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
            (.record (.inr (owner, .inl plaintext))) before previous
      | beaconRaw owner raw =>
          exact RegistrationNativePlatformPublicAdapterArchivalKemCurrent.query_source setup wire route reserveFrame
            created credential view failure allocation reserveRegistration reservePeer erased helper writer checks representation
            (.record (.inr (owner, .inr raw))) before previous
      | hmac key message =>
          rw [hmac_native, RegistrationNativePlatformPackedState.pure_pack]
          simp only [handler, simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]

/-- Every adaptive current typed first phase retains its complete operational Native/platform observation through ordinary indexed KEM replies. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : Native) (previous : P) :
    (simulateQ impl (simulateQ (handler setup checks wire) work)).run (project (before, previous)) =
      Prod.map id project <$> (RegistrationNativePlatformPackedState.pack
        (simulateQ (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work)).run (before, previous) := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (fun selected => RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected))
    (fun selected => simulateQ impl (handler setup checks wire selected)) project
    (fun selected before => (query_source setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected before.1 before.2).symm) work (before, previous)
  rw [← RegistrationNativePlatformPackedState.simulate_pack] at same
  rw [← QueryImpl.simulateQ_compose]
  exact same.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemTyped.program_source
