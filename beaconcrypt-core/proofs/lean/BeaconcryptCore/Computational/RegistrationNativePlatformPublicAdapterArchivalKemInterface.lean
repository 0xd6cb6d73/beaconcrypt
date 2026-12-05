-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler
/-! The archival KEM client uses the ordinary indexed KEM interface, which returns only its original reply. Current source callbacks without a KEM operation run in a separate pool-free ambient service on the same client and external platform; no private sampler receipt is an oracle reply. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemServerState (State mask)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Client" => State n source

inductive Request (E : Type) where
  | pin
  | authenticate (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
  | reserve
  | retain (accepted : agreement.ServerAgreement)
  | build (handle : Nat) (application : Option (Slice U8))
  | record (query : PqxdhRecordLiftInterface.RecordQuery)
  | writer (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain)

abbrev Current (E : Type) : OracleSpec (Request E)
  | .pin => RustM (core.option.Option session.ServerAuthenticationPin)
  | .authenticate _ _ => RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication)
  | .reserve => Bool
  | .retain _ => RustM (Option Nat)
  | .build _ _ => RustM (Option (U64 × alloc.vec.Vec U8))
  | .record query => (PqxdhRecordLiftInterface.RecordSpec .O).Range query
  | .writer query => (AdapterRegistrationWriterRequestMonad.Spec E).Range query

abbrev Ambient (n : Nat) (source : RegistrationNativeMldsa.Source) (E : Type) :=
  RegistrationNativeKemServerInterface.Ambient n source + Current E
abbrev Spec (n : Nat) (source : RegistrationNativeMldsa.Source) (E KemSK : Type) :=
  RegistrationNativeKemInterface.Spec (Ambient n source E) KemSK

def old : QueryImpl (RegistrationNativeKemServerInterface.Spec n source KemSK)
    (OracleComp (Spec n source E KemSK))
  | .inl query => (Spec n source E KemSK).query (.inl (.inl query))
  | .inr query => (Spec n source E KemSK).query (.inr query)

def current (query : (Current E).Domain) : OracleComp (Spec n source E KemSK) ((Current E).Range query) :=
  (Spec n source E KemSK).query (.inl (.inr query))

def server (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value) :
    StateT Client (StateT P ProbComp) Value := fun before =>
  (fun result => (result.1, mask { before with server := result.2 })) <$> work.run before.server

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

noncomputable def localService : QueryImpl (Current E) (StateT Client (StateT P ProbComp))
  | .pin => server (RegistrationNativePlatformSourceBuild.pin RegistrationNativePlatformMldsaProgram.coins)
  | .authenticate pin packet => server (RegistrationNativePlatformSourceAccept.authenticate
      RegistrationNativePlatformMldsaProgram.coins setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route source.verify pin packet)
  | .reserve => StateT.lift reserveRegistration
  | .retain accepted => server (RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationServerNativeSource.retain created accepted))
  | .build handle application => server (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
      setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
      (RegistrationNativeMldsa.owned source credential) helper writer handle application)
  | .record query => fun before => Prod.map id mask <$>
      (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route query).run before
  | .writer query => StateT.lift (writer query)

noncomputable def ambientService : QueryImpl (Ambient n source E) (StateT (Client × P) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativeKemServerInterface.other setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
        representation created query).run before.1
  | .inr query => RegistrationNativePlatformPackedState.pack
      (localService setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query)

noncomputable def implementation : QueryImpl (Spec n source E KemSK)
    (StateT ((Client × P) × PqxdhLiveKemBirth.Pool KemSK) ProbComp) :=
  RegistrationNativeKemInterface.source setup.baseImpl setup.kem (Ambient n source E)
    (ambientService setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer)

/-- Reusing the proved local native KEM compiler retains the same reached private pool and current platform without adding a sampler-cost reply. -/
theorem old_query (selected : (RegistrationNativeKemServerInterface.Spec n source KemSK).Domain)
    (before : Client) (previous : P) (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (old selected)).run ((before, previous), pool) =
      (fun result => (result.1, ((result.2.1, previous), result.2.2))) <$>
        (RegistrationNativeKemServerInterface.source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
          representation created selected).run (before, pool) := by
  rcases selected with selected | (selected | key) <;>
    simp only [old, simulateQ_spec_query, implementation, RegistrationNativeKemInterface.source,
      ambientService, RegistrationNativeKemServerInterface.source, StateT.run, StateT.lift,
      bind_pure_comp, Functor.map_map]; rfl

/-- Arbitrary local native KEM continuations retain the same whole client/pool state and the untouched shared platform. -/
theorem old_program (work : OracleComp (RegistrationNativeKemServerInterface.Spec n source KemSK) Value)
    (before : Client) (previous : P) (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (simulateQ old work)).run ((before, previous), pool) =
      (fun result => (result.1, ((result.2.1, previous), result.2.2))) <$>
        (simulateQ (RegistrationNativeKemServerInterface.source setup (RegistrationNativeWire.ledgerCodec wire) checks route source.verify
          representation created) work).run (before, pool) := by
  induction work using OracleComp.inductionOn generalizing before pool with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind selected next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [old_query setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer, bind_map_left]
      exact bind_congr fun result => ih result.1 result.2.1 result.2.2

/-- Actual pool-free source work retains the same current platform and leaves every private KEM row untouched. -/
theorem current_query (selected : (Current E).Domain)
    (before : Client) (previous : P) (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (simulateQ (implementation setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) (current selected)).run ((before, previous), pool) =
      (fun result => (result.1, (result.2, pool))) <$>
        (RegistrationNativePlatformPackedState.pack
          (localService setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected)).run
            (before, previous) := by
  simp only [current, simulateQ_spec_query, implementation, RegistrationNativeKemInterface.source,
    ambientService, StateT.run]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.old_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.current_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.current_query
