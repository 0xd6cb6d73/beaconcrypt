-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners
/-! Direct field frames for the changed-root source model. Its root/cache interface cannot alter the actual Native coordinate. Concrete native get/put and Current services keep their literal source semantics; later controller proofs discharge all use of put and known-only installation internally. No invariant is transported by a security distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native Ambient)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (RootSpec State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E Cache A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (root : QueryImpl RootSpec (StateT Cache ProbComp)) (exposed : Bool)

variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : Checks) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "actualAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "service" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup actualAmbient selected pairs publicKey challenge candidate root exposed

open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase (Keeps)
open RegistrationNativePlatformPublicAdapterArchivalWordLiteral (ActualSpec Literal compile)
open RegistrationNativePlatformPublicAdapterArchivalWordAmbient (sourceAmbient)
local notation "Lit" => Literal (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Known" => RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "bundleHandler" => RegistrationNativePlatformPublicAdapterArchivalRootServer.embed ∘ₛ
  (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (n := n) (source := source) (E := E) (KemSK := KemSK))

omit primitive in
private theorem body_literal (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (allowed : AllQueriesSatisfy work (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed (E := E) (KemSK := KemSK))) :
    AllQueriesSatisfy (simulateQ bundleHandler work) Lit := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    apply allQueriesSatisfy_bind
    · rcases query with (worldQuery | kemQuery) | writerQuery
      · simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff]
        trivial
      · exact False.elim ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1
      · simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.current, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          simulateQ_spec_query, allQueriesSatisfy_query_iff]
        trivial
    · intro reply
      exact ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)

omit primitive in
private theorem body_known (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (allowed : AllQueriesSatisfy work (fun query => ¬RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.Bad (E := E) (KemSK := KemSK) query)) :
    AllQueriesSatisfy (simulateQ bundleHandler work) Known := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    apply allQueriesSatisfy_bind
    · rcases query with (worldQuery | (otherQuery | kemQuery)) | writerQuery
      · simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff]
        cases worldQuery with
        | inl coin => trivial
        | inr capability => exact ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1
      · simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff]
        trivial
      · cases kemQuery <;> simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff] <;> trivial
      · simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.current, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          simulateQ_spec_query, allQueriesSatisfy_query_iff]
        trivial
    · intro reply
      exact ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)

private def convert (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) ×
    RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :=
  ((do let optional ← result.1.1
       .ok (optional.map TranscriptAuthParts.absSlice), result.1.2), result.2)

omit primitive in
/-- Dynamic source Bundle retains its exact public byte conversion in the same opening/body/current-commit AST. -/
theorem shape (index : Nat) :
    simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := source) (E := E) setup index) = (do
        let opened ← sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl .get)
        let result ← convert <$> simulateQ bundleHandler
          (((RegistrationNativePlatformGenericBundle.program E setup source index).run opened.beacons).run
            (RegistrationWorldAgreementCompiler.erase opened.server.world))
        simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query,
    QueryImpl.simulateQ_compose, bind_map_left, convert,
    RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit, sourceAmbient]
  rfl

/-- Literal actual dynamic Bundle preserves both fields under arbitrary changed-root/cache replies, including every source writer refusal. -/
theorem bundle (index : Nat) :
    Keeps (simulateQ service (compile (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := source) (E := E) setup index))
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal setup index))) := by
  have same := shape (n := n) (source := source) (E := E) setup index
  have afterLiteral := same ▸ (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal (E := E) setup index)
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_congr same _ afterLiteral]
  apply RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.owner_keeps
  · intro opened
    apply (isQueryBound_map_iff _ _ () _ _).mpr
    exact body_literal _ (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe setup index opened.beacons _)
  · intro opened
    apply (isQueryBound_map_iff _ _ () _ _).mpr
    apply body_known
    classical
    apply (isQueryBoundP_zero_iff _ _).mp
    simpa only [not_not] using RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram.program setup index opened.beacons
      (RegistrationWorldAgreementCompiler.erase opened.server.world)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle.shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle.shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBundle.bundle
