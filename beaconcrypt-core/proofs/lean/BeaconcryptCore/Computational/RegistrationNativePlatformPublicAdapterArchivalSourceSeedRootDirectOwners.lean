-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram
/-! Direct field frames for the changed-root source model. Its root/cache interface cannot alter the actual Native coordinate. Concrete native get/put and Current services keep their literal source semantics; later controller proofs discharge all use of put and known-only installation internally. No invariant is transported by a security distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners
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

open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase (Keeps fields pure_keeps bind_keeps map_keeps)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral (compile_bind compile_ambient compile_safe ambient_literal)
open RegistrationNativePlatformPublicAdapterArchivalWordLiteral (ActualSpec Literal compile)
open RegistrationNativePlatformPublicAdapterArchivalWordAmbient (sourceAmbient wordAmbient)
local notation "Lit" => Literal (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Known" => RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.Allowed (n := n) (source := source) (E := E) (KemSK := KemSK)

private theorem literal_keeps (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (literal : AllQueriesSatisfy work Lit) (known : AllQueriesSatisfy work Known) :
    Keeps (simulateQ service (compile work literal)) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.program_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ (compile_safe work literal known)

private theorem literal_bind_keeps (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (next : A → OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) B)
    (first : AllQueriesSatisfy work Lit) (later : ∀ value, AllQueriesSatisfy (next value) Lit)
    (firstFrame : Keeps (simulateQ service (compile work first)))
    (laterFrame : ∀ value, Keeps (simulateQ service (compile (next value) (later value))))
    (whole : AllQueriesSatisfy (work >>= next) Lit) : Keeps (simulateQ service (compile (work >>= next) whole)) := by
  rw [compile_bind work next first later]
  simp only [simulateQ_bind]
  exact bind_keeps _ _ firstFrame laterFrame

private theorem get_keeps : Keeps (simulateQ service
    (compile (sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl .get))
      ((allQueriesSatisfy_query_iff _ _).mpr trivial))) := by
  intro before result supported
  change result ∈ support ((service (.inl (.inl .get))).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run, mem_support_pure_iff] at supported
  cases supported
  rfl

private theorem commit_keeps (body : (A × RegistrationNativeBeaconFrontend.State source) ×
    RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (literal : AllQueriesSatisfy (simulateQ (sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK))
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)) Lit) :
    Keeps (simulateQ service (compile (simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)) literal)) := by
  rw [compile_ambient]
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.commit_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer body

/-- A literal owner wrapper retains its original get/body/get/put flow and source fields whenever the inner source controller uses only known-install effects. -/
theorem owner_keeps
    (body : RegistrationNativeKemServerState.State n source → OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))
      ((A × RegistrationNativeBeaconFrontend.State source) × RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State))
    (bodyLiteral : ∀ opened, AllQueriesSatisfy (body opened) Lit)
    (bodyKnown : ∀ opened, AllQueriesSatisfy (body opened) Known)
    (literal : AllQueriesSatisfy (do
      let opened ← sourceAmbient (.inl .get)
      let result ← body opened
      simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result)) Lit) :
    Keeps (simulateQ service (compile (do
      let opened ← sourceAmbient (.inl .get)
      let result ← body opened
      simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result)) literal)) := by
  apply literal_bind_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl .get)) _
    ((allQueriesSatisfy_query_iff _ _).mpr trivial)
    (fun opened => allQueriesSatisfy_bind (bodyLiteral opened) (fun result => ambient_literal (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result)))
    (get_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
  intro opened
  exact literal_bind_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _
    (bodyLiteral opened) (fun result => ambient_literal (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result))
    (literal_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ (bodyLiteral opened) (bodyKnown opened))
    (fun result => commit_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer result
        (ambient_literal (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result))) _

omit primitive in
/-- Actual trusted source calls translate the no-hidden-install audit into the literal compiler's known-effect audit. -/
theorem trusted_known (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (known : AllQueriesSatisfy work (fun query => ¬RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Hidden (KemSK := KemSK) query)) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E)) work) Known := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    apply allQueriesSatisfy_bind
    · rcases query with worldQuery | (otherQuery | kemQuery)
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.compose,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff]
        cases worldQuery with
        | inl coin => trivial
        | inr capability => exact ((allQueriesSatisfy_query_bind_iff _ _ _).mp known).1
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.compose,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff]
        trivial
      · cases kemQuery <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.compose,
          RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, allQueriesSatisfy_query_iff] <;> trivial
    · intro reply
      exact ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp known).2 reply)

omit primitive in
/-- The original owner wrapper is the exact literal opening/body/current-commit program. -/
theorem beacon_shape (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A) :
    simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.beacon work)) = (do
        let opened ← sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl .get)
        let result ← simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E))
          ((work.run opened.beacons).run (RegistrationWorldAgreementCompiler.erase opened.server.world))
        simulateQ sourceAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit result)) := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.simulateQ_compose,
    RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit, sourceAmbient]
  rfl

/-- Actual constructor-like owner controllers retain both source fields under changed-root interpretation; both source audits are derived at their concrete callers. -/
theorem beacon_keeps (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (literal : RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.Quiet work)
    (known : RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Quiet work) :
    Keeps (simulateQ service (compile (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.beacon work)))
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal work literal))) := by
  have same := beacon_shape (E := E) work
  have afterLiteral := same ▸ (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal (E := E) work literal)
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_congr same _ afterLiteral]
  apply owner_keeps
  · intro opened
    exact RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.trusted_literal _
      (literal opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
  · intro opened
    apply trusted_known
    classical
    apply (isQueryBoundP_zero_iff _ _).mp
    simpa only [not_not] using known opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.owner_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.owner_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.trusted_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.trusted_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.beacon_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.beacon_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.beacon_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectOwners.beacon_keeps
