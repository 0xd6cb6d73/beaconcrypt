-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative
/-! Direct field frames for the changed-root source model. Its root/cache interface cannot alter the actual Native coordinate. Concrete native get/put and Current services keep their literal source semantics; later controller proofs discharge all use of put and known-only installation internally. No invariant is transported by a security distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native Ambient)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (RootSpec State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E Cache A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def fields (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) := clientFields before.1.1.1

def Keeps (work : StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp A) : Prop :=
  ∀ before result, result ∈ support (work.run before) → fields result.2 = fields before

theorem pure_keeps (value : A) : Keeps (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) (pure value) := by
  intro before result supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

theorem bind_keeps (work : StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp A)
    (next : A → StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp B)
    (first : Keeps work) (later : ∀ value, Keeps (next value)) : Keeps (work >>= next) := by
  intro before result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle,reached,continued⟩ := supported
  exact (later middle.1 middle.2 result continued).trans (first before middle reached)

theorem map_keeps (observe : A → B)
    (work : StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp A)
    (safe : Keeps work) : Keeps (observe <$> work) := by
  intro before result supported
  simp only [StateT.run_map, support_map] at supported
  obtain ⟨middle,reached,same⟩ := supported
  cases same
  exact safe before middle reached

theorem program_keeps {J : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp))
    (localFrame : ∀ query, Keeps (impl query)) (work : OracleComp spec A) : Keeps (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_keeps value
  | query_bind query next ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query] using bind_keeps (impl query) _ (localFrame query) ih

variable (setup : Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (root : QueryImpl RootSpec (StateT Cache ProbComp)) (exposed : Bool)

/-- Every actual ambient transition is lifted without changing provider/history/root-cache coordinates. -/
theorem ambient_run (query : (Ambient (n := n) (source := source) (E := E)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed (.inl query)).run before =
      (fun result => (result.1,((result.2,before.1.2),before.2))) <$> (ambient query).run before.1.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, Functor.map_map]

/-- Arbitrary root replies and cache effects leave the complete actual Native seed/use fields untouched. -/
theorem root_keeps (request : RootSpec.Domain) :
    Keeps (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service (n := n) (source := source) (E := E)
      setup ambient selected pairs publicKey challenge candidate root exposed (.inr (.inl (.inr request)))) := by
  intro before result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map] at supported
  obtain ⟨called,_reached,same⟩ := supported
  cases same
  rfl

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

/-- Every concrete Current callback, including actual one-use Build and corrected dynamic ordinary records, keeps these fields under arbitrary root replies. -/
theorem current_keeps (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Keeps (service (.inl (.inr query))) := by
  intro before result supported
  rw [ambient_run] at supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPackedState.pack, StateT.run, support_map] at supported
  obtain ⟨physical,called,same⟩ := supported
  cases same
  obtain ⟨inner,reached,same⟩ := called
  cases same
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent.query setup wire route created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query before.1.1.1 before.1.1.2 inner.1 inner.2 reached

/-- Actual native get exposes only its usual masked native state; root/cache bookkeeping is untouched. -/
theorem get_run (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) :
    (service (.inl (.inl .get))).run before = pure
      (RegistrationNativeKemServerState.mask before.1.1.1,
       (((RegistrationNativeKemServerState.mask before.1.1.1,before.1.1.2),before.1.2),before.2)) := by
  rw [ambient_run]
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

/-- The exact source put retains its original state replacement; controller lemmas prove that their replacements retain the fields. -/
theorem put_run (after : RegistrationNativeKemServerState.State n source)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) :
    (service (.inl (.inl (.put after)))).run before = pure
      ((),(((RegistrationNativeKemServerState.mask after,before.1.1.2),before.1.2),before.2)) := by
  rw [ambient_run]
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

theorem primitive_keeps (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    Keeps (service (.inl (.inl (.primitive query)))) := by
  intro before result supported
  rw [ambient_run] at supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨called,_reached,same⟩ := supported
  cases same
  rfl

theorem world_keeps (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (allowed : match query with | .inr capability => ¬RegistrationNativeSeedDelayFrames.ReadsSeed capability | _ => True) :
    Keeps (service (.inl (.inl (.world query)))) := by
  intro before result supported
  rw [ambient_run] at supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨called,reached,same⟩ := supported
  cases same
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.effects setup
    (RegistrationNativeWire.ledgerCodec wire) route query allowed before.1.1.1.server.world.world.1 called reached

theorem kem_keeps (query : (RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative.KemSpec KemSK).Domain) :
    Keeps (service (.inr (.inl (.inl (.inr query))))) := by
  intro before result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map] at supported
  obtain ⟨called,reached,same⟩ := supported
  cases same
  change called ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other actualAmbient)
    selected pairs publicKey challenge candidate exposed (.inl (.inr query))).run before.1) at reached
  have kept := RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative.kem setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other actualAmbient)
    selected pairs publicKey challenge candidate exposed query before.1 called reached
  exact congrArg (fun native => clientFields native.1) kept

theorem hmac_keeps (query : RegistrationNativePlatformPublicAdapterArchivalRootServer.PublicHmacSpec.Domain) :
    Keeps (service (.inr (.inr query))) := by
  intro before result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    StateT.run] at supported
  cases supported
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.pure_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.pure_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.bind_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.bind_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.map_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.map_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.program_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.program_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.ambient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.ambient_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.root_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.root_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.current_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.current_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.put_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.put_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.primitive_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.primitive_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.world_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.world_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.kem_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.kem_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.hmac_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.hmac_keeps
