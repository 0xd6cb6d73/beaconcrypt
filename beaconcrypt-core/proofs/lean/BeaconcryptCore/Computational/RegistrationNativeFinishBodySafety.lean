-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeFinishFactor
import BeaconcryptCore.Computational.RegistrationNativeBeaconPrefixSafe
import BeaconcryptCore.Refinement.AdapterPublicFinishWorld
/-! The full logged native finish cryptographic body preserves every World owner slot. This follows from the actual lifted authentication, agreement and first-record handlers, with optional outcomes and complete primitive effects retained. The source InitSent material relation then derives post-body readiness; successful terminal installation is not an assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety
open BeaconcryptCore.Refinement
open RegistrationNativeBeaconFrontend (M Owner)
open RegistrationNativeBeaconPrefixSafe (Work)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

theorem after_agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (result : RustM agreement.AgreementEffect) :
    Work (RegistrationNativeBeaconPhaseCommutation.lift (source := source) (RegistrationNativeFinishFactor.afterAgreement (n := n) (Auxiliary := Auxiliary) setup wire result)) := by
  cases result with
  | fail error | div => simpa only [RegistrationNativeFinishFactor.afterAgreement, RegistrationNativeBeaconPhaseCommutation.lift_pure] using (RegistrationNativeBeaconPrefixSafe.pure_safe (source := source) (Auxiliary := Auxiliary) (n := n) (KemSK := KemSK) _)
  | ok phase => cases phase with
    | BeaconComplete agreed =>
        simp only [RegistrationNativeFinishFactor.afterAgreement, map_eq_bind_pure_comp, RegistrationNativeBeaconPhaseCommutation.lift_bind]
        have leaves := funext (RegistrationNativeBeaconPhaseCommutation.record_lift (n := n) (source := source) (Auxiliary := Auxiliary) setup wire)
        rw [← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← leaves]
        exact RegistrationNativeBeaconPrefixSafe.bind_safe _ _
          (RegistrationNativeBeaconPrefixSafe.simulate_safe _ (RegistrationNativeBeaconPrefixSafe.record_safe setup wire) _)
          (fun result => by simpa only [Function.comp_apply, RegistrationNativeBeaconPhaseCommutation.lift_pure] using RegistrationNativeBeaconPrefixSafe.pure_safe (RegistrationNativeFinishFactor.collapse result))
    | _ => simpa only [RegistrationNativeFinishFactor.afterAgreement, RegistrationNativeBeaconPhaseCommutation.lift_pure] using (RegistrationNativeBeaconPrefixSafe.pure_safe (source := source) (Auxiliary := Auxiliary) (n := n) (KemSK := KemSK) _)

theorem accepted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    Work (RegistrationNativeBeaconPhaseCommutation.lift (source := source) (RegistrationNativeFinishFactor.accepted (n := n) (Auxiliary := Auxiliary) setup wire owner scalar authenticated)) := by
  unfold RegistrationNativeFinishFactor.accepted
  rw [RegistrationNativeBeaconPhaseCommutation.lift_bind]
  have leaves := funext (RegistrationNativeBeaconPhaseCommutation.agreement_lift (n := n) (Auxiliary := Auxiliary) setup owner scalar)
  rw [← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← leaves]
  exact RegistrationNativeBeaconPrefixSafe.bind_safe _ _
    (RegistrationNativeBeaconPrefixSafe.simulate_safe _ (RegistrationNativeBeaconPrefixSafe.agreement_safe setup owner scalar) _)
    (after_agreement setup wire)

theorem after_authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Work (RegistrationNativeBeaconPhaseCommutation.lift (source := source) (RegistrationNativeFinishFactor.afterAuthentication (n := n) (Auxiliary := Auxiliary) setup wire owner scalar reply)) := by
  cases reply with
  | fail error | div => simpa only [RegistrationNativeFinishFactor.afterAuthentication, RegistrationNativeBeaconPhaseCommutation.lift_pure] using (RegistrationNativeBeaconPrefixSafe.pure_safe (source := source) (Auxiliary := Auxiliary) (n := n) (KemSK := KemSK) _)
  | ok result => cases result with
    | Err control => cases control <;> simpa only [RegistrationNativeFinishFactor.afterAuthentication, RegistrationNativeBeaconPhaseCommutation.lift_pure] using (RegistrationNativeBeaconPrefixSafe.pure_safe (source := source) (Auxiliary := Auxiliary) (n := n) (KemSK := KemSK) _)
    | Ok authenticated =>
        simp only [RegistrationNativeFinishFactor.afterAuthentication, map_eq_bind_pure_comp, RegistrationNativeBeaconPhaseCommutation.lift_bind]
        exact RegistrationNativeBeaconPrefixSafe.bind_safe _ _ (accepted setup wire owner scalar authenticated)
          (fun result => by simpa only [Function.comp_apply, RegistrationNativeBeaconPhaseCommutation.lift_pure] using RegistrationNativeBeaconPrefixSafe.pure_safe (RegistrationNativeFinishFactor.Ending.ofResult result))

theorem body (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) :
    Work (RegistrationNativeBeaconPhaseCommutation.lift (source := source) (RegistrationNativeFinishFactor.body (n := n) (Auxiliary := Auxiliary) setup wire pending packet owner scalar)) := by
  unfold RegistrationNativeFinishFactor.body
  rw [RegistrationNativeBeaconPhaseCommutation.lift_bind]
  have leaves := funext (RegistrationNativeBeaconPhaseCommutation.authentication_lift (n := n) (source := source) (Auxiliary := Auxiliary) setup)
  rw [← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← leaves]
  exact RegistrationNativeBeaconPrefixSafe.bind_safe _ _
    (RegistrationNativeBeaconPrefixSafe.simulate_safe _ (RegistrationNativeBeaconPrefixSafe.authentication_safe setup) _)
    (after_authentication setup wire owner scalar)

theorem body_owners (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (wire : RegistrationNativeWire.Wire) (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (before : RegistrationNativeExperiment.State n KemSK source)
    (result : RustM RegistrationNativeFinishFactor.Ending × RegistrationNativeExperiment.State n KemSK source)
    (reached : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created
      (RegistrationNativeBeaconPhaseCommutation.lift (RegistrationNativeFinishFactor.body setup wire pending packet owner scalar))).run before)) :
    result.2.server.world.world.1.owners = before.server.world.world.1.owners :=
  RegistrationNativeBeaconPrefixSafe.lower_owners setup checks representation created _ (body setup wire pending packet owner scalar) before result reached

theorem raw_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativeFinishFactor.body (n := n) setup wire pending packet owner scalar).run env).AllQueriesSatisfy (RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK)) := by
  have allowed := body (n := n) setup wire pending packet owner scalar ([] : List (Owner source)) env
  rw [RegistrationNativeBeaconPhaseCommutation.lift_run] at allowed
  exact (isQueryBound_map_iff _ _ _ _ _).mp allowed

theorem raw_owners (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (wire : RegistrationNativeWire.Wire) (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (result : (RustM RegistrationNativeFinishFactor.Ending × RegistrationWorldAgreementCompiler.EnvState Auxiliary) × RegistrationNativeExperiment.State n KemSK source)
    (reached : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source)
      ((RegistrationNativeFinishFactor.body setup wire pending packet owner scalar).run env)).run before)) :
    result.2.server.world.world.1.owners = before.server.world.world.1.owners :=
  RegistrationNativeWorldOwnerFrame.program setup checks representation created _ (raw_safe setup wire pending packet owner scalar env) before result reached


/-- Trusted queries that reach only the environment (coins and World capabilities, including the shared transcript hash) and never the private KEM service. -/
def EnvOnly : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain → Prop
  | .inl _ => True
  | .inr _ => False

/-- Environment-only work leaves the native private KEM pool unchanged. -/
theorem env_pool {A : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (allowed : work.AllQueriesSatisfy (EnvOnly (n := n) (KemSK := KemSK)))
    (before : RegistrationNativeExperiment.State n KemSK source) (result : A × RegistrationNativeExperiment.State n KemSK source)
    (reached : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source) work).run before)) :
    result.2.pool = before.pool := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      rfl
  | query_bind query next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at allowed
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨inner, called, continued⟩ := reached
      refine (ih inner.1 (allowed.2 inner.1) inner.2 result continued).trans ?_
      cases query with
      | inl query =>
          change inner ∈ support ((RegistrationNativeExperiment.world (PqxdhRecordLiftWorld.effects query)).run before) at called
          simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server, StateT.run,
            Functor.map_map, support_map] at called
          obtain ⟨_, _, same⟩ := called
          cases same
          rfl
      | inr query => exact False.elim allowed.1

/-- The lowered response authentication issues only environment hash queries. -/
theorem authentication_env {X : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec X) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativeBeaconPhaseCommutation.authentication (n := n) (source := source) (Auxiliary := Auxiliary) setup)
      work).run env).AllQueriesSatisfy (EnvOnly (n := n) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn generalizing env with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure]
      exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      refine allQueriesSatisfy_bind ?_ (fun inner => ih inner.1 inner.2)
      cases query with
      | hash request =>
          simp only [RegistrationNativeBeaconPhaseCommutation.authentication, StateT.run_bind, StateT.run_lift,
            StateT.run_pure, bind_assoc, pure_bind]
          exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun _ => allQueriesSatisfy_pure _ _⟩
      | mldsa request | ed25519 request =>
          simp only [RegistrationNativeBeaconPhaseCommutation.authentication, StateT.run_pure]
          exact allQueriesSatisfy_pure _ _

/-- A Finish body run that ends in a pre-verification rejection has run only the response authentication, whose trusted queries are environment hash queries; the native private KEM pool is therefore unchanged. -/
theorem rejected_pool (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (wire : RegistrationNativeWire.Wire) (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (result : (RustM RegistrationNativeFinishFactor.Ending × RegistrationWorldAgreementCompiler.EnvState Auxiliary) × RegistrationNativeExperiment.State n KemSK source)
    (reached : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source)
      ((RegistrationNativeFinishFactor.body setup wire pending packet owner scalar).run env)).run before))
    (rejected : result.1.1 = .ok .rejected) :
    result.2.pool = before.pool := by
  unfold RegistrationNativeFinishFactor.body at reached
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨reply, middleEnv⟩, middle⟩, called, continued⟩ := reached
  have prefixPool := env_pool setup checks representation created _
    (authentication_env (n := n) (source := source) (KemSK := KemSK) setup (RegistrationResponseExecutor.begin pending packet) env)
    before _ called
  refine Eq.trans ?_ prefixPool
  cases reply with
  | fail error | div =>
      simp only [RegistrationNativeFinishFactor.afterAuthentication, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at continued
      subst continued
      cases rejected
  | ok outcome => cases outcome with
    | Err failure => cases failure with
      | Rejected _ =>
          simp only [RegistrationNativeFinishFactor.afterAuthentication, StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at continued
          subst continued
          rfl
      | Aborted _ =>
          simp only [RegistrationNativeFinishFactor.afterAuthentication, StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at continued
          subst continued
          cases rejected
    | Ok authenticated =>
        simp only [RegistrationNativeFinishFactor.afterAuthentication, StateT.run_map, simulateQ_map, StateT.run_map,
          support_map] at continued
        obtain ⟨inner, _, same⟩ := continued
        subst same
        cases outcome : inner.1.1 <;> simp only [outcome, RegistrationNativeFinishFactor.Ending.ofResult, RustM.ok.injEq,
          reduceCtorEq] at rejected

variable [material : PublicWrapperPlatform.Material] [ed : AdapterInitEdPrimitive.Operations]

theorem body_ready (view : BeaconcryptCore.Refinement.AdapterPublicWrapperState.MaterialView source KemSK)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (wire : RegistrationNativeWire.Wire) (self : beaconcrypt_public_wrapper.beacon.Beacon) (owner : Owner source)
    (pending : registration.BeaconPending) (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair)
    (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair) (scalar : PqxdhJointGapDh.ScalarBytes)
    (stored : self.state = .InitSent pending prekey oneTime kem) (phase : owner.phase = .initSent pending scalar)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (related : BeaconcryptCore.Refinement.AdapterPublicWrapperState.Beacon view setup.joint before.pool self owner before.server.world.world.1.owners[owner.worldOwner]?)
    (packet : core.option.Option registration.ResponsePacket)
    (result : RustM RegistrationNativeFinishFactor.Ending × RegistrationNativeExperiment.State n KemSK source)
    (reached : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created
      (RegistrationNativeBeaconPhaseCommutation.lift (RegistrationNativeFinishFactor.body setup wire pending packet owner scalar))).run before)) :
    PqxdhRecordLiftWorld.BeaconReady result.2.server.world.world.1 owner.worldOwner := by
  have initial := BeaconcryptCore.Refinement.AdapterPublicFinishWorld.initSent_ready view setup.joint before.pool self owner before.server.world.world.1 related pending prekey oneTime kem scalar stored phase
  change result.2.server.world.world.1.owners[owner.worldOwner]? = some (.inactive .initSent)
  rw [body_owners setup checks representation created wire pending packet owner scalar before result reached]
  exact initial


end BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.after_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.after_agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.after_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.body

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.body_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.body_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.raw_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.raw_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.raw_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.raw_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.body_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.body_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.env_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.env_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.authentication_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.authentication_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.rejected_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeFinishBodySafety.rejected_pool
