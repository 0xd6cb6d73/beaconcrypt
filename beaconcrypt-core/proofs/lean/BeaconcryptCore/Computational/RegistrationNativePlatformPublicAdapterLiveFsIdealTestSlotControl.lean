-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon

/-! Complete original Finish preparation and post-processing preserve public physical-owner routes and all older installed kernels. The actual phase, authentication, opening and guarded-installation laws are supplied internally on each reached result, including every refusal and failure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers (Retains retains_refl retains_trans)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon (OwnerIndices)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A B : Type} {base : OracleSpec I}

private def Safe (work : Component.InitialOpening.BeaconM n source P KemSK A) : Prop :=
  ∀ owners environment before result,
    result ∈ support (((work.run owners).run environment).run before) →
      Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners

private theorem safe_pure (value : A) : Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (pure value : Component.InitialOpening.BeaconM n source P KemSK A) := by
  intro owners environment before result reached
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨retains_refl _, rfl⟩

private theorem safe_get : Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (get : Component.InitialOpening.BeaconM n source P KemSK (RegistrationNativeBeaconFrontend.State source)) := by
  intro owners environment before result reached
  change result ∈ support (pure (((owners, owners), environment), before) : OracleComp ServiceSpec _) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨retains_refl _, rfl⟩

private theorem safe_bind (work : Component.InitialOpening.BeaconM n source P KemSK A)
    (next : A → Component.InitialOpening.BeaconM n source P KemSK B)
    (body : Safe (n := n) (source := source) (P := P) (KemSK := KemSK) work) (tail : ∀ value, Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (next value)) : Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (work >>= next) := by
  intro owners environment before result reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  have first := body owners environment before middle called
  have last := tail middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result continued
  exact ⟨retains_trans _ _ _ last.1 first.1, last.2.trans first.2⟩

private theorem safe_map (change : A → B) (work : Component.InitialOpening.BeaconM n source P KemSK A)
    (body : Safe (n := n) (source := source) (P := P) (KemSK := KemSK) work) : Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (change <$> work) := by
  intro owners environment before result reached
  simp only [StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body owners environment before actual called

private theorem phase_safe (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.phaseBase (n := n) (source := source) (P := P) (KemSK := KemSK) index phase) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.phase_fields index phase

private theorem rejected_safe (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.rejectedBase (n := n) (P := P) (KemSK := KemSK) owner reply) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejected_fields owner reply

private theorem install_safe (owner : Nat) (shell : BeaconShell) (current : Kernel) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.beaconInstallBase (n := n) (source := source) (P := P) (KemSK := KemSK) owner shell current) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.install_fields owner shell current

private theorem authentication_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (simulateQ (Component.BeaconFinish.authentication (n := n) (source := source) (P := P) setup) work) := by
  intro owners environment before result reached
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨retains_refl _, rfl⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have first := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.authentication_fields
        setup query owners environment before middle called
      have last := ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result continued
      exact ⟨retains_trans _ _ _ last.1 first.1, last.2.trans first.2⟩

private theorem prepare_auth_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.prepareAuthentication setup index pending aborted packet) := by
  apply safe_bind _ _ (phase_safe index (.aborted aborted))
  intro _
  exact authentication_program setup _

private theorem restored_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.restoredBase index owner reply) := by
  intro owners environment before result reached
  rw [Component.BeaconFinish.restored_base_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact phase_safe index owner.phase owners environment before _
    (by simp only [Component.BeaconFinish.phaseBase, StateT.run, support_pure, Set.mem_singleton_iff]; rfl)

private theorem choice_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.prepareChoice index owner oneTime reply) := by
  cases reply with
  | fail error => exact safe_map _ _ (rejected_safe owner _)
  | div => exact safe_map _ _ (rejected_safe owner _)
  | ok outcome =>
      cases outcome with
      | Err previous => cases previous with
        | Rejected _ => exact safe_map _ _ (restored_safe index owner _)
        | Aborted _ => exact safe_map _ _ (rejected_safe owner _)
      | Ok authenticated => exact safe_pure _

private theorem active_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet) := by
  apply safe_bind _ _ (prepare_auth_safe setup index pending aborted packet)
  intro reply
  exact choice_safe index owner oneTime reply

private theorem prepared_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.prepare setup index packet) := by
  apply safe_bind _ _ safe_get
  intro owners
  cases selected : owners[index]? with
  | none => exact safe_pure _
  | some owner =>
      cases phase : owner.phase <;> simp only [phase]
      all_goals first
      | exact safe_pure _
      | rename_i pending oneTime
        cases aborted : pending.aborted_state with
        | fail error => exact safe_pure _
        | div => exact safe_pure _
        | ok value => exact active_safe setup index owner oneTime pending value packet

private theorem suffix_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.installSuffix index owner completed copied installed) := by
  cases installed with
  | false => exact rejected_safe owner _
  | true => exact safe_map _ _ (phase_safe index _)

private theorem install_cont_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.installContinuation index owner completed) := by
  unfold Component.BeaconFinish.installContinuation
  cases copiedOutcome : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error => exact safe_pure _
  | div => exact safe_pure _
  | ok copied =>
      apply safe_bind _ _ (install_safe owner.worldOwner _ completed.kernel)
      intro installed
      exact suffix_safe index owner completed copied installed

private theorem after_opening_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.afterOpening index owner opened) := by
  cases opened with
  | fail error => exact rejected_safe owner _
  | div => exact rejected_safe owner _
  | ok outcome =>
      cases outcome with
      | Err aborted => exact rejected_safe owner _
      | Ok completed => exact install_cont_safe index owner completed

private theorem post_safe (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    Safe (n := n) (source := source) (P := P) (KemSK := KemSK) (Component.BeaconFinish.post kdf index owner ready) := by
  cases ready with
  | fail error => exact rejected_safe owner _
  | div => exact rejected_safe owner _
  | ok optional =>
      cases optional with
      | none => exact rejected_safe owner _
      | some value =>
          apply safe_bind _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.initial_fields kdf value)
          intro opened
          exact after_opening_safe index owner opened

/-- Actual Finish preparation preserves local physical-owner indices and all older native kernels without a caller predicate. -/
theorem prepare_fields (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners :=
  prepared_safe setup index packet owners environment before result reached

/-- Actual opening, copy, insertion and rejection post-processing retain local routes and all older installed kernels jointly. -/
theorem post_fields (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.post kdf index owner ready).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners :=
  post_safe kdf index owner ready owners environment before result reached

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Every literal complete-Finish query supplies route and old-kernel preservation internally. -/
theorem handler_fields (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed
      rootIndex index packet query).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  rcases query with preparation | ⟨owner, oneTime, query⟩
  · cases preparation
    exact prepare_fields setup index packet owners environment before result reached
  · rcases query with query | ready
    · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.driver_fields setup selected pairs
        publicKey challenge exposed owner oneTime rootIndex query owners environment before result reached
    · exact post_fields setup.source index owner ready owners environment before result reached

private theorem program_fields (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed
      rootIndex index packet) work).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨retains_refl _, rfl⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have first := handler_fields setup selected pairs publicKey challenge exposed rootIndex index packet query
        owners environment before middle called
      have last := ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result continued
      exact ⟨retains_trans _ _ _ last.1 first.1, last.2.trans first.2⟩

/-- The complete original observed Finish preserves every old live kernel through its actual reached-state owner publication. -/
theorem observed_existing (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ExistingKernels result.2.2.1.1 before.2.1.1 := by
  rw [Component.BeaconFinish.observed_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have fields := program_fields setup selected pairs publicKey challenge exposed rootIndex index packet
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) actual called
  have indices : OwnerIndices actual.1.1.2 = OwnerIndices actual.2.2.1.1.beacons :=
    fields.2.trans (congrArg OwnerIndices fields.1.1).symm
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans _ _ _
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing actual.1.1.2 actual.1.2 actual.2.2 indices)
    fields.1.2

/-- The public Finish wrapper retains the same original optional reply, observations and every old live kernel. -/
theorem finish_existing (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ExistingKernels result.2.1.1 before.1.1 := by
  simp only [Component.BeaconFinish.finish, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact observed_existing setup selected pairs publicKey challenge exposed rootIndex index packet ([], before) actual called

/-- Actual Finish preserves every prior client-root entry; its new successful entry is supplied by the separate same-result root observation law. -/
theorem finish_old_client (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before : State n source P KemSK)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before.1.1)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed
      rootIndex index packet).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client result.2.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing client before.1.1 result.2.1.1 held
    (finish_existing setup selected pairs publicKey challenge exposed rootIndex index packet before result reached)

private theorem choice_member {index : Nat} (saved : RegistrationNativeBeaconFrontend.Owner source) (savedOneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepareChoice index saved savedOneTime reply).run owners).run environment).run before))
    (found : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (returned : result.1.1.1 = .authenticated found oneTime authenticated) : saved = found := by
  cases reply with
  | fail error =>
      simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
      obtain ⟨actual, _, rfl⟩ := reached
      cases returned
  | div =>
      simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
      obtain ⟨actual, _, rfl⟩ := reached
      cases returned
  | ok outcome =>
      cases outcome with
      | Err previous =>
          cases previous <;>
          · simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
            obtain ⟨actual, _, rfl⟩ := reached
            cases returned
      | Ok actual =>
          simp only [Component.BeaconFinish.prepareChoice, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          cases returned
          rfl

private theorem active_member (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (savedOneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepareActive setup index saved savedOneTime pending aborted packet).run owners).run environment).run before))
    (found : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (returned : result.1.1.1 = .authenticated found oneTime authenticated) : saved = found := by
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, _, continued⟩ := reached
  exact choice_member saved savedOneTime middle.1.1.1 middle.1.1.2 middle.1.2 middle.2
    result continued found oneTime authenticated returned

/-- Actual successful preparation returns precisely the owner read at the entering public index, even if its detached stored phase has already advanced. -/
theorem prepare_owner (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before))
    (found : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (returned : result.1.1.1 = .authenticated found oneTime authenticated) : owners[index]? = some found := by
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at reached
  cases selected : owners[index]? with
  | none =>
      simp only [selected, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | some saved =>
      cases phase : saved.phase <;> simp only [selected, phase] at reached
      all_goals first
      | simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        cases returned
      | rename_i pending savedOneTime
        cases aborted : pending.aborted_state with
        | fail error =>
            simp only [aborted, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            cases returned
        | div =>
            simp only [aborted, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            cases returned
        | ok value =>
            simp only [aborted] at reached
            have same := active_member setup index saved savedOneTime pending value packet owners environment before
              result reached found oneTime authenticated returned
            exact congrArg some same

/-- The actual complete detached Finish body supplies its old-kernel and local-route fields on the same supported result. -/
theorem body_fields (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed
      rootIndex index packet) RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run owners).run environment).run before)) :
    Retains result.2.2.1.1 before.2.1.1 ∧ OwnerIndices result.1.1.2 = OwnerIndices owners :=
  program_fields setup selected pairs publicKey challenge exposed rootIndex index packet _ owners environment before result reached

private theorem choice_finished {index : Nat} (saved : RegistrationNativeBeaconFrontend.Owner source) (savedOneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepareChoice index saved savedOneTime reply).run owners).run environment).run before))
    (bytes : Pqxdh.Bytes) (returned : result.1.1.1 = .finished (.ok (some bytes))) : False := by
  cases reply with
  | fail error =>
      simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at called
      obtain ⟨raw, _, rfl⟩ := called
      cases returned
  | div =>
      simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at called
      obtain ⟨raw, _, rfl⟩ := called
      cases returned
  | ok outcome =>
      cases outcome with
      | Err previous =>
          cases previous with
          | Rejected _ =>
              simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              rw [Component.BeaconFinish.restored_base_run, support_pure, Set.mem_singleton_iff] at called
              subst actual
              cases returned
          | Aborted _ =>
              simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              simp only [Component.BeaconFinish.rejectedBase, StateT.run, support_map] at called
              obtain ⟨raw, _, rfl⟩ := called
              cases returned
      | Ok actual =>
          simp only [Component.BeaconFinish.prepareChoice, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          cases returned

private theorem active_finished (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (savedOneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepareActive setup index saved savedOneTime pending aborted packet).run owners).run environment).run before))
    (bytes : Pqxdh.Bytes) (returned : result.1.1.1 = .finished (.ok (some bytes))) : False := by
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, _, continued⟩ := reached
  exact choice_finished saved savedOneTime middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 result continued bytes returned

/-- Original preparation cannot manufacture a successful application reply before agreement and opening. -/
theorem prepare_finished (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before))
    (bytes : Pqxdh.Bytes) (returned : result.1.1.1 = .finished (.ok (some bytes))) : False := by
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at reached
  cases selected : owners[index]? with
  | none =>
      simp only [selected, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      cases returned
  | some saved =>
      cases phase : saved.phase <;> simp only [selected, phase] at reached
      all_goals first
      | simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        cases returned
      | rename_i pending savedOneTime
        cases aborted : pending.aborted_state with
        | fail error =>
            simp only [aborted, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            cases returned
        | div =>
            simp only [aborted, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            cases returned
        | ok value =>
            simp only [aborted] at reached
            exact active_finished setup index saved savedOneTime pending value packet owners environment before result reached bytes returned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl




/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.post_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.post_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.handler_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.handler_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.observed_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.observed_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_old_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_old_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.body_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.body_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_finished

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.authentication_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.post_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.initial_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.handler_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.observed_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.observed_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_old_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.finish_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_owner includes [
  mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.body_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.handler_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotControl.prepare_finished includes [
  support_map]
