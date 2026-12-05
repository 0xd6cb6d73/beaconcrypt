-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconAuthenticationPrograms

/-! Actual Finish preparation first moves the local pending owner to Aborted, then authenticates the supplied packet. Authentication refusal performs the original physical abort, while success retains the same saved owner and one-time scalar. Every changing local, observed, Word and CTX coordinate is threaded through the actual result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

private def authenticationOwners (index : Nat) (aborted : pqxdh.BeaconAborted)
    (owners : RegistrationNativeBeaconFrontend.State source) : RegistrationNativeBeaconFrontend.State source :=
  match owners[index]? with
  | none => owners
  | some current => owners.set index {current with phase := .aborted aborted}

/-- Literal preparation makes the terminal local phase update before the same packet's authentication program. -/
noncomputable def prepareAuthentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    InitialOpening.BeaconM n source P KemSK (RustM RegistrationResponseExecutor.ResponseResult) := do
  phaseBase index (.aborted aborted)
  simulateQ (authentication setup)
    (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))

private theorem prepare_authentication_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) =
      ((((simulateQ (authentication setup)
        (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))).run
          (authenticationOwners index aborted owners)).run environment).run before) := by
  rfl

private theorem native_prepare_authentication_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)).run
        owners).run environment).run before) =
      ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH
        (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
          (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value)))
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet RegistrationAuthenticationExecutor.Spec _
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet setup) _)).run
            (authenticationOwners index aborted owners)).run environment).run before) := by
  rfl

/-- The actual terminal-phase/authentication prefix restores the complete native marginal, with its syntax and reached invariants supplied internally. -/
theorem prepare_authentication_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)).run
            owners).run (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rw [prepare_authentication_run, native_prepare_authentication_run]
  exact authentication_original_source setup decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))
      (authenticationOwners index aborted owners) environment before ctx held localMarkers

/-- The terminal local phase update and adaptive authentication retain the full actual combined prefix and detached marker locality. -/
theorem prepare_authentication_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [prepare_authentication_run] at supported
  cases packet with
  | none =>
      exact authentication_program_prefix setup decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationResponseExecutor.begin pending .None)
          (authenticationOwners index aborted owners) environment before ctx held localMarkers result supported
  | some packet =>
      exact authentication_program_prefix setup decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationResponseExecutor.begin pending (.Some packet))
          (authenticationOwners index aborted owners) environment before ctx held localMarkers result supported

private def restoredOwners (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) : RegistrationNativeBeaconFrontend.State source :=
  match owners[index]? with
  | none => owners
  | some current => owners.set index {current with phase}

/-- A pre-verification rejection writes the stored pending phase back at its index and returns the literal reply; it makes no World query, charge or mask, and leaves every other state coordinate unchanged. -/
noncomputable def restoredBase {A : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    InitialOpening.BeaconM n source P KemSK A := fun owners environment before =>
  pure (((reply, restoredOwners index owner.phase owners), environment), before)

/-- The write-back is the pure update of the current owner at `index` to the saved phase, with every other coordinate unchanged. -/
theorem restored_base_run {A : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((restoredBase index owner reply).run owners).run environment).run before) =
      (pure (((reply, match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := owner.phase}), environment), before) :
        OracleComp _ _) := by
  rfl

/-- The pure phase write-back restores the complete native state and unchanged CTX. -/
theorem restored_base_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((restoredBase index owner reply).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRestoredH index owner reply).run owners).run
            (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rfl

/-- The pure phase write-back preserves the full incoming prefix and detached markers. -/
theorem restored_base_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((restoredBase index owner reply).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  change result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        (pure (((reply, restoredOwners index owner.phase owners), environment), before)))).run ctx) at supported
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨held, localMarkers⟩

/-- Every failure, divergence or post-verification abort performs the actual physical abort; a pre-verification rejection restores the stored pending phase; successful authentication retains the same saved owner and one-time scalar. -/
noncomputable def prepareChoice (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    InitialOpening.BeaconM n source P KemSK (Prepared source) :=
  match reply with
  | .fail error => Prepared.finished <$> rejectedBase owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => Prepared.finished <$> rejectedBase owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok (.Err (.Rejected _)) => Prepared.finished <$> restoredBase index owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Err (.Aborted _)) => Prepared.finished <$> rejectedBase owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Ok authenticated) => pure (.authenticated owner oneTime authenticated)

private theorem prepare_map_run {A B : Type} (change : A → B)
    (work : InitialOpening.BeaconM n source P KemSK A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((change <$> work).run owners).run environment).run before) =
      (fun result => (((change result.1.1.1, result.1.1.2), result.1.2), result.2)) <$>
        (((work.run owners).run environment).run before) := by
  simp only [StateT.run_map]

private theorem finished_rejected_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : RustM (Option Pqxdh.Bytes))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((Prepared.finished (mlSource := source) <$> rejectedBase owner reply).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((Prepared.finished (mlSource := source) <$>
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner reply).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  have law := rejected_base_source decode ctxCrypto key crypto world stop direction ordinal
    owner reply owners environment before ctx held
  have mapped := congrArg (fun work => (fun result =>
    ((((Prepared.finished (mlSource := source) result.1.1.1.1, result.1.1.1.2), result.1.1.2), result.1.2), result.2)) <$> work) law
  simpa only [prepare_map_run, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

private theorem finished_restored_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : RustM (Option Pqxdh.Bytes))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((Prepared.finished (mlSource := source) <$> restoredBase index owner reply).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((Prepared.finished (mlSource := source) <$>
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRestoredH index owner reply).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  have law := restored_base_source decode ctxCrypto key crypto world stop direction ordinal
    index owner reply owners environment before ctx
  have mapped := congrArg (fun work => (fun result =>
    ((((Prepared.finished (mlSource := source) result.1.1.1.1, result.1.1.1.2), result.1.1.2), result.1.2), result.2)) <$> work) law
  simpa only [prepare_map_run, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

/-- Actual authentication choices restore the complete native state and unchanged CTX, preserving physical aborts, pending restorations and the original saved successful data. -/
theorem prepare_choice_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((prepareChoice index owner oneTime reply).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareChoiceH index owner oneTime reply).run owners).run
            (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  cases reply with
  | fail error =>
      exact finished_rejected_source decode ctxCrypto key crypto world stop direction ordinal
        owner (.fail error) owners environment before ctx held
  | div =>
      exact finished_rejected_source decode ctxCrypto key crypto world stop direction ordinal
        owner .div owners environment before ctx held
  | ok value =>
      cases value with
      | Err error =>
          cases error with
          | Rejected _ =>
              exact finished_restored_source decode ctxCrypto key crypto world stop direction ordinal
                index owner (.ok none) owners environment before ctx
          | Aborted _ =>
              exact finished_rejected_source decode ctxCrypto key crypto world stop direction ordinal
                owner (.ok none) owners environment before ctx held
      | Ok authenticated => rfl

/-- Every actual authentication choice preserves the complete supported prefix and detached marker locality, including all physical aborts. -/
theorem prepare_choice_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((prepareChoice index owner oneTime reply).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  cases reply with
  | fail error =>
      simp only [prepareChoice, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
        owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers raw reached
  | div =>
      simp only [prepareChoice, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
        owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers raw reached
  | ok value =>
      cases value with
      | Err error =>
          cases error with
          | Rejected _ =>
              simp only [prepareChoice, simulateQ_map, StateT.run_map, support_map] at supported
              obtain ⟨raw, reached, rfl⟩ := supported
              exact restored_base_prefix decode ctxCrypto key crypto world stop direction ordinal
                index owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers raw reached
          | Aborted _ =>
              simp only [prepareChoice, simulateQ_map, StateT.run_map, support_map] at supported
              obtain ⟨raw, reached, rfl⟩ := supported
              exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
                owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers raw reached
      | Ok authenticated =>
          simp only [prepareChoice, StateT.run] at supported
          subst result
          exact ⟨held, localMarkers⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.restored_base_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.restored_base_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.restored_base_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.restored_base_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.restored_base_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.restored_base_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareChoice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareAuthentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phaseBase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication,
  BeaconcryptCore.Computational.RegistrationResponseExecutor.begin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareAuthentication excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.nativeAuthentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareChoice includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareChoice excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initialOpening,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_original_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_prefix]
