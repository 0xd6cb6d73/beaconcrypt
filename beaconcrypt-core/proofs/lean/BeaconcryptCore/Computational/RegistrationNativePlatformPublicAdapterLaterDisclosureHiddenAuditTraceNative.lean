-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceHistory

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The actual adaptive native ledger and original post retain successful hidden-install witnesses at the exact reached trace and physical World. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}


section Generic
variable {F Failure : Type}
/-- Every original environment command has a pure post gate and retains its exact callback source. -/
theorem native_environment_trace_source (env : RegistrationNativeEntropyInterface.Environment n F)
    (reserve : Nat → StateT F ProbComp (core.result.Result Unit Failure))
    (command : RegistrationNativeEntropyInterface.EnvSpec.Domain) (before : F) :
    (RegistrationNativePlatformGatedNativeEntropy.native env reserve (.inr command.val)).run before =
      simulateQ effectLift ((env.step command).run before) := by
  rcases command with ⟨command, environment⟩
  cases command with
  | create edPin mlPin keyId | bundle index | accept raw | build session payload | finish index raw | hmac key message =>
    simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
      RegistrationNativePlatformGatedNativeEntropy.post, bind_pure]
    rfl
  | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
    exact False.elim environment
end Generic

section Native
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA OwnersAligned)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
variable {ι E Reader Response : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))


local notation "actualEnv" => ghostEnvWith setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper (slotOf true) selectedAccept selected prepared

/-- The actual hidden gated native query preserves all earlier successful-history witnesses at the SAME reached source, trace and physical World. -/
theorem hidden_native_preserves_history (query : RegistrationNativeInterface.Spec.Domain)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.native actualEnv (ghostReserve reserveFrame) query).run before)).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  apply trace_native_preserves_history setup codec route actualEnv reserveFrame _ query transcript before book held result reached
  intro command current state stateBook prior outcome called
  exact trace_step_invariant setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
    helper selectedAccept selected prepared codec route (slotOf true) command current state stateBook prior.1 prior.2 outcome called

/-- Every actual native ledger append preserves the hidden successful-install witness invariant. Registration success and owner addressing are derived internally; other native entries impose no installation obligation. -/
theorem hidden_native_history (query : RegistrationNativeInterface.Spec.Domain)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.native actualEnv (ghostReserve reserveFrame) query).run before)).run book)) :
    TraceHistoryInv (transcript ++ [⟨.inl query, result.1.1⟩]) result.1.2 result.2 := by
  by_cases environment : ∃ command : RegistrationNativeEntropyInterface.EnvSpec.Domain, query = .inr command.val
  · obtain ⟨command, rfl⟩ := environment
    rw [native_environment_trace_source] at reached
    exact step_history_invariant setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route command transcript before book held result reached
  · have prior := hidden_native_preserves_history setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared codec route reserveFrame query transcript before book held result reached
    refine ⟨trace_entry_coverage_append transcript _ result.1.2.2 result.2.1 prior.1 ?_, prior.2⟩
    exact other_entry_trace_grant query result.1.1 result.1.2.2 result.2.1
      (fun session payload same => environment ⟨⟨.build session payload, trivial⟩, same⟩)
      (fun index raw same => environment ⟨⟨.finish index raw, trivial⟩, same⟩)

omit primitive in
/-- Secrecy bookkeeping appends no successful Build/Finish entry and leaves the actual source, log, trace and World unchanged. -/
theorem trace_secret_history (transcript : List RegistrationNativeInterface.Entry)
    (secrecy : PqxdhDeploymentInterface.SecrecySpec.Domain)
    (reply : PqxdhDeploymentInterface.SecrecySpec.Range secrecy)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) :
    TraceHistoryInv (transcript ++ [⟨.inr secrecy, reply⟩]) before book := by
  refine ⟨trace_entry_coverage_append transcript _ before.2 book.1 held.1 ?_, held.2⟩
  constructor
  · intro session payload response same
    have query := congrArg (fun entry : RegistrationNativeInterface.Entry => entry.1) same
    cases query
  · intro index raw bytes same
    have query := congrArg (fun entry : RegistrationNativeInterface.Entry => entry.1) same
    cases query

/-- The original adaptive first-phase ledger preserves the invariant at its ACTUAL reached source/log/trace/World. No existential intermediate World replaces it. -/
theorem wrapped_hidden_trace_history {LedgerReader LedgerResponse Value : Type}
    (ledgerCodec : PqxdhServerAuthExperiment.Codec LedgerReader LedgerResponse) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp RegistrationNativeInterface.FullSpec Value)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv [] before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((simulateQ (RegistrationNativePlatformGatedNativeEntropy.native actualEnv (ghostReserve reserveFrame))
        (RegistrationNativeLedger.wrap setup.source.crypto ledgerCodec serverKeyId bounds work)).run before)).run book)) :
    TraceHistoryInv result.1.1.2.transcript result.1.2 result.2 := by
  apply wrap_inv actualEnv (ghostReserve reserveFrame) (tracedWorld setup codec route)
    setup.source.crypto ledgerCodec serverKeyId bounds work TraceHistoryInv _ _ _ before book held result reached
  · intro query transcript state stateBook prior outcome called
    simp only [nativeJoint, StateT.run_mk, support_map] at called
    obtain ⟨actual, called, rfl⟩ := called
    exact hidden_native_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route reserveFrame query transcript state stateBook prior actual called
  · intro query transcript state stateBook _ prior outcome called
    simp only [nativeJoint, StateT.run_mk, support_map] at called
    obtain ⟨actual, called, rfl⟩ := called
    exact hidden_native_preserves_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route reserveFrame query transcript state stateBook prior actual called
  · intro transcript state stateBook secrecy reply prior
    exact trace_secret_history transcript secrecy reply state stateBook prior


omit primitive in
private theorem post_leaf_owner_length (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac query)).run book)) :
    result.2.2.owners.length = book.2.owners.length := by
  rcases query with coin | (⟨key, message⟩ | bytes)
  · refine traced_env_owner_length setup codec route
      (OracleComp.lift ((PqxdhRecordLiftInterface.EnvEffects n).query (.inl coin))) ?_ book.1 book.2 result ?_
    · rw [allQueriesSatisfy_query_iff]
      rfl
    · simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld, simulateQ_spec_query] using reached
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at reached
    subst result
    rfl
  · refine traced_env_owner_length setup codec route
      (OracleComp.lift ((PqxdhRecordLiftInterface.EnvEffects n).query (.inr (.hash bytes)))) ?_ book.1 book.2 result ?_
    · rw [allQueriesSatisfy_query_iff]
      rfl
    · simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld, simulateQ_spec_query] using reached

omit primitive in
/-- The complete original adaptive post interface retains physical owner length under the actual guarded World, without replacing the reached accounting or hash state. -/
theorem post_world_owner_length {Out : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac) work)).run book)) :
    result.2.2.owners.length = book.2.owners.length := by
  rw [← QueryImpl.simulateQ_compose] at reached
  exact OracleComp.simulateQ_run_preserves_inv_of_query _
    (fun current : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n => current.2.owners.length = book.2.owners.length)
    (fun query current held outcome called =>
      (post_leaf_owner_length setup codec route query current outcome called).trans held)
    work book rfl result reached

omit primitive in
/-- The original post continuation keeps the actual successful-entry witnesses, source/log and owner alignment; only its genuine coin/hash World effects may advance. -/
theorem post_trace_history {Out : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (transcript : List RegistrationNativeInterface.Entry)
    (source : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript source book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac) work)).run book)) :
    TraceHistoryInv transcript source result.2 := by
  refine ⟨trace_entry_coverage_grows transcript source.2 source.2 book.1 result.2.1 (by intros; assumption)
    (fun handle present => traced_world_presence setup codec route _ book.1 book.2 handle present result reached) held.1, ?_⟩
  exact ⟨held.2.1.trans (post_world_owner_length setup codec route work book result reached).symm, held.2.2⟩

omit primitive in
/-- The post-step result retains the same final ledger/source and its actual trace coverage, for every supported post output. -/
theorem post_step_trace_history {Value Out : Type}
    (continuation : Value → (EA n mlSource KemSK P × Log n) → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (born : PqxdhRegistrationJointServerBirth.ClientCreated (Aeneas.Std.Array U8 151#usize))
    (value : Value) (ledger : RegistrationNativeLedger.State) (source : EA n mlSource KemSK P × Log n)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv ledger.transcript source book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep setup.hmac continuation
        (some (born, (value, ledger), source)))).run book)) :
    ∀ finished, result.1 = some finished → TraceHistoryInv finished.2.1.2.transcript finished.2.2 result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  intro finished same
  cases Option.some.inj same
  exact post_trace_history setup codec route _ ledger.transcript source book held actual called

/-- The complete initialized original ledger plus adaptive post has trace coverage at the ACTUAL final source/log/trace/World. Initial alignment and empty-history coverage are internal inputs, discharged by startup in the whole client. -/
theorem program_hidden_trace_history {LedgerReader LedgerResponse Value Out : Type}
    (ledgerCodec : PqxdhServerAuthExperiment.Codec LedgerReader LedgerResponse) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (continuation : Value → (EA n mlSource KemSK P × Log n) → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv [] before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program actualEnv (ghostReserve reserveFrame)
        setup.source.crypto ledgerCodec serverKeyId bounds work created before setup.hmac continuation)).run book)) :
    ∀ finished, result.1 = some finished → TraceHistoryInv finished.2.1.2.transcript finished.2.2 result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at reached
  obtain ⟨first, called, later⟩ := reached
  simp only [RegistrationNativePlatformGatedNativeEntropy.program, simulateQ_map, StateT.run_map, support_map] at called
  obtain ⟨wrapped, wrappedRun, same⟩ := called
  subst first
  apply post_step_trace_history setup codec route continuation _ wrapped.1.1.1 wrapped.1.1.2 wrapped.1.2 wrapped.2
    (wrapped_hidden_trace_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route reserveFrame ledgerCodec serverKeyId bounds _ before book held wrapped wrappedRun)
    result later

end Native

section Startup
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA OwnersAligned)
variable {ι Reader Response A : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)

private theorem startup_trace_leaf_owners (query : (WorldSpec n).Domain) (allowed : StartupQuery query)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((tracedWorld setup codec route query).run book)) :
    result.2.2.owners.length = book.2.owners.length := by
  rcases query with created | (coin | capability) | record
  · have actual := traced_world_original_support setup codec route (OracleComp.lift ((WorldSpec n).query (.inl created)))
      book.1 book.2 result (by simpa only [simulateQ_spec_query] using reached)
    simp only [simulateQ_spec_query] at actual
    change (result.1, result.2.2) ∈ support ((PqxdhRecordLiftWorld.initializeServer created).run book.2) at actual
    simp only [PqxdhRecordLiftWorld.initializeServer, StateT.run] at actual
    split at actual <;> rw [mem_support_pure_iff] at actual <;>
      rw [congrArg Prod.snd actual]
  · exact traced_coins_owner_length setup codec route (OracleComp.lift (unifSpec.query coin)) book.1 book.2 result
      (by simpa only [simulateQ_spec_query, PqxdhRecordLiftInterface.coinLift] using reached)
  · exact False.elim allowed
  · exact False.elim allowed

/-- Actual startup permits only Server initialization and literal coins, both preserving physical owner length. It retains the reached server and all World accounting, including failing startup after initialization. -/
theorem startup_trace_owner_length (work : OracleComp (WorldSpec n) A) (scope : work.AllQueriesSatisfy StartupQuery)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route) work).run book)) :
    result.2.2.owners.length = book.2.owners.length := by
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.preserves_allowed
    (tracedWorld setup codec route) StartupQuery
    (fun current => current.2.owners.length = book.2.owners.length)
    (fun query current admitted held outcome called =>
      (startup_trace_leaf_owners setup codec route query admitted current outcome called).trans held)
    work scope book rfl result reached

/-- Cold source initialization supplies empty successful-history coverage and exact source/physical owner alignment internally. Only the actual supported startup facts are used. -/
theorem cold_trace_history (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (cold : initial.state.beacons = [])
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) (owners : book.2.owners.length = 0) :
    TraceHistoryInv [] (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) book := by
  refine ⟨trace_entry_coverage_empty book.1, ?_, ?_⟩
  · change initial.state.beacons.length = book.2.owners.length
    rw [cold, owners]
    rfl
  · intro index owner found
    change initial.state.beacons[index]? = some owner at found
    simp only [cold, List.getElem?_nil, reduceCtorEq] at found

end Startup
section Whole
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every supported actual decorated hidden run has successful-history trace coverage at the SAME final source/log/trace/physical World. Startup and Prepared establish all local inputs, and top-level failure retains its actual reached World. -/
theorem ghost_hidden_trace_history {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (slots : Handle → Option (Slot n)) (world : PqxdhRecordLiftWorld.State n) (empty : world.owners = [])
    (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (ghostWorkWith configuration bounds first second budget previous ensureInit identityIndex serverKeyId (slotOf true) target)).run (slots, world))) :
    ∀ finished, result.1 = some finished → TraceHistoryInv finished.2.1.2.transcript finished.2.2 result.2 := by
  unfold ghostWorkWith at reached
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨started, startedRun, later⟩ := reached
  have startLength := startup_trace_owner_length setup codec route _
    (startup_queries (n := n) setup source ensureInit identityIndex serverKeyId) (slots, world) started startedRun
  cases startedReply : started.1 with
  | none =>
    simp only [startedReply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at later
    subst result
    intro finished impossible
    cases impossible
  | some initial =>
    have initialSupport : some initial ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW
        (n := n) setup source ensureInit identityIndex serverKeyId) := by
      simpa only [startedReply] using slot_trace_value_support _ slots (started.1, started.2.1)
        (traced_world_free_support setup codec route _ slots world started startedRun)
    have owners := (startW_started setup ensureInit identityIndex serverKeyId initial initialSupport).2
    simp only [startedReply, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at later
    obtain ⟨prepared, preparedRun, execution⟩ := later
    have preparedLength := traced_coins_owner_length setup codec route
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
      started.2.1 started.2.2 prepared preparedRun
    have initialInv := cold_trace_history previous initial owners prepared.2
      (by rw [preparedLength, startLength, empty]; rfl)
    exact program_hidden_trace_history setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared.1
      codec route configuration.reserveFrame
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public)) initial.created
      (ghostContinuation (second initial.public)) (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, [])
      prepared.2 initialInv result execution
end Whole

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_environment_trace_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_environment_trace_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_environment_trace_source excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_native_preserves_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_native_preserves_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_native_preserves_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_preserves_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_native_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_native_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_native_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_history_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_secret_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_secret_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_secret_history excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_hidden_trace_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_hidden_trace_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_hidden_trace_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.wrap_inv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_world_owner_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_world_owner_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_world_owner_length includes [OracleComp.simulateQ_run_preserves_inv_of_query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_trace_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_trace_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_trace_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_presence]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_step_trace_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_step_trace_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_step_trace_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.post_trace_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.program_hidden_trace_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.program_hidden_trace_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.program_hidden_trace_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.wrapped_hidden_trace_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.startup_trace_owner_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.startup_trace_owner_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.startup_trace_owner_length includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.preserves_allowed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.cold_trace_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.cold_trace_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.cold_trace_history excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_trace_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_trace_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_hidden_trace_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.program_hidden_trace_history]
