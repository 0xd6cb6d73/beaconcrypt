-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlClientEntrance
/-! The unchanged ordinary registration client executes its actual low calls through the full ledger and private view bookkeeping, retaining the same sequential H states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- The actual ordinary public client uses the unchanged ledger/view stack over the actual live H implementation. -/
noncomputable def ordinaryClientH (cfg : Runtime n source P KemSK E base) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (StateT (StateG CellService.Handle source KemSK × StateH n source P KemSK) (OracleComp CellSpec)) :=
  fun query => stack
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
    (wordH cfg index target) (.inl (.inl query))

omit [AdapterSealPrimitive.Operations] in
/-- The original complete private bookkeeping after one ordinary callback retains its actual observations, view, full reply and ledger record. -/
noncomputable def ordinaryAfterH (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (reply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command))
    (observations : List (Option CellService.Handle))
    (before : StateH n source P KemSK) (client : StateG CellService.Handle source KemSK) :
    StateG CellService.Handle source KemSK :=
  {(afterLowG last none (.inl (.inr command)) reply observations (viewH (maskNativeH before.1.1)) client) with
    ledger := RegistrationNativeLedger.record client.ledger
      ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), reply⟩}

private theorem ordinary_unmasked_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : (RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) ×
      List (Option CellService.Handle)) × StateH n source P KemSK)
    (masked : (lowH cfg index before.1.1.parsedAccepts (.inl (.inr command))).run
      ((maskNativeH before.1.1, before.1.2), before.2) =
      (lowH cfg index before.1.1.parsedAccepts (.inl (.inr command))).run before)
    (supported : actual ∈ support (simulateQ cells
      ((lowH cfg index before.1.1.parsedAccepts (.inl (.inr command))).run before))) :
    (RegistrationNativeInterface.project .P
      (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) actual.1.1,
      (ordinaryAfterH command actual.1.1 actual.1.2 before client, actual.2)) ∈ support (simulateQ cells
        ((ordinaryClientH cfg index target serverKid bounds refused (.inr command)).run (client, before))) := by
  apply client_ordinary_h_supported
  change actual ∈ support (simulateQ cells
    ((lowH cfg index before.1.1.parsedAccepts (.inl (.inr command))).run
      ((maskNativeH before.1.1, before.1.2), before.2)))
  rw [masked]
  exact supported

omit [AdapterSealPrimitive.Operations] in
private theorem prefix_stack_supported {S : Type}
    (handler : QueryImpl (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (StateT S ProbComp))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owner token : Nat) (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max)
    (response : PqxdhServerRegistrationPublication.Response) (before created published accepted built : S)
    (first : (some owner, created) ∈ support ((handler (.inr (.create edPin.to_slice mlPin.to_slice keyId))).run before))
    (second : (some bytes, published) ∈ support ((handler (.inr (.bundle owner))).run created))
    (third : (some token, accepted) ∈ support ((handler (.inr (.accept
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits)))).run published))
    (fourth : (some response, built) ∈ support ((handler (.inr (.build token none))).run accepted)) :
    (some response, built) ∈ support ((simulateQ handler
      (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient edPin mlPin keyId)).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
  refine ⟨(some owner, created), first, ?_⟩
  dsimp only
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
  refine ⟨(some bytes, published), second, ?_⟩
  dsimp only
  rw [dite_eq_left fits]
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
  refine ⟨(some token, accepted), third, ?_⟩
  dsimp only
  change (some response, built) ∈ support ((simulateQ handler
    ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query (.inr (.build token none)) :
      OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
        ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).Range (.inr (.build token none))))).run accepted)
  rw [simulateQ_spec_query]
  exact fourth

/-- Four SAME sequential actual raw outcomes run through the unchanged public registration prefix, including its original byte-width branch, and retain the exact complete client and H states. -/
theorem registration_prefix_client_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owner token : Nat) (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max)
    (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet)
    (response : PqxdhServerRegistrationPublication.Response)
    (acceptObs buildObs : List (Option CellService.Handle))
    (client : StateG CellService.Handle source KemSK)
    (before created published accepted built : StateH n source P KemSK)
    (createdSupport : ((some owner, []), created) ∈ support (simulateQ cells
      ((lowH cfg index before.1.1.parsedAccepts
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)))
    (bundleSupport : ((some bytes, []), published) ∈ support (simulateQ cells
      ((lowH cfg index created.1.1.parsedAccepts (.inl (.inr (.bundle owner)))).run created)))
    (acceptSupport : ((some token, acceptObs), accepted) ∈ support (simulateQ cells
      ((lowH cfg index published.1.1.parsedAccepts (.inl (.inr (.accept
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits))))).run published)))
    (buildSupport : ((some response, buildObs), built) ∈ support (simulateQ cells
      ((lowH cfg index accepted.1.1.parsedAccepts (.inl (.inr (.build token none)))).run accepted))) :
    ∃ createdClient publishedClient acceptedClient builtClient,
      createdClient = ordinaryAfterH (.create edPin.to_slice mlPin.to_slice keyId) (some owner) [] before client ∧
      publishedClient = ordinaryAfterH (.bundle owner) (some bytes) [] created createdClient ∧
      acceptedClient = ordinaryAfterH (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits))
        (some token) acceptObs published publishedClient ∧
      builtClient = ordinaryAfterH (.build token none) (some response) buildObs accepted acceptedClient ∧
      (some response, (builtClient, built)) ∈ support (simulateQ cells
        ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
          (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient edPin mlPin keyId)).run (client, before))) := by
  let c1 := ordinaryAfterH (.create edPin.to_slice mlPin.to_slice keyId) (some owner) [] before client
  let c2 := ordinaryAfterH (.bundle owner) (some bytes) [] created c1
  let c3 := ordinaryAfterH (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits))
    (some token) acceptObs published c2
  let c4 := ordinaryAfterH (.build token none) (some response) buildObs accepted c3
  have first := ordinary_unmasked_supported cfg cells index target serverKid bounds refused
    (.create edPin.to_slice mlPin.to_slice keyId) client before ((some owner, []), created)
    (raw_create_mask_input cfg index before.1.1.parsedAccepts edPin mlPin keyId before) createdSupport
  change (some owner, (c1, created)) ∈ _ at first
  have second := ordinary_unmasked_supported cfg cells index target serverKid bounds refused
    (.bundle owner) c1 created ((some bytes, []), published)
    (raw_bundle_mask_input cfg index created.1.1.parsedAccepts owner created) bundleSupport
  change (some bytes, (c2, published)) ∈ _ at second
  have parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits)) = some packet := by
    rw [raw_finish_plaintext_bytes]
    exact decoded
  have third := ordinary_unmasked_supported cfg cells index target serverKid bounds refused
    (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits)) c2 published
    ((some token, acceptObs), accepted)
    (raw_accept_mask_input cfg index published.1.1.parsedAccepts _ packet parsed published) acceptSupport
  change (some token, (c3, accepted)) ∈ _ at third
  have fourth := ordinary_unmasked_supported cfg cells index target serverKid bounds refused
    (.build token none) c3 accepted ((some response, buildObs), built)
    (raw_build_mask_input cfg index accepted.1.1.parsedAccepts token none accepted) buildSupport
  change (some response, (c4, built)) ∈ _ at fourth
  refine ⟨c1, c2, c3, c4, rfl, rfl, rfl, rfl, ?_⟩
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact prefix_stack_supported (cells.mapStateTBase (ordinaryClientH cfg index target serverKid bounds refused))
    edPin mlPin keyId owner token bytes fits response (client, before) (c1, created) (c2, published)
    (c3, accepted) (c4, built) first second third fourth

omit [AdapterSealPrimitive.Operations] in
private theorem finish_stack_supported {S : Type}
    (handler : QueryImpl (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (StateT S ProbComp))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (fits : response.serialized.length ≤ Usize.max)
    (application : Pqxdh.Bytes) (before built finished : S)
    (prefixMember : (some response, built) ∈ support ((simulateQ handler
      (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient edPin mlPin keyId)).run before))
    (lastCall : (some application, finished) ∈ support ((handler (.inr (.finish 0
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits)))).run built)) :
    (some application, finished) ∈ support ((simulateQ handler
      (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient edPin mlPin keyId)).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
  refine ⟨(some response, built), prefixMember, ?_⟩
  dsimp only
  let finishCall : response.serialized.length ≤ Usize.max →
      OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P) (Option Pqxdh.Bytes) :=
    fun bounded => (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query
      (.inr (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized bounded)))
  change (some application, finished) ∈ support ((simulateQ handler
    (if bounded : response.serialized.length ≤ Usize.max then finishCall bounded else pure none)).run built)
  rw [dite_eq_left fits]
  change (some application, finished) ∈ support ((simulateQ handler
    ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query
      (.inr (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits))) :
      OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
        ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).Range
          (.inr (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits)))))).run built)
  rw [simulateQ_spec_query]
  exact lastCall

/-- The original public Finish client appends its ONE actual Finish using the SAME returned response bytes, preserving the full client bookkeeping and reached H state. -/
theorem registration_finish_client_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (fits : response.serialized.length ≤ Usize.max)
    (application : Pqxdh.Bytes) (observations : List (Option CellService.Handle))
    (client builtClient : StateG CellService.Handle source KemSK)
    (before built finished : StateH n source P KemSK)
    (prefixSupport : (some response, (builtClient, built)) ∈ support (simulateQ cells
      ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
        (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient edPin mlPin keyId)).run (client, before))))
    (finishSupport : ((some application, observations), finished) ∈ support (simulateQ cells
      ((lowH cfg index built.1.1.parsedAccepts (.inl (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits))))).run built))) :
    ∃ finishedClient,
      finishedClient = ordinaryAfterH (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits))
        (some application) observations built builtClient ∧
      (some application, (finishedClient, finished)) ∈ support (simulateQ cells
        ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
          (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient edPin mlPin keyId)).run (client, before))) := by
  have lastCall := ordinary_unmasked_supported cfg cells index target serverKid bounds refused
    (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits))
    builtClient built ((some application, observations), finished)
    (raw_finish_mask_input cfg index built.1.1.parsedAccepts 0 _ built) finishSupport
  let finalClient := ordinaryAfterH (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext response.serialized fits))
    (some application) observations built builtClient
  change (some application, (finalClient, finished)) ∈ _ at lastCall
  refine ⟨finalClient, rfl, ?_⟩
  rw [QueryImpl.simulateQ_mapStateTBase_run] at prefixSupport ⊢
  exact finish_stack_supported (cells.mapStateTBase (ordinaryClientH cfg index target serverKid bounds refused))
    edPin mlPin keyId response fits application (client, before) (builtClient, built) (finalClient, finished)
    prefixSupport lastCall

/-- Restricting the literal client stack to ordinary calls is exactly the original high-interface embedding, with both full returned states retained. -/
theorem ordinary_client_embed_run (cfg : Runtime n source P KemSK E base) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    {A : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P) A)
    (before : StateG CellService.Handle source KemSK × StateH n source P KemSK) :
    (simulateQ (ordinaryClientH cfg index target serverKid bounds refused) work).run before =
    (simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
      (wordH cfg index target))
      (simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P) work)).run before := by
  have same : (stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
      (wordH cfg index target) ∘ₛ RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P) =
      ordinaryClientH cfg index target serverKid bounds refused := by
    funext query
    simp only [QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed, simulateQ_spec_query, ordinaryClientH]
  rw [← QueryImpl.simulateQ_compose, same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinaryClientH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinaryClientH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinaryAfterH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinaryAfterH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registration_prefix_client_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registration_prefix_client_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registration_finish_client_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registration_finish_client_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_client_embed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_client_embed_run
