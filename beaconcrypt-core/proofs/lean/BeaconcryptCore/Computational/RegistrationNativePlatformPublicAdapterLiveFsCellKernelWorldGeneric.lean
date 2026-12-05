-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld
/-! A monad-polymorphic World record handler admits a literal cell-oracle program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld (World produce)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {P : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def serverStep (cell : QueryImpl CellSpec (StateT (P × Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) m)))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) : StateT (World n) (StateT P m) (RawCtxServerMixed.SourceSpec.Range query) := fun before previous =>
  match before.server with
  | none => match query with
      | .inl _ => pure ((none, before), previous)
      | .inr _ => pure ((.None, before), previous)
  | some server => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.serverTag query) result.2.2
      { before with server := some { server with records := result.1.1.2 }, primitive := result.1.2 }), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server cell backend
        PqxdhRefinement.absBytes (fun _ => server.sender) route decode query).run server.records).run before.primitive).run (previous, [])

noncomputable def beaconStep (cell : QueryImpl CellSpec (StateT (P × Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) m)))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    StateT (World n) (StateT P m) (RawCtxMixedOwner.SourceSpec.Range query) := fun before previous =>
  match before.owners[owner]? with
  | none => pure ((PqxdhDeploymentNative.absent query, before), previous)
  | some phase => (fun result => ((result.1.1.1, produce (PqxdhDeploymentNative.beaconTag owner) result.2.2
      { before with
        owners := before.owners.set owner result.1.1.2.1
        ownerRaw := Function.update before.ownerRaw owner result.1.1.2.2, primitive := result.1.2 }), result.2.1)) <$>
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon cell backend decode query).run
          (phase, before.ownerRaw owner)).run before.primitive).run (previous, [])

noncomputable def handler (cell : QueryImpl CellSpec (StateT (P × Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) m)))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT (World n) (StateT P m))
  | .inl (.inl input) => serverStep cell backend route decode (.inl input)
  | .inl (.inr raw) => serverStep cell backend route decode (.inr raw)
  | .inr (owner, .inl plaintext) => beaconStep cell backend decode owner (.inl plaintext)
  | .inr (owner, .inr raw) => beaconStep cell backend decode owner (.inr raw)

/-- The protected cell request remains a literal oracle query; no hidden chain bytes enter this client. -/
noncomputable def cellQuery : QueryImpl CellSpec (StateT (P × Frames) (OracleComp (CellSpec + unifSpec))) :=
  fun query => StateT.lift ((CellSpec + unifSpec).query (.inl query))

/-- The actual record routing is now a program over the opaque cell oracle and a separately supplied backend. -/
noncomputable def cellHandler
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × Frames) (OracleComp (CellSpec + unifSpec)))))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :=
  handler (n := n) cellQuery backend route decode

/-- Reify the actual native backend's random coins into the same public random oracle. -/
noncomputable def nativeBackend {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × Frames) (OracleComp (CellSpec + unifSpec)))) := fun query primitive previous =>
  simulateQ (fun coin => (CellSpec + unifSpec).query (.inr coin))
    (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve query).run primitive).run previous)

/-- The real frame/backend program and cell callbacks form one cell-oracle record client; secrecy of its supplied state is a separate obligation. -/
noncomputable def recordClient {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) :=
  cellHandler (n := n) (nativeBackend setup codec reserve) route codec.frameRead

/-- The source interpreter keeps the existing lineage service and the same random coins. -/
noncomputable def evaluate (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : PqxdhSecretInputKdf.RootOutput) : QueryImpl (CellSpec + unifSpec) ProbComp
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl source start [] 0 query
  | .inr coin => unifSpec.query coin

/-- Interpreting one reified cell request uses the same production lineage callback and preserves its auxiliary state. -/
theorem cellQuery_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : PqxdhSecretInputKdf.RootOutput) (query : CellSpec.Domain) (previous : P × Frames) :
    simulateQ (evaluate source start) ((cellQuery (P := P) query).run previous) =
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells source start query).run previous) := by
  simp [cellQuery, evaluate, RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells,
    StateT.run_lift]

/-- One dynamic derivation interprets to the exact production operation and primitive charge. -/
theorem derive_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : PqxdhSecretInputKdf.RootOutput)
    (handle : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate source start)
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.derive (cellQuery (P := P)) handle).run primitive).run previous) =
    (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.derive
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells source start) handle).run primitive).run previous) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.derive
  dsimp only [StateT.run]
  change simulateQ (evaluate source start)
      (((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)) <$>
        simulateQ (cellQuery (P := P)) (RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step handle)).run previous) =
      (((fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells source start)
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step handle)).run previous)
  rw [StateT.run_map, StateT.run_map, simulateQ_map, QueryImpl.simulateQ_mapStateTBase_run]
  have same : (evaluate source start).mapStateTBase (cellQuery (P := P)) =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells source start := by
    funext query previous
    exact cellQuery_source source start query previous
  rw [same]

/-- Reified native backend coins interpret back to the exact original backend, including its dynamic state and frame journal. -/
theorem nativeBackend_source {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start) (((nativeBackend setup codec reserve query).run primitive).run previous) =
      (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve query).run primitive).run previous) := by
  simp only [nativeBackend, StateT.run]
  rw [← QueryImpl.simulateQ_compose]
  have same : evaluate setup.source start ∘ₛ (fun coin => ((CellSpec + unifSpec).query (.inr coin) : OracleComp (CellSpec + unifSpec) _)) =
      QueryImpl.id' unifSpec := by
    funext coin
    simp [QueryImpl.compose, evaluate, QueryImpl.id']
  rw [same, simulateQ_id']

/-- Any adaptive native callback program retains the actual backend result and both state layers. -/
theorem nativeBackend_program_source {I KemSK E Reader Response Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value) (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start) (((simulateQ (nativeBackend setup codec reserve) work).run primitive).run previous) =
      (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) work).run primitive).run previous) := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [nativeBackend_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

/-- Each receive subcall interprets the same opaque KDF or exact native opening callback. -/
theorem receiveLabels_source {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (query : (RawCtxChainReceive.ReceiveSpec RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle RatchetMaterial
      RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels cellQuery
        (nativeBackend setup codec reserve) query).run primitive).run previous) =
    (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels
       (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
       (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) query).run primitive).run previous) := by
  cases query with
  | inl handle => exact derive_source setup.source start handle primitive previous
  | inr pending =>
    simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative,
      QueryImpl.compose, nativeBackend_program_source]

/-- Each send subcall interprets the same opaque KDF or exact native sealing callback. -/
theorem sendLabels_source {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (query : (RawCtxChainSend.SendSpec RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle RatchetMaterial
      RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted).Domain)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels cellQuery
        (nativeBackend setup codec reserve) query).run primitive).run previous) =
    (((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels
       (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
       (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) query).run primitive).run previous) := by
  cases query with
  | inl handle => exact derive_source setup.source start handle primitive previous
  | inr pending =>
    simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative,
      QueryImpl.compose, nativeBackend_program_source]

/-- The complete adaptive receive continuation preserves both actual backend state layers. -/
theorem receiveProgram_source {I KemSK E Reader Response Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp (RawCtxChainReceive.ReceiveSpec RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted) Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels cellQuery
        (nativeBackend setup codec reserve)) work).run primitive).run previous) =
    (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work).run primitive).run previous) := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [receiveLabels_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

/-- The complete adaptive send continuation preserves both actual backend state layers. -/
theorem sendProgram_source {I KemSK E Reader Response Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp (RawCtxChainSend.SendSpec RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted) Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels cellQuery
        (nativeBackend setup codec reserve)) work).run primitive).run previous) =
    (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work).run primitive).run previous) := by
  induction work using OracleComp.inductionOn generalizing primitive previous with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [sendLabels_source]
    exact bind_congr fun result => ih result.1.1 result.1.2 result.2

private theorem mapped_source {A B : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : PqxdhSecretInputKdf.RootOutput) (f : A → B)
    (left : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) (OracleComp (CellSpec + unifSpec))) A)
    (right : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp) A)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames)
    (same : simulateQ (evaluate source start) ((left.run primitive).run previous) = ((right.run primitive).run previous)) :
    simulateQ (evaluate source start) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous) := by
  simp only [StateT.run_map, simulateQ_map]
  rw [same]

/-- Every owner send or receive branch interprets through the same actual callbacks and poststates. -/
theorem owner_source {I KemSK E Reader Response Metadata : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxChainOwner.State RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Kernel Metadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      ((((RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls cellQuery
        (nativeBackend setup codec reserve)) sender decode query).run before).run primitive).run previous) =
    ((((RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) sender decode query).run before).run primitive).run previous) := by
  cases query with
  | inl plaintext =>
    simp only [RawCtxChainOwner.ownerImpl, RawCtxChainOwner.sendOwner, StateT.run,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls]
    by_cases empty : plaintext.isEmpty = true
    · simp only [empty, ite_true]
      change simulateQ (evaluate setup.source start) (pure (((none, before), primitive), previous)) = _
      simp only [simulateQ_pure]
      rfl
    · simp only [empty, Bool.false_eq_true, ite_false, bind_pure_comp]
      let work := RawCtxChainSend.execute (Output := RawCtxSourceSend.Encrypted) before.kernel (⟨plaintext, before.expectedSender, sender, before.associatedData⟩ : RawCtxSourceSend.SealContext)
      let left := simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels cellQuery (nativeBackend setup codec reserve)) work
      let right := simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work
      let f := fun result : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Kernel × Option RawCtxSourceSend.Encrypted =>
        (result.2, {before with kernel := result.1})
      change simulateQ (evaluate setup.source start) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
      exact mapped_source setup.source start f left right primitive previous (sendProgram_source setup codec reserve start work primitive previous)
  | inr raw =>
    simp only [RawCtxChainOwner.ownerImpl, RawCtxChainOwner.rawReceive, StateT.run,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls]
    by_cases empty : raw.isEmpty = true
    · simp only [empty, ite_true]
      change simulateQ (evaluate setup.source start) (pure ((RawCtxChainOwner.publish before (before.kernel, .None), primitive), previous)) = _
      simp only [simulateQ_pure]
      rfl
    · simp only [empty, Bool.false_eq_true, ite_false]
      cases decoded : decode raw with
      | none =>
        change simulateQ (evaluate setup.source start) (pure ((RawCtxChainOwner.publish before (before.kernel, .None), primitive), previous)) = _
        simp only [simulateQ_pure]
        rfl
      | some frame =>
        by_cases valid : RawCtxReceive.ValidFrame before.expectedSender before.associatedData frame
        · simp only [valid, ite_true, bind_pure_comp]
          let work := RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) before.kernel frame.sequence (⟨raw, frame, before.associatedData⟩ : RawCtxWholeOwner.OpenContext)
          let left := simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels cellQuery (nativeBackend setup codec reserve)) work
          let right := simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels
            (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) work
          change simulateQ (evaluate setup.source start) (((RawCtxChainOwner.publish before <$> left).run primitive).run previous) =
            (((RawCtxChainOwner.publish before <$> right).run primitive).run previous)
          exact mapped_source setup.source start (RawCtxChainOwner.publish before) left right primitive previous (receiveProgram_source setup codec reserve start work primitive previous)
        · simp only [valid, ite_false]
          change simulateQ (evaluate setup.source start) (pure ((RawCtxChainOwner.publish before (before.kernel, .None), primitive), previous)) = _
          simp only [simulateQ_pure]
          rfl

/-- The same generic callbacks specialize definitionally to the current complete World handler. -/
theorem handler_source {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (cell : QueryImpl CellSpec (StateT (P × Frames) ProbComp)) (route : RawCtxServerRouting.SenderDecoder) :
    handler (n := n) cell (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) route codec.frameRead =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorld.handler setup codec reserve cell route := by
  funext query
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩ <;> rfl

#guard_full_output_values owner_source includes [sendProgram_source, receiveProgram_source]
#guard_full_output_values receiveProgram_source includes [receiveLabels_source]
#guard_full_output_values sendProgram_source includes [sendLabels_source]
#guard_full_output_values recordClient includes [cellHandler, nativeBackend]
#guard_full_output_values cellHandler includes [handler, cellQuery, serverStep, beaconStep]
#guard_full_output_values serverStep includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server]
#guard_full_output_values beaconStep includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.serverStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.serverStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.beaconStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.beaconStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.cellQuery' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.cellQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.cellHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.cellHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.nativeBackend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.nativeBackend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.recordClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.recordClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.evaluate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.evaluate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.cellQuery_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.cellQuery_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.nativeBackend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.nativeBackend_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.derive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.nativeBackend_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.nativeBackend_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.receiveLabels_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.receiveLabels_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.sendLabels_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.sendLabels_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.receiveProgram_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.receiveProgram_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.sendProgram_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.sendProgram_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.owner_source
