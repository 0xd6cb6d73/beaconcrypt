-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePrepareView

/-! The actual saved-owner driver kernel retains its classical operands, original counted coins and complete Early KEM provider. Its entering-view laws compose the exact original primitive program without an incoming source or handler-frame promise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Exact per-query state maps compose through the same original free program and its own reached continuation. -/
theorem finish_state_program_view {I J A S T : Type} {spec : OracleSpec I} {base : OracleSpec J}
    (view : S → T) (original : QueryImpl spec (StateT S (OracleComp base)))
    (erased : QueryImpl spec (StateT T (OracleComp base)))
    (leaf : ∀ query before, Prod.map id view <$> (original query).run before = (erased query).run (view before))
    (work : OracleComp spec A) (before : S) :
    Prod.map id view <$> (simulateQ original work).run before = (simulateQ erased work).run (view before) := by
  revert before
  induction work using OracleComp.inductionOn with
  | pure value => intro before; rfl
  | query_bind query next ih =>
      intro before
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← leaf query before]
      simp only [bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro result supported
      exact ih result.1 result.2

/-- The actual counted Beacon coin program retains one original joint result and full reached view. -/
theorem finish_coins_program_view {A : Type} (direction : Direction) (position : Nat)
    (work : ProbComp A) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (simulateQ beaconCoins work).run before =
      (simulateQ (erasedBeaconCoins (source := source)) work).run (slotView direction position before) :=
  finish_state_program_view _ _ _
    (fun query current => congrFun (congrFun (beacon_coins_view direction position) query) current) work before

/-- The original exposed/ordinary provider routing, retaining the complete original provider action. -/
noncomputable def erasedFinishRoutedKem {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl (RegistrationNativeSecretWordKemInterface.Routed KemSK)
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
  | .inr (.inr key) => if exposed then erasedProviderWork (source := source)
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inr key)))
    else erasedProviderWork (source := source) (StateT.lift (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)))
  | query => erasedProviderWork (source := source)
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query)

/-- Every routed original provider query has its same optional reply and full reached provider/Word view. -/
theorem finish_routed_kem_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (direction : Direction) (position : Nat)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (routedKem setup selected pairs publicKey challenge exposed query).run before =
    (erasedFinishRoutedKem (source := source) setup selected pairs publicKey challenge exposed query).run
      (slotView direction position before) := by
  rcases query with query | (query | key)
  · exact provider_work_view direction position _ before
  · exact provider_work_view direction position _ before
  · cases exposed <;> exact provider_work_view direction position _ before

/-- The same saved-owner operands and original provider callbacks evaluated on the entering kept Word state. -/
noncomputable def erasedFinishKernel {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
  | .inl (.inl query) => simulateQ (erasedBeaconCoins (source := source)) (Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)
  | .inl (.inr query) => erasedFinishRoutedKem (source := source) setup selected pairs publicKey challenge exposed (.inr query)
  | .inr _ => pure .None

/-- Every actual saved-owner primitive has an unconditional joint original reply/full entering-view law. -/
theorem finish_kernel_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (direction : Direction) (position : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before =
    (erasedFinishKernel setup selected pairs publicKey challenge exposed owner oneTime query).run
      (slotView direction position before) := by
  rcases query with (query | query) | query
  · exact finish_coins_program_view direction position _ before
  · exact finish_routed_kem_view setup selected pairs publicKey challenge exposed direction position (.inr query) before
  · rfl

/-- Every complete original driver primitive program threads the same returned value and full kept state internally. -/
theorem finish_kernel_program_view {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (direction : Direction) (position : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before =
    (simulateQ (erasedFinishKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run
      (slotView direction position before) :=
  finish_state_program_view _ _ _
    (finish_kernel_view setup selected pairs publicKey challenge exposed owner oneTime direction position) work before

/-- Concrete same-result leaf field preservation composes through the original computation. -/
theorem finish_state_program_field {I J A S F : Type} {spec : OracleSpec I} {base : OracleSpec J}
    (field : S → F) (original : QueryImpl spec (StateT S (OracleComp base)))
    (leaf : ∀ query before result, result ∈ support ((original query).run before) → field result.2 = field before)
    (work : OracleComp spec A) (before : S) (result : A × S)
    (supported : result ∈ support ((simulateQ original work).run before)) : field result.2 = field before := by
  revert before result supported
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro before result supported
      simp only [simulateQ_pure, StateT.run_pure] at supported
      have equal : result = (value, before) := by simpa using supported
      cases equal
      rfl
  | query_bind query next ih =>
      intro before result supported
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
      obtain ⟨step, stepSupported, tailSupported⟩ := mem_support_bind_peel _ _ supported
      exact (ih step.1 step.2 result tailSupported).trans (leaf query before step stepSupported)

/-- The actual counted/masked coin callback preserves the exact physical owner table on its same reached result. -/
theorem finish_coin_table (query : unifSpec.Domain) (before : State n source P KemSK)
    (result : unifSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((beaconCoins query).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners := by
  simp only [beaconCoins, World.maskedQueries, World.queries, worldWork, nativeWork,
    effects, effectKind, sampled, chargeKind, addUniform, finishNative,
    StateT.run, bind_pure_comp, Functor.map_map] at supported
  obtain ⟨actual, _, equal⟩ := mem_support_map_peel _ _ supported
  cases equal
  rfl

/-- The exact original complete coin program preserves the same physical table internally. -/
theorem finish_coins_program_table {A : Type} (work : ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ beaconCoins work).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners :=
  finish_state_program_field (fun current : State n source P KemSK => current.1.1.server.world.world.owners) _ finish_coin_table work before result supported

/-- Every actual provider operation preserves the physical owner table while retaining its real reached provider state. -/
theorem finish_provider_table {A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((provider work).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners := by
  simp only [provider, cellWork, providerWork, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, _, equal⟩ := mem_support_map_peel _ _ supported
  cases equal
  rfl

/-- The actual complete kernel query supplies its physical-table preservation without a caller frame. -/
theorem finish_kernel_table {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners := by
  rcases query with (query | query) | query
  · exact finish_coins_program_table _ before result supported
  · rcases query with query | key
    · exact finish_provider_table _ before result supported
    · cases exposed <;> exact finish_provider_table _ before result supported
  · change result ∈ support (pure (.None, before) : OracleComp ServiceSpec _) at supported
    have equal : result = (.None, before) := by simpa using supported
    cases equal
    rfl

/-- One complete original primitive program preserves its same physical table on its actual supported result. -/
theorem finish_kernel_program_table {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners :=
  finish_state_program_field (fun current : State n source P KemSK => current.1.1.server.world.world.owners) _
    (finish_kernel_table setup selected pairs publicKey challenge exposed owner oneTime) work before result supported

/-- Detached owner classification is derived from that same reached physical table, without an external owner frame. -/
theorem finish_kernel_program_owner_views {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (direction : Direction) (position : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before)) :
    projectedOwners direction position result.2.1.1 owners = projectedOwners direction position before.1.1 owners := by
  have table := finish_kernel_program_table setup selected pairs publicKey challenge exposed owner oneTime work before result supported
  unfold projectedOwners
  apply congrArg (fun f => owners.map f)
  funext current
  unfold beaconOwnerView eraseCompletedFor
  rw [table]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_view' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coins_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coins_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRoutedKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRoutedKem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_routed_kem_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_routed_kem_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishKernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_field' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_field
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coin_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coin_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coins_program_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coins_program_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_provider_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_provider_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_owner_views' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_owner_views

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_coins_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_routed_kem_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_table includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_table]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_owner_views includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_table]
