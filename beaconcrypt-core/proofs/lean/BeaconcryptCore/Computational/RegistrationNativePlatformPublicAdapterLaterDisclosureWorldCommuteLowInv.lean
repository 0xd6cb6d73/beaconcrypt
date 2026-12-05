-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowCodex
/-! Per-low-query commutation of the route-A' World client: preservation of the joint invariant.

The view equations of the World client hold from joint states satisfying `Inv`: the environment's record World coordinate is the placeholder (`Placed`), its current classical fields are covered by its archive and the startup fields (`Covered`), its construction record and startup client are the fixed ones, and its Beacon owner table is aligned with the World owners (`OwnersAligned`). This module proves that every World-client native query preserves the first three parts (`base_preserved`), and that every native query other than an environment command preserves owner alignment (`aligned_bypass`): coins and the public hash leave the owner table and the World owners unchanged, and a record send changes the World owners only in place (`List.set`) and the environment only at its platform coordinate. For an environment command the annotated step appends exactly the captured current fields to the archive, so coverage is kept, and the World-external callbacks keep the placeholder (`LaterDisclosureWorldCommuteLocal.Step.placed`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env EnvM Placed OwnersAligned withWorld worldOf zoom)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World EntryCache maskJ maskE maskW JointA jointA
  jointRunA codexRun jointRun joint Step Input)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- The part of the joint invariant that does not concern the Beacon owner table. -/
def BaseInv (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (s : JointA n mlSource KemSK P) : Prop :=
  Placed s.1 ∧ Covered s.1 ∧ s.1.created = created ∧ s.1.start = start

/-- The joint invariant is the base invariant together with owner alignment. -/
theorem inv_iff (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (s : JointA n mlSource KemSK P) :
    Inv created start s ↔ BaseInv created start s ∧ OwnersAligned s.1.entry s.2 :=
  ⟨fun ⟨placed, aligned, covered, fixed, started⟩ => ⟨⟨placed, covered, fixed, started⟩, aligned⟩,
    fun ⟨⟨placed, covered, fixed, started⟩, aligned⟩ => ⟨placed, aligned, covered, fixed, started⟩⟩

/-- Changing only the platform coordinate of the environment keeps the base invariant. -/
theorem base_platform (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (a : EA n mlSource KemSK P) (p : P) (w w' : World n)
    (prior : BaseInv created start (a, w)) :
    BaseInv created start ({ a with entry := { a.entry with platform := p } }, w') := prior

/-- Changing only the platform coordinate of the environment and the World owners in place keeps owner alignment. -/
theorem aligned_platform (a : EA n mlSource KemSK P) (p : P) (w w' : World n) (prior : OwnersAligned a.entry w)
    (length : w'.owners.length = w.owners.length) :
    OwnersAligned { a with entry := { a.entry with platform := p } }.entry w' :=
  ⟨prior.1.trans length.symm, prior.2⟩

/-- Coins lifted into World coins leave the World owners unchanged on every reached outcome. -/
theorem coins_owners {Reader Response α : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : ProbComp α) (w : World n) :
    ∀ r ∈ support ((simulateQ (worldImpl setup codec route) (simulateQ PqxdhRecordLiftInterface.coinLift work)).run w),
      r.2.owners = w.owners := by
  intro r reached
  have viewed : Prod.map id maskW r ∈ support ((fun value => (value, maskW w)) <$> work) := by
    rw [← closed_mask setup codec route work w, support_map]
    exact ⟨r, reached, rfl⟩
  rw [support_map] at viewed
  obtain ⟨value, -, same⟩ := viewed
  exact (congrArg (fun x : α × World n => x.2.owners) same).symm

/-- A Server record step keeps the World owners. -/
theorem serverStep_owners {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (w : World n) :
    ∀ r ∈ support ((PqxdhRecordLiftWorld.serverStep setup codec route query).run w), r.2.owners = w.owners := by
  intro r reached
  unfold PqxdhRecordLiftWorld.serverStep at reached
  cases found : w.server with
  | none =>
      cases query <;> simp only [StateT.run, found, support_pure, Set.mem_singleton_iff] at reached <;> subst reached <;> rfl
  | some server =>
      simp only [StateT.run, found, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
      obtain ⟨result, -, rfl⟩ := reached
      rfl

/-- A Beacon record step changes the World owners only in place. -/
theorem beaconStep_owners {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (w : World n) :
    ∀ r ∈ support ((PqxdhRecordLiftWorld.beaconStep setup codec owner query).run w), r.2.owners.length = w.owners.length := by
  intro r reached
  unfold PqxdhRecordLiftWorld.beaconStep at reached
  cases found : w.owners[owner]? with
  | none =>
      simp only [StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      rfl
  | some phase =>
      simp only [StateT.run, found, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
      obtain ⟨result, -, rfl⟩ := reached
      exact List.length_set

/-- A record request to the guarded World changes the World owners only in place. -/
theorem record_owners {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (w : World n) :
    ∀ r ∈ support ((worldImpl setup codec route (.inr (.inr query))).run w), r.2.owners.length = w.owners.length := by
  intro r reached
  simp only [worldImpl, CborRecordWorldSimulation.guarded, StateT.run] at reached
  split at reached
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    subst reached
    rfl
  · rcases query with (pair | raw) | ⟨owner, plaintext | raw⟩
    · exact congrArg List.length (serverStep_owners setup _ route (.inl pair) w r reached)
    · exact congrArg List.length (serverStep_owners setup _ route (.inr raw) w r reached)
    · exact beaconStep_owners setup _ owner (.inl plaintext) w r reached
    · exact beaconStep_owners setup _ owner (.inr raw) w r reached

section Bypass
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

local notation "worldOf'" => worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route

omit primitive in
/-- A gated World-client send whose World send changes the owners only in place keeps the joint invariant. -/
theorem gated_inv (send : StateT (World n) ProbComp (Option RawCtxSourceSend.Encrypted)) (a : EA n mlSource KemSK P) (w : World n)
    (sendOwners : ∀ r ∈ support (send.run w), r.2.owners.length = w.owners.length) (prior : Inv created start (a, w)) :
    ∀ r ∈ support (send.run w >>= fun r => (fun g => (g.1.1, (g.1.2, g.2))) <$>
      (simulateQ worldOf' (simulateQ PqxdhRecordLiftInterface.coinLift
        ((RegistrationNativePlatformOrdinaryGate.gate (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame)
          (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length) r.1).run a))).run r.2), Inv created start r.2 := by
  intro r reached
  rw [gated_shape setup wire route reserveFrame send a w, support_map] at reached
  obtain ⟨inner, reached, rfl⟩ := reached
  simp only [mem_support_bind_iff, support_map] at reached
  obtain ⟨sent, sentReached, gated, gatedReached, rfl⟩ := reached
  have coinsKept := coins_owners setup (RegistrationNativeWire.ledgerCodec wire) route _ sent.2 gated gatedReached
  have based := (inv_iff created start (a, w)).mp prior
  refine (inv_iff created start _).mpr ⟨base_platform created start a _ w _ based.1, ?_⟩
  exact aligned_platform a _ w _ based.2 ((congrArg List.length coinsKept).trans (sendOwners sent sentReached))

omit primitive in
/-- A raw World-client receive whose World receive changes the owners only in place keeps the joint invariant. -/
theorem raw_inv {R : Type} (receive : StateT (World n) ProbComp R) (a : EA n mlSource KemSK P) (w : World n)
    (receiveOwners : ∀ r ∈ support (receive.run w), r.2.owners.length = w.owners.length) (prior : Inv created start (a, w)) :
    ∀ r ∈ support ((fun r => (r.1, (a, r.2))) <$> receive.run w), Inv created start r.2 := by
  intro r reached
  rw [support_map] at reached
  obtain ⟨inner, reached, rfl⟩ := reached
  have based := (inv_iff created start (a, w)).mp prior
  exact (inv_iff created start _).mpr ⟨based.1, based.2.1.trans (receiveOwners inner reached).symm, based.2.2⟩

/-- Every native query that bypasses the environment keeps the joint invariant (memo section 7 `inv_preserved`, bypass queries). -/
theorem bypass_inv (query : RegistrationNativeInterface.Spec.Domain)
    (bypass : ∀ command, query = .inr command → ¬ RegistrationNativeEntropyInterface.IsEnvironment command)
    (s : JointA n mlSource KemSK P) (prior : Inv created start s) :
    ∀ r ∈ support ((jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared wire route reserveFrame query).run s), Inv created start r.2 := by
  obtain ⟨a, w⟩ := s
  rcases query with coin | command
  · intro r reached
    rw [jointLow_coin, support_map] at reached
    obtain ⟨inner, reached, rfl⟩ := reached
    have kept := RegistrationNativeWorldOwnerFrame.coin_owners coin w inner reached
    have based := (inv_iff created start (a, w)).mp prior
    exact (inv_iff created start _).mpr ⟨based.1, based.2.1.trans (congrArg List.length kept).symm, based.2.2⟩
  · have notEnvironment := bypass command rfl
    cases command with
    | hash bytes =>
        intro r reached
        rw [jointLow_hash, support_map] at reached
        obtain ⟨inner, reached, rfl⟩ := reached
        have kept := RegistrationNativeWorldOwnerFrame.hash_owners bytes w inner reached
        have based := (inv_iff created start (a, w)).mp prior
        exact (inv_iff created start _).mpr ⟨based.1, based.2.1.trans (congrArg List.length kept).symm, based.2.2⟩
    | serverSend keyId bytes =>
        rw [jointLow_serverSend]
        exact gated_inv setup created start wire route reserveFrame _ a w
          (record_owners setup _ route (.inl (.inl (bytes, keyId))) w) prior
    | beaconSend owner bytes =>
        rw [jointLow_beaconSend]
        exact gated_inv setup created start wire route reserveFrame _ a w
          (record_owners setup _ route (.inr (owner, .inl bytes)) w) prior
    | serverRaw raw =>
        rw [jointLow_serverRaw]
        exact raw_inv created start _ a w (record_owners setup _ route (.inl (.inr raw)) w) prior
    | beaconRaw owner raw =>
        rw [jointLow_beaconRaw]
        exact raw_inv created start _ a w (record_owners setup _ route (.inr (owner, .inr raw)) w) prior
    | _ => exact False.elim (notEnvironment trivial)

/-- An environment low query keeps the base invariant: the World-external callback keeps the placeholder, and the annotation appends the captured current fields to the archive. -/
theorem annotated_base (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (environment : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow query)
    (s : JointA n mlSource KemSK P) (prior : BaseInv created start s) :
    ∀ r ∈ support ((jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation
      writer credential keyView failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared
      query)).run s), BaseInv created start r.2 := by
  obtain ⟨a, w⟩ := s
  intro r reached
  rw [jointAnnotated_run, support_map] at reached
  obtain ⟨inner, innerReached, rfl⟩ := reached
  obtain ⟨placed, -, fixed, started⟩ := prior
  have step := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_query_step (n := n) setup checks representation
    a.created selected prepared.pairs prepared.publicKey prepared.challenge RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (fun _ => pure (core.result.Result.Ok ())) writer credential keyView failure
    allocation reserveRegistration reservePeer erased helper (decide (a.entry.parsedAccepts = selectedAccept)) query environment
  refine ⟨step.placed (a.entry, w) placed inner innerReached, ?_, fixed, started⟩
  intro entry found
  simp only [disclose, List.toFinset_append, Finset.mem_union, List.mem_toFinset] at found ⊢
  exact Or.inl (Or.inr found)

/-- Every environment command of the World client keeps the base invariant (memo section 7 `inv_preserved`, the placement, coverage and fixed parts for environment commands). -/
theorem env_base (command : RegistrationNativeEntropyInterface.EnvQuery) (s : JointA n mlSource KemSK P) (prior : BaseInv created start s) :
    ∀ r ∈ support ((jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared wire route reserveFrame (.inr command.val)).run s), BaseInv created start r.2 := by
  rw [jointLow_env]
  exact preserves_allowed _ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow (BaseInv created start)
    (fun query s environment before => annotated_base setup checks representation created start writer credential keyView failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared query environment s before) _ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.env_record_free command) s prior

end Bypass

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.BaseInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.BaseInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.inv_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.inv_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.base_platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.base_platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coins_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coins_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverStep_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.serverStep_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconStep_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.beaconStep_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.record_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.gated_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.raw_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bypass_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bypass_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.env_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.env_base
