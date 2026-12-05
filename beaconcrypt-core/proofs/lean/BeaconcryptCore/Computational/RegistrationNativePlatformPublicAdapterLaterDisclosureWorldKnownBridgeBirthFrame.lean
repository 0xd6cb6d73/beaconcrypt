-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicationBundleKey
import BeaconcryptCore.Computational.RegistrationNativeKemPublicTarget
/-! Leaf frames of the bundle/birth alignment for the Bridge run invariant (A-FA-17 step V3, item R3).

The alignment `BirthAligned pairs keys owners` says that the early KEM pool rows `keys` carry, in order, the stored Beacon KEM public keys, and that every pool row below the length of the prepared family is the prepared pair at its index (the roster alignment of `LiveFsRootIndexServerAtomRosterFrame`, restated for the World client). This module shows, on bare support of the World leaves:
* source frontends of the Finish callback keep the ordered owner KEM public keys (`KemKeeps`, `kk_*`);
* the World Finish (`birth_ghost_finish`) and the World Accept (`birth_accept`) keep the pool rows and the ordered owner KEM public keys (`BirthKeep`): the Beacon agreement only decapsulates and the Server agreement only encapsulates;
* the World quiet callbacks other than Create and Bundle keep the whole provider and owner list (`birth_quiet`);
* Bundle keeps the provider and the owner KEM public keys and, on a successful reply, publishes the bytes of a packet whose attached PQ field carries the stored owner key (`birth_bundle_core`);
* Create keeps the alignment (`birth_create_core`): the prefix is World-only, the reserved pool creation appends the prepared pair at the old row count when there is one, and the new owner stores its public half. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)
open RegistrationNativeBeaconFrontend (Owner)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Generic preservation under restricted simulations -/

/-- A stateful simulation into oracle computations preserves a state predicate if every query the program can issue preserves it. -/
theorem birth_preserves {κ σ α ι' : Type} {spec : OracleSpec κ} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (allowed : κ → Prop) (inv : σ → Prop)
    (step : ∀ t s, allowed t → inv s → ∀ y ∈ support ((impl t).run s), inv y.2)
    (oa : OracleComp spec α) (scope : oa.AllQueriesSatisfy allowed) (s : σ) (hs : inv s) :
    ∀ y ∈ support ((simulateQ impl oa).run s), inv y.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      intro y hy
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      exact hs
  | query_bind t oa ih =>
      obtain ⟨first, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp scope
      intro y hy
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      exact ih x.1 (later x.1) x.2 (step t s first hs x hx) y hyx

/-! ## The alignment -/

section Aligned
variable {Q : Type}

/-- Every pool row below the length of the prepared family is the prepared pair at its index. -/
def BirthPrefix (pairs keys : List (PqxdhKemIndCca.MlKem768PublicKey × Q)) : Prop :=
  ∀ index pair, keys[index]? = some pair → index < pairs.length → pairs[index]? = some pair

/-- The KEM coordinates of a stored Beacon owner: its KEM public key and its KEM handle. -/
def ownerKem (owner : Owner mlSource) : PqxdhKemIndCca.MlKem768PublicKey × Nat := (owner.kemPublic, owner.kemHandle)

/-- Roster/pool alignment: the pool public keys are the stored Beacon KEM public keys in order, the pool rows agree with the prepared family where it has rows, and every stored owner's KEM handle is its index (A-FA-17 V3c-R5 extension). -/
def BirthAligned (pairs keys : List (PqxdhKemIndCca.MlKem768PublicKey × Q)) (owners : RegistrationNativeBeaconFrontend.State mlSource) :
    Prop :=
  keys.map Prod.fst = owners.map Owner.kemPublic ∧ BirthPrefix pairs keys ∧
    ∀ index (owner : Owner mlSource), owners[index]? = some owner → owner.kemHandle = index

theorem birth_aligned_empty (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Q)) :
    BirthAligned pairs ([] : List (PqxdhKemIndCca.MlKem768PublicKey × Q)) ([] : RegistrationNativeBeaconFrontend.State mlSource) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro index pair found
    simp only [List.getElem?_nil] at found
    cases found
  · intro index owner found
    simp only [List.getElem?_nil] at found
    cases found

/-- Keeping the pool rows and the ordered owner KEM coordinates keeps the alignment. -/
theorem birth_aligned_same (pairs keys keys' : List (PqxdhKemIndCca.MlKem768PublicKey × Q))
    (owners owners' : RegistrationNativeBeaconFrontend.State mlSource) (aligned : BirthAligned pairs keys owners)
    (sameKeys : keys' = keys) (sameOwners : owners'.map ownerKem = owners.map ownerKem) :
    BirthAligned pairs keys' owners' := by
  subst sameKeys
  have pub : owners'.map Owner.kemPublic = owners.map Owner.kemPublic := by
    have mapped := congrArg (List.map Prod.fst) sameOwners
    simpa only [List.map_map, Function.comp_def, ownerKem] using mapped
  refine ⟨aligned.1.trans pub.symm, aligned.2.1, fun index owner found => ?_⟩
  have mapped : (owners.map ownerKem)[index]? = some (ownerKem owner) := by
    rw [← sameOwners, List.getElem?_map, found, Option.map_some]
  rw [List.getElem?_map, Option.map_eq_some_iff] at mapped
  obtain ⟨old, oldAt, same⟩ := mapped
  have handle := congrArg Prod.snd same
  simp only [ownerKem] at handle
  rw [← handle]
  exact aligned.2.2 index old oldAt

/-- Appending one pool row and one owner with its public key keeps the alignment, provided the row is the prepared pair at the old row count whenever the prepared family has one there. -/
theorem birth_aligned_append (pairs keys : List (PqxdhKemIndCca.MlKem768PublicKey × Q)) (pair : PqxdhKemIndCca.MlKem768PublicKey × Q)
    (before : RegistrationNativeBeaconFrontend.State mlSource) (owner : Owner mlSource) (aligned : BirthAligned pairs keys before)
    (reserved : ∀ prepared, pairs[keys.length]? = some prepared → pair = prepared)
    (key : owner.kemPublic = pair.1) (handle : owner.kemHandle = keys.length) :
    BirthAligned pairs (keys ++ [pair]) (before ++ [owner]) := by
  have lengths : keys.length = before.length := by
    simpa only [List.length_map] using congrArg List.length aligned.1
  refine ⟨by rw [List.map_append, aligned.1, List.map_append, List.map_singleton, List.map_singleton, key], ?_, ?_⟩
  swap
  · intro index chosen found
    by_cases earlier : index < before.length
    · rw [List.getElem?_append_left earlier] at found
      exact aligned.2.2 index chosen found
    · have bound := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at bound
      have last : index = before.length := by omega
      subst index
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst chosen
      rw [handle, lengths]
  intro index chosen found within
  by_cases earlier : index < keys.length
  · rw [List.getElem?_append_left earlier] at found
    exact aligned.2.1 index chosen found within
  · have bound := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at bound
    have last : index = keys.length := by omega
    subst index
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst chosen
    obtain ⟨prepared, available⟩ : ∃ prepared, pairs[keys.length]? = some prepared :=
      ⟨pairs[keys.length], List.getElem?_eq_getElem within⟩
    rw [available, reserved prepared available]

/-- Under the alignment, an owner below the length of the prepared family stores the public half of the prepared pair at its index. -/
theorem birth_aligned_owner (pairs keys : List (PqxdhKemIndCca.MlKem768PublicKey × Q))
    (owners : RegistrationNativeBeaconFrontend.State mlSource) (aligned : BirthAligned pairs keys owners) (index : Nat)
    (owner : Owner mlSource) (found : owners[index]? = some owner) (within : index < pairs.length) :
    ∃ pair, pairs[index]? = some pair ∧ pair.1 = owner.kemPublic := by
  have mapped : (keys.map Prod.fst)[index]? = some owner.kemPublic := by
    rw [aligned.1, List.getElem?_map, found, Option.map_some]
  rw [List.getElem?_map, Option.map_eq_some_iff] at mapped
  obtain ⟨row, rowAt, same⟩ := mapped
  exact ⟨row, aligned.2.1 index row rowAt within, same⟩

end Aligned

/-! ## Source frontends keep the ordered owner KEM public keys -/

section Source
variable {Auxiliary α β ι : Type} {base : OracleSpec ι}

/-- A source frontend computation keeps the ordered stored owner KEM public keys on every reached outcome. -/
def KemKeeps (work : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary α) : Prop :=
  ∀ owners env, ∀ r ∈ support ((work.run owners).run env), r.1.2.map ownerKem = owners.map ownerKem

theorem kk_pure (value : α) : KemKeeps (pure value : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary α) := by
  intro owners env r reached
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  cases reached
  rfl

theorem kk_bind (work : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary α)
    (next : α → RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary β)
    (first : KemKeeps work) (rest : ∀ value, KemKeeps (next value)) : KemKeeps (work >>= next) := by
  intro owners env r reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact (rest middle.1.1 middle.1.2 middle.2 r continued).trans (first owners env middle called)

theorem kk_simulate {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary)) (kept : ∀ query, KemKeeps (impl query))
    (work : OracleComp spec α) : KemKeeps (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact kk_pure value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact kk_bind _ _ (kept query) ih

theorem kk_lift (work : StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)) α) :
    KemKeeps (StateT.lift work : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary α) := by
  intro owners env r reached
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at reached
  obtain ⟨inner, _called, rfl⟩ := reached
  rfl

theorem kk_effect (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    KemKeeps (RegistrationNativeBeaconFrontend.effect query : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary _) := by
  apply kk_lift

theorem kk_env (change : RegistrationWorldAgreementCompiler.EnvState Auxiliary → RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    KemKeeps (RegistrationNativeBeaconFrontend.updateEnv change : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary Unit) := by
  apply kk_lift

theorem kk_phase (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    KemKeeps (RegistrationNativeBeaconFrontend.updatePhase index phase : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary Unit) := by
  intro owners env r reached
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at reached
  cases reached
  cases found : owners[index]? with
  | none => rfl
  | some owner =>
    simp only [List.map_set]
    have below := (List.getElem?_eq_some_iff.mp found).1
    have same : (owners.map ownerKem)[index]? = some (ownerKem owner) := by
      simp only [List.getElem?_map, found, Option.map_some]
    exact (List.getElem?_eq_some_iff.mp same).2 ▸ List.set_getElem_self (by simpa only [List.length_map] using below)

theorem kk_abort (owner : Owner mlSource) :
    KemKeeps (RegistrationNativeBeaconFrontend.abort owner : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary Unit) := by
  unfold RegistrationNativeBeaconFrontend.abort
  exact kk_bind _ _ (kk_effect _) (fun _ => kk_pure _)

theorem kk_authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    KemKeeps (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup mlSource query) := by
  cases query with
  | hash request => exact kk_bind _ _ (kk_effect _) (fun _ => kk_pure _)
  | mldsa request | ed25519 request => exact kk_pure _

theorem kk_prepare (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    KemKeeps (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
      (n := n) (source := mlSource) (Auxiliary := Auxiliary) setup index pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
  exact kk_bind _ _ (kk_phase index _) (fun _ => kk_simulate _ (kk_authentication setup) _)

theorem kk_rejected (owner : Owner mlSource) (reply : α) :
    KemKeeps (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply :
      RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary α) :=
  kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)

/-- The pre-verification rejection write-back (c5ed42a8) only changes the selected owner's phase, so it keeps every KEM row. -/
theorem kk_restored (index : Nat) (owner : Owner mlSource) (reply : α) :
    KemKeeps (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply :
      RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary α) :=
  kk_bind _ _ (kk_phase index _) (fun _ => kk_pure _)

theorem kk_record_read (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    KemKeeps (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := Auxiliary) setup wire query) := by
  unfold RegistrationBeaconChargedNative.read RegistrationBeaconChargedNative.charge
  exact kk_bind _ _ (kk_env _) (fun _ => by apply kk_lift)

theorem kk_opening (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    KemKeeps (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
      (n := n) (mlSource := mlSource) setup wire agreed output) := by
  have opened : KemKeeps (simulateQ (RegistrationBeaconChargedSource.primitive
      (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := RegistrationServerRoleBackend.State) setup wire))
      (RegistrationBeaconSeed.program setup.source agreed output)) := by
    apply kk_simulate
    intro query
    rw [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose]
    exact kk_simulate _ (kk_record_read setup wire) _
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
  apply kk_bind _ _ (kk_env _)
  intro first
  dsimp only
  split
  · exact kk_bind _ _ (kk_env _) (fun _ => opened)
  · exact opened

theorem kk_install (index : Nat) (owner : Owner mlSource) (completed : registration.CompletedBeacon) :
    KemKeeps (RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index owner completed) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  let shell : PqxdhRecordLiftInterface.BeaconShell :=
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
  apply kk_bind _ _ (kk_effect (.inr (.installBeacon owner.worldOwner shell (.known completed.kernel))))
  intro installed
  split
  · exact kk_bind _ _ (kk_phase index _) (fun _ => kk_pure _)
  · exact kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)

theorem kk_settle (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    KemKeeps (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle (n := n) (KemSK := KemSK) index owner opened) := by
  cases opened with
  | fail error | div => exact kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)
  | ok result =>
    cases result with
    | Err error => exact kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)
    | Ok established => exact kk_install index owner established

theorem kk_entryAfter (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) :
    KemKeeps (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
      (n := n) (KemSK := KemSK) setup wire index owner ready output) := by
  cases ready with
  | fail error | div => exact kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)
  | ok value =>
    cases value with
    | none => cases output <;> exact kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)
    | some ready =>
      cases output with
      | none => exact kk_bind _ _ (kk_abort owner) (fun _ => kk_pure _)
      | some output => exact kk_bind _ _ (kk_opening setup wire _ output) (kk_settle index owner)

end Source

/-! ## Frames on the tail and the entry state -/

/-- Tail frame: early pool rows and ordered owner KEM public keys kept. -/
def TailBirth (t t' : Tail n mlSource KemSK P) : Prop :=
  t'.provider.1.keys = t.provider.1.keys ∧ t'.beacons.map ownerKem = t.beacons.map ownerKem

/-- Entry frame: early pool rows and ordered owner KEM public keys kept. -/
def BirthKeep (e e' : State n mlSource KemSK P) : Prop :=
  e'.provider.1.keys = e.provider.1.keys ∧ e'.beacons.map ownerKem = e.beacons.map ownerKem

theorem birthKeep_refl (e : State n mlSource KemSK P) : BirthKeep e e := ⟨rfl, rfl⟩

theorem birthKeep_trans (a b c : State n mlSource KemSK P) (first : BirthKeep a b) (second : BirthKeep b c) : BirthKeep a c :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

theorem birth_leave (e : State n mlSource KemSK P) (t : Tail n mlSource KemSK P) (kept : TailBirth (tail e) t) :
    BirthKeep e (leave tailLens e t) := ⟨kept.1, kept.2⟩

/-- The frame keeps the alignment. -/
theorem birthKeep_aligned (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (e e' : State n mlSource KemSK P)
    (kept : BirthKeep e e') (aligned : BirthAligned pairs e.provider.1.keys e.beacons) :
    BirthAligned pairs e'.provider.1.keys e'.beacons :=
  birth_aligned_same pairs _ _ _ _ aligned kept.1 kept.2

/-! ## Finish -/

section Finish
variable {ι : Type} {base : OracleSpec ι}

theorem birth_run_frontend {Value : Type} (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) (kept : KemKeeps work)
    (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot work
      quiet).run before)) : TailBirth before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend, StateT.run, support_map] at mem
  obtain ⟨r, called, rfl⟩ := mem
  have source := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_restrict_support _ (quiet _ _)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_support _ _ called)
  exact ⟨rfl, kept _ _ r source⟩

theorem birth_prepare_tail (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail (P := P) setup
      index packet).run before)) : TailBirth before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail, StateT.run_bind,
    StateT.run_get, pure_bind] at mem
  split at mem
  · simp only [StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    exact ⟨rfl, rfl⟩
  · split at mem
    · split at mem
      · simp only [StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        exact ⟨rfl, rfl⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        exact ⟨rfl, rfl⟩
      · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail, StateT.run_bind,
          mem_support_bind_iff] at mem
        obtain ⟨r, called, mem⟩ := mem
        have first := birth_run_frontend _ _ _ (by apply kk_prepare) _ r called
        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail at mem
        split at mem
        all_goals first
          | (simp only [StateT.run_pure, mem_support_pure_iff] at mem
             subst mem
             exact first)
          | (simp only [StateT.run_map, support_map] at mem
             obtain ⟨z, called, rfl⟩ := mem
             have second := birth_run_frontend _ _ _ (by apply kk_rejected) _ z called
             exact ⟨second.1.trans first.1, second.2.trans first.2⟩)
          | (simp only [StateT.run_map, support_map] at mem
             obtain ⟨z, called, rfl⟩ := mem
             have second := birth_run_frontend _ _ _ (by apply kk_restored) _ z called
             exact ⟨second.1.trans first.1, second.2.trans first.2⟩)
    all_goals
      simp only [StateT.run_pure, mem_support_pure_iff] at mem
      subst mem
      exact ⟨rfl, rfl⟩

/-- The Beacon agreement on the tail keeps the pool rows (it only decapsulates) and the owners. -/
theorem birth_beacon_agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (t : Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected
      pairs publicKey challenge exposed owner oneTime query).run t)) : TailBirth t r.2 := by
  change r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup
    selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run
      { t with world := { t.world with requests := t.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }) at hr
  rcases query with ⟨request, current⟩
  cases request
  case decapsulate ciphertext =>
    cases ciphertext with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at hr
      subst hr
      exact ⟨rfl, rfl⟩
    | some ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_map, simulateQ_spec_query,
        StateT.run_map, support_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at hq
      have inner := count_coins_support _ q hq
      rw [support_map] at inner
      obtain ⟨w, hw, rfl⟩ := inner
      exact ⟨RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem selected pairs publicKey challenge
        _ (by simp [RegistrationNativeSecretWordKemEarlyKeys.Creates]) _ w hw, rfl⟩
  case encapsulate key =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl⟩
  case root request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_pure,
      mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl⟩
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_lift,
      mem_support_bind_iff, mem_support_pure_iff] at hr
    obtain ⟨w, -, rfl⟩ := hr
    exact ⟨rfl, rfl⟩

/-- The decorated World Finish keeps the early pool rows and the ordered owner KEM public keys. -/
theorem birth_ghost_finish (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostFinish setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
        challenge exposed) setup wire index packet).run s), BirthKeep s.1 y.2.1 := by
  refine simulateQ_run_preserves_inv_of_query _ (fun s' => BirthKeep s.1 s'.1) ?_ _ s (birthKeep_refl s.1)
  intro query s' held z hz
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s' z hz
  refine birthKeep_trans _ _ _ held ?_
  rcases query with ⟨⟩ | ⟨owner, oneTime, query | ready⟩
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, StateT.run,
      support_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact birth_leave _ _ (birth_prepare_tail setup index packet _ q hq)
  · rcases query with selected' | query
    · rcases world_receive_shape setup.source setup.hmac selected' s'.1 r hr with refused | ⟨output, received⟩
      · subst refused
        exact birthKeep_refl _
      · subst received
        exact birthKeep_refl _
    · change r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
          challenge exposed owner oneTime) query).run s'.1) at hr
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      exact birth_leave _ _ (birth_beacon_agreement setup selected pairs publicKey challenge exposed owner oneTime query _ q hq)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, StateT.run,
      support_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact birth_leave _ _ (birth_run_frontend _ _ _ (by apply kk_entryAfter) _ q hq)

end Finish

/-! ## Accept -/

section Accept
variable {ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- The tail Server agreement keeps the pool rows (it only encapsulates) and the owners. -/
theorem birth_agreement_tail (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (t : Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks
      representation seed selected pairs publicKey challenge exposed query).run t)) : TailBirth t r.2 := by
  have beacons := (tail_quiet setup checks representation seed selected pairs publicKey challenge exposed query t r hr).2.1
  refine ⟨?_, by rw [beacons]⟩
  by_cases encap : ∃ key, query.1 = .encapsulate key
  · obtain ⟨key, same⟩ := encap
    rcases query with ⟨request, current⟩
    simp only at same
    subst same
    rw [agreement_tail_run] at hr
    cases key with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at hr
      subst hr
      rfl
    | some key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at hr
      split_ifs at hr with checked
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate, simulateQ_map,
          simulateQ_spec_query, StateT.run_map, support_map] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        cases exposed
        · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, Bool.false_eq_true,
            ite_false, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hq
          obtain ⟨w, -, rfl⟩ := hq
          rfl
        · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, ite_true,
            StateT.run, support_map] at hq
          obtain ⟨w, hw, rfl⟩ := hq
          exact RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem selected pairs publicKey challenge
            _ (by simp [RegistrationNativeSecretWordKemEarlyKeys.Creates]) _ w hw
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hr
        subst hr
        rfl
  · rw [tail_other_provider setup checks representation seed selected pairs publicKey challenge exposed query
      (fun key same => encap ⟨key, same⟩) t r hr]

/-- The World Accept callback keeps the early pool rows and the ordered owner KEM public keys. -/
theorem birth_accept (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (exposed : Bool) (packet : registration.InitPacket) (s : State n mlSource KemSK P) :
    ∀ y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept source hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n) (mlSource := mlSource)
        (P := P) setup checks representation seed selected pairs publicKey challenge exposed) crypto verify
      reserveRegistration packet).run s), BirthKeep s y.2 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
  refine simulateQ_run_preserves_inv_of_query _ (fun s' => BirthKeep s s') ?_ _ s (birthKeep_refl s)
  intro query s' held z hz
  refine birthKeep_trans _ _ _ held ?_
  rcases query with (query | ready) | request
  · rcases query with selected' | query
    · rcases world_receive_shape source hmac selected' s' z hz with refused | ⟨output, received⟩
      · subst refused
        exact birthKeep_refl _
      · subst received
        exact birthKeep_refl _
    · change z ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer (n := n) (mlSource := mlSource)
          (P := P) setup checks representation seed selected pairs publicKey challenge exposed) query).run s') at hz
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      exact birth_leave _ _ (birth_agreement_tail setup checks representation seed selected pairs publicKey challenge exposed
        query _ r (count_coins_support _ r hr))
  · change z ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run s')) at hz
    obtain ⟨-, beacons, provider, -, -⟩ := retained_sessions ready s' z (count_coins_support _ z hz)
    exact ⟨by rw [provider], by rw [beacons]⟩
  · by_cases tick : request = .tick
    · subst tick
      change z ∈ support (pure ((), { s' with parsedAccepts := s'.parsedAccepts + 1 }) : OracleComp _ _) at hz
      rw [mem_support_pure_iff] at hz
      subst hz
      exact birthKeep_refl _
    · obtain ⟨-, -, beacons, provider⟩ := side_keep crypto verify reserveRegistration request tick s' z hz
      exact ⟨by rw [provider], by rw [beacons]⟩

end Accept

/-! ## Bundle publication under a generic leaf interpreter -/

section Publication
variable {Aux Pl κ ι : Type} {spec' : OracleSpec κ} {base : OracleSpec ι}
local notation "pureEncode" => (fun view => core.option.Option.Some (RegistrationNativeSourceWriterReadback.initVector view))

private theorem birth_publication (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Pl (OracleComp spec')))
    (encode : registration.InitView → RegistrationNativePlatformGenericBundle.M mlSource Aux (StateT Pl (OracleComp spec'))
      (RustM (core.option.Option (alloc.vec.Vec U8))))
    (encoding : ∀ view bytes, RegistrationNativePlatformPublicationSupport.Possible (encode view) (.ok (.Some bytes)) →
      pureEncode view = .Some bytes)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : registration.PublishedBeaconInit (alloc.vec.Vec U8))
    (possible : RegistrationNativePlatformPublicationSupport.Possible (RegistrationNativePlatformBeaconPublication.begin
      (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (RegistrationNativeBeaconFrontend.outgoing setup mlSource index owner query))
      encode ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
      (.ok (.Ok published))) :
    ∃ packet, RegistrationNativeWire.readInit RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  have receipt := RegistrationNativePlatformPublicationSupport.begin_key
    (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
      (RegistrationNativeBeaconFrontend.outgoing setup mlSource index owner query))
    encode pureEncode encoding ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published possible
  have retained : RegistrationNativeKemPublication.PublishedKey pureEncode owner.kemPublic published := by
    simpa only [RegistrationNativeBeaconFrontend.inputs, RegistrationNativeBeaconPublication.pq_key] using receipt
  obtain ⟨view, written, payload⟩ := retained
  have bytesEq := Option.some.inj written
  refine ⟨RegistrationNativeWire.initPacket view, ?_, payload⟩
  rw [← bytesEq]
  exact RegistrationNativePlatformPublicationConcrete.decoded view

private theorem birth_publication_reply
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Pl (OracleComp spec')))
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))) (bytes : alloc.vec.Vec U8)
    (possible : RegistrationNativePlatformPublicationSupport.Possible (match reply with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok finished) => do
          RegistrationNativePlatformGenericBundle.liftLegacy trusted
            (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
          let _ ← RegistrationNativePlatformGenericBundle.liftLegacy trusted
            (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
          pure (.ok (some finished.encoded)) : RegistrationNativePlatformGenericBundle.M mlSource Aux
            (StateT Pl (OracleComp spec')) (RustM (Option (alloc.vec.Vec U8))))
      (.ok (some bytes))) :
    ∃ finished, reply = .ok (.Ok finished) ∧ finished.encoded = bytes := by
  obtain ⟨owners, env, previous, result, supported, returned⟩ := possible
  cases reply with
  | fail error | div =>
    simp only [StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    cases returned
  | ok selected => cases selected with
    | Err error =>
      simp only [StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      cases returned
    | Ok finished =>
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
      obtain ⟨phase, _changed, advanced, _marked, literal⟩ := supported
      obtain rfl := eq_of_mem_support_pure _ literal
      exact ⟨finished, rfl, Option.some.inj (RustM.ok.inj returned)⟩

/-- A successful dynamic bundle under any leaf interpreter whose encoder returns the concrete source vector decodes to its captured owner's original PQ payload. -/
private theorem birth_bundle_key (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Pl (OracleComp spec')))
    (encode : registration.InitView → RegistrationNativePlatformGenericBundle.M mlSource Aux (StateT Pl (OracleComp spec'))
      (RustM (core.option.Option (alloc.vec.Vec U8))))
    (encoding : ∀ view bytes, RegistrationNativePlatformPublicationSupport.Possible (encode view) (.ok (.Some bytes)) →
      pureEncode view = .Some bytes)
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (env : RegistrationWorldAgreementCompiler.EnvState Aux) (previous : Pl)
    (result : ((RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State mlSource) ×
      RegistrationWorldAgreementCompiler.EnvState Aux) × Pl)
    (bytes : alloc.vec.Vec U8) (returned : result.1.1.1 = .ok (some bytes))
    (supported : result ∈ support ((((RegistrationNativePlatformGenericBundle.bundle trusted setup mlSource encode index).run
      owners).run env).run previous)) :
    ∃ owner packet, owners[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativePlatformConcreteSource.wire (TranscriptAuthParts.absSlice bytes) = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  simp only [RegistrationNativePlatformGenericBundle.bundle, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    cases returned
  | some owner =>
    simp only [found] at supported
    cases phase : owner.phase with
    | initSent _ _ | established _ | aborted _ =>
      simp only [phase, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      cases returned
    | fresh =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨sampled, _sampledCall, published, called, continued⟩ := supported
      obtain ⟨finished, replyEq, encoded⟩ := birth_publication_reply trusted index owner sampled.1.1.1 published.1.1.1 bytes
        ⟨published.1.1.2, published.1.2, published.2, result, (by
          cases valueEq : published.1.1.1 with
          | fail error => simpa only [valueEq] using continued
          | div => simpa only [valueEq] using continued
          | ok outcome => cases outcome <;> simpa only [valueEq] using continued), returned⟩
      obtain ⟨packet, decoded, key⟩ := birth_publication setup trusted encode encoding index owner sampled.1.1.1 finished
        ⟨sampled.1.1.2, sampled.1.2, sampled.2, published, called, replyEq⟩
      exact ⟨owner, packet, rfl, encoded ▸ decoded, key⟩
    | freshWithCoins oneTime =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨published, called, continued⟩ := supported
      obtain ⟨finished, replyEq, encoded⟩ := birth_publication_reply trusted index owner oneTime published.1.1.1 bytes
        ⟨published.1.1.2, published.1.2, published.2, result, (by
          cases valueEq : published.1.1.1 with
          | fail error => simpa only [valueEq] using continued
          | div => simpa only [valueEq] using continued
          | ok outcome => cases outcome <;> simpa only [valueEq] using continued), returned⟩
      obtain ⟨packet, decoded, key⟩ := birth_publication setup trusted encode encoding index owner oneTime finished
        ⟨owners, env, previous, published, called, replyEq⟩
      exact ⟨owner, packet, rfl, encoded ▸ decoded, key⟩

end Publication

/-! ## Quiet callbacks -/

section Quiet
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- A World-only trusted leaf keeps the quiet coordinates. -/
theorem birth_trusted_world (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld query) (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((trustedCore setup checks representation created selected pairs publicKey challenge query).run before)) :
    y.2 = before := by
  rcases query with query | query
  · simp only [trustedCore, worldCore] at mem
    exact lift_state _ _ _ mem
  · exact absurd allowed (by simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld])

/-- A bundle leaf allowed by the literal bundle certificate (World effect or platform writer) keeps provider and owners. -/
theorem birth_bundle_allowed (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed query) (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((bundleCore setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    y.2.provider = before.provider ∧ y.2.beacons = before.beacons := by
  rcases query with (query | query) | query
  · simp only [bundleCore, trustedCore, worldCore] at mem
    rw [lift_state _ _ _ mem]
    exact ⟨rfl, rfl⟩
  · exact absurd allowed (by simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed])
  · simp only [bundleCore, writerCore, StateT.run, support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact ⟨rfl, rfl⟩

/-- The writer leaf on the quiet coordinates returns the replies of the platform writer. -/
theorem birth_writer_support {α : Type} (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp (AdapterRegistrationWriterRequestMonad.Spec E) α) (c : Core n mlSource KemSK P) (y)
    (hy : y ∈ support ((simulateQ (fun query => writerCore (n := n) (mlSource := mlSource) (KemSK := KemSK) writer query)
      work).run c)) :
    ∃ z ∈ support ((simulateQ writer work).run c.platform), y.1 = z.1 := by
  induction work using OracleComp.inductionOn generalizing c with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨(value, c.platform), by simp, rfl⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨middle, called, rest⟩ := hy
    simp only [writerCore, StateT.run, support_map] at called
    obtain ⟨inner, innerCalled, rfl⟩ := called
    obtain ⟨z, hz, value⟩ := ih inner.1 _ rest
    refine ⟨z, ?_, value⟩
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
    exact ⟨inner, count_coins_support _ inner innerCalled, hz⟩

/-- The concrete source writer under the quiet writer leaf encodes every Init view as the concrete source vector. -/
theorem birth_encoding {Aux : Type} (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (view : registration.InitView) (bytes : alloc.vec.Vec U8)
    (possible : RegistrationNativePlatformPublicationSupport.Possible
      (RegistrationNativePlatformGenericBundle.encoderWith (source := mlSource) (Auxiliary := Aux)
        (fun query => bundleCore (n := n) (mlSource := mlSource) setup checks representation created selected pairs publicKey
          challenge (RegistrationNativePlatformConcreteSource.writer reserve) (.inr query)) view)
      (.ok (.Some bytes))) :
    core.option.Option.Some (RegistrationNativeSourceWriterReadback.initVector view) = .Some bytes := by
  obtain ⟨owners, env, c, result, supported, returned⟩ := possible
  simp only [RegistrationNativePlatformGenericBundle.encoderWith, StateT.run_lift, StateT.run_map,
    bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  obtain ⟨z, hz, value⟩ := birth_writer_support (RegistrationNativePlatformConcreteSource.writer reserve) _ c actual called
  have eq := RegistrationNativePlatformPublicationConcrete.source_writer reserve view c.platform z hz bytes
    (value.symm.trans ((congrArg (fun output => output.1.1.1) same).trans returned))
  exact congrArg core.option.Option.Some eq.symm

/-- The World Bundle core callback keeps the provider and the ordered owner KEM public keys; a successful reply is the bytes of a packet whose attached PQ field carries the stored owner key. -/
theorem birth_bundle_core (reserve : Usize → StateT P ProbComp (core.result.Result Unit E)) (index : Nat)
    (c : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((coreQuiet setup checks representation created selected pairs publicKey challenge
      (RegistrationNativePlatformConcreteSource.writer reserve) (.inl (.inr (.bundle index))) trivial).run c)) :
    y.2.provider = c.provider ∧ y.2.beacons.map ownerKem = c.beacons.map ownerKem ∧
      ∀ bytes, y.1 = some bytes → ∃ owner packet, c.beacons[index]? = some owner ∧
        RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet ∧
        RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  simp only [coreQuiet] at mem
  rw [StateT.run_map, support_map] at mem
  obtain ⟨z, inner, rfl⟩ := mem
  simp only [coreBlock, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at inner
  obtain ⟨r, called, rfl⟩ := inner
  refine ⟨?_, ?_, ?_⟩
  · exact birth_preserves _ (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed (n := n) (E := E) (KemSK := KemSK))
      (fun c' => c'.provider = c.provider)
      (fun t s allowed inv w hw => (birth_bundle_allowed setup checks representation created selected pairs publicKey challenge
        _ t allowed s w hw).1.trans inv) _
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe setup index c.beacons _) c rfl r called
  · have kept := RegistrationNativePlatformBundleMetadata.program setup mlSource index c.beacons _ r.1
      (bare_of_run _ _ _ r called)
    have mapped := congrArg (List.map ownerKem) kept
    simp only [List.map_map, Function.comp_def, RegistrationNativeOwnerFields.metadata, ownerKem] at mapped
    exact mapped
  · intro bytes reply
    have evaluated : r ∈ support ((((RegistrationNativePlatformGenericBundle.evaluate
        (bundleCore setup checks representation created selected pairs publicKey challenge
          (RegistrationNativePlatformConcreteSource.writer reserve))
        (RegistrationNativePlatformGenericBundle.program E setup mlSource index)).run c.beacons).run
          (RegistrationWorldAgreementCompiler.erase c.world)).run c) := called
    rw [RegistrationNativePlatformGenericBundle.program_evaluate] at evaluated
    rcases r with ⟨⟨⟨result, owners'⟩, env'⟩, c'⟩
    cases result with
    | fail error => simp [RegistrationNativeRawAdapter.resultOption, bind_tc_fail] at reply
    | div => simp [RegistrationNativeRawAdapter.resultOption, bind_tc_div] at reply
    | ok optional =>
      cases optional with
      | none => simp [RegistrationNativeRawAdapter.resultOption, bind_tc_ok] at reply
      | some vector =>
        have reply' : (some (TranscriptAuthParts.absSlice vector) : Option Pqxdh.Bytes) = some bytes := by
          simpa only [RegistrationNativeRawAdapter.resultOption, bind_tc_ok, Option.map_some] using reply
        have bytesEq : TranscriptAuthParts.absSlice vector = bytes := Option.some.inj reply'
        obtain ⟨owner, packet, found, decoded, key⟩ := birth_bundle_key setup _ _
          (birth_encoding setup checks representation created selected pairs publicKey challenge reserve)
          index c.beacons _ c _ vector rfl evaluated
        exact ⟨owner, packet, found, bytesEq ▸ decoded, key⟩

/-- Beacon creation under the trusted leaf keeps the alignment. -/
theorem birth_create_block (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (c : Core n mlSource KemSK P) (z)
    (inner : z ∈ support ((coreBlock (trustedCore setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id).run c))
    (held : BirthAligned pairs c.provider.1.keys c.beacons) : BirthAligned pairs z.2.provider.1.keys z.2.beacons := by
  simp only [coreBlock, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at inner
  obtain ⟨r, called, rfl⟩ := inner
  change BirthAligned pairs r.2.provider.1.keys r.1.1.2
  change r ∈ support ((simulateQ (trustedCore setup checks representation created selected pairs publicKey challenge)
    (((RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId).run c.beacons).run
      (RegistrationWorldAgreementCompiler.erase c.world))).run c) at called
  rw [RegistrationNativeBeaconBirth.create_program, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨earlier, prefixReached, continued⟩ := called
  have prefixOwners : earlier.1.1.2 = c.beacons :=
    RegistrationNativeKemBirthOwners.prepare_owners edPin mlPin keyId c.beacons _ earlier.1 (bare_of_run _ _ _ earlier prefixReached)
  have prefixProvider : earlier.2.provider = c.provider :=
    birth_preserves _ RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (fun c' => c'.provider = c.provider)
      (fun t s allowed inv w hw => by
        rw [birth_trusted_world setup checks representation created selected pairs publicKey challenge t allowed s w hw]
        exact inv) _
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.prepare_world edPin mlPin keyId c.beacons _) c rfl
      earlier prefixReached
  rcases earlier with ⟨⟨⟨action, leading⟩, leadingEnv⟩, middle⟩
  simp only at prefixOwners prefixProvider
  subst leading
  have kept : BirthAligned pairs middle.provider.1.keys c.beacons :=
    birth_aligned_same pairs _ _ _ _ held (by rw [prefixProvider]) rfl
  cases action with
  | fail error =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    subst continued
    exact kept
  | div =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    subst continued
    exact kept
  | ok chosen =>
    cases chosen with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
      subst continued
      exact kept
    | some prepared =>
      change r ∈ support ((simulateQ (trustedCore setup checks representation created selected pairs publicKey challenge)
        (((RegistrationNativeBeaconFrontend.appendBorn setup mlSource edPin keyId prepared.pin prepared.identity
          prepared.prekey).run c.beacons).run leadingEnv)).run middle) at continued
      rw [RegistrationNativeBeaconBirth.append_program] at continued
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at continued
      obtain ⟨⟨born, between⟩, generated, ⟨worldOwner, after⟩, allocated, rfl⟩ := continued
      simp only [trustedCore, liftLocal, StateT.run] at generated
      have bornSource := count_coins_support _ _ generated
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore, StateT.run,
        support_map] at bornSource
      obtain ⟨w, hw, same⟩ := bornSource
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have afterEq : after = { middle with provider := w.2 } := birth_trusted_world setup checks representation created
        selected pairs publicKey challenge (.inl (.inr (.appendOwner keyId edPin .fresh))) trivial _ (worldOwner, after) allocated
      subst afterEq
      change w ∈ support ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl .create))).run middle.provider) at hw
      obtain ⟨pair, reply, keys, -⟩ := RegistrationNativeSecretWordKemEarlyBirth.create_step setup.baseImpl setup.kem selected pairs
        publicKey challenge middle.provider w hw
      have reserved : ∀ p, pairs[middle.provider.1.keys.length]? = some p → pair = p := by
        intro p available
        rw [RegistrationNativeSecretWordKemEarlyKeys.create_reserved setup.baseImpl setup.kem selected pairs publicKey challenge
          middle.provider p available, mem_support_pure_iff] at hw
        subst hw
        have rows : middle.provider.1.keys ++ [pair] = middle.provider.1.keys ++ [p] := keys.symm
        simpa using rows
      have born2 : (RegistrationNativeBeaconBirth.owner setup mlSource prepared.pin prepared.identity prepared.prekey w.1
          worldOwner).kemPublic = pair.1 := by
        change w.1.2 = pair.1
        rw [reply]
      have bornHandle : (RegistrationNativeBeaconBirth.owner setup mlSource prepared.pin prepared.identity prepared.prekey w.1
          worldOwner).kemHandle = middle.provider.1.keys.length := by
        change w.1.1 = _
        rw [reply]
      show BirthAligned pairs w.2.1.keys (c.beacons ++ [RegistrationNativeBeaconBirth.owner setup mlSource prepared.pin
        prepared.identity prepared.prekey w.1 worldOwner])
      rw [keys]
      exact birth_aligned_append pairs _ pair _ _ kept reserved born2 bornHandle

/-- The World Create core callback keeps the alignment, including malformed-pin refusals. -/
theorem birth_create_core (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (edPin mlPin : Slice U8) (keyId : U64) (c : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((coreQuiet setup checks representation created selected pairs publicKey challenge writer
      (.inl (.inr (.create edPin mlPin keyId))) trivial).run c))
    (held : BirthAligned pairs c.provider.1.keys c.beacons) : BirthAligned pairs y.2.provider.1.keys y.2.beacons := by
  simp only [coreQuiet] at mem
  split at mem
  · rw [StateT.run_map, support_map] at mem
    obtain ⟨z, inner, rfl⟩ := mem
    exact birth_create_block setup checks representation created selected pairs publicKey challenge _ _ keyId c z inner held
  · rw [StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    exact held

/-- Every World quiet callback other than Create and Bundle keeps the provider and the owners. -/
theorem birth_quiet (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (notCreate : ∀ edPin mlPin keyId, query ≠ .inl (.inr (.create edPin mlPin keyId)))
    (notBundle : ∀ owner, query ≠ .inl (.inr (.bundle owner))) (before : State n mlSource KemSK P) (y)
    (mem : y ∈ support ((quiet setup checks representation created selected pairs publicKey challenge writer query
      rootFree).run before)) : BirthKeep before y.2 := by
  simp only [quiet, entryZoom_run, support_map] at mem
  obtain ⟨c, called, rfl⟩ := mem
  suffices kept : c.2.provider = (entryCore before).provider ∧ c.2.beacons = (entryCore before).beacons from
    ⟨congrArg (fun p => p.1.keys) kept.1, congrArg (List.map ownerKem) kept.2⟩
  rcases query with (coin | command) | oversized
  · simp only [coreQuiet, worldCore] at called
    rw [lift_state _ _ c called]
    exact ⟨rfl, rfl⟩
  · cases command
    case create edPin mlPin keyId => exact absurd rfl (notCreate edPin mlPin keyId)
    case bundle owner => exact absurd rfl (notBundle owner)
    case accept | build | finish => exact False.elim rootFree
    case hash bytes =>
      simp only [coreQuiet, worldCore] at called
      rw [lift_state _ _ c called]
      exact ⟨rfl, rfl⟩
    all_goals
      simp only [coreQuiet, StateT.run_pure, mem_support_pure_iff] at called
      subst called
      exact ⟨rfl, rfl⟩
  · cases oversized
    all_goals
      simp only [coreQuiet, StateT.run_pure, mem_support_pure_iff] at called
      subst called
      exact ⟨rfl, rfl⟩

end Quiet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthPrefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_aligned_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.KemKeeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.KemKeeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_abort' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_abort

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_rejected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_record_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_record_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_settle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_settle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_entryAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kk_entryAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TailBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TailBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthKeep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BirthKeep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birthKeep_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birthKeep_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birthKeep_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birthKeep_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_leave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_leave

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birthKeep_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birthKeep_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_run_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_run_frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_prepare_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_prepare_tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_beacon_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_beacon_agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_ghost_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_ghost_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_agreement_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_agreement_tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_trusted_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_trusted_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundle_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundle_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_writer_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_writer_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_encoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_encoding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundle_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundle_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_create_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_create_block

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_create_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_create_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_quiet
