-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeFront
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersBirth
/-! Owner-phase rank of the decorated known client (A-FA-17 step V3, item R4 = fact F2, leaf level).

The phase rank is `fresh`/`freshWithCoins` = 0, `initSent` = 1, `aborted`/`established` = 2. `RankUp b b'` says that every owner of `b` is still present in `b'` with a rank that did not decrease; in particular the terminal phases `aborted`/`established` are never left (`ownerFinal_up`). Leaf facts:
- source frontend programs (`FrontSame`: phases unchanged; `FrontUp`: ranks do not decrease): Beacon creation appends (`create_up`), Init bundle moves only a rank-0 owner to `initSent` (`bundle_up`), the Finish prefix sets its owner to `aborted` before authentication (`prefix_up`), rejection and abort keep phases (`rejected_support`), the post sets at most `established` (`entry_after_up`) and returns no bytes without a completed reference (`entry_after_value`);
- World leaves: every quiet callback (`quiet_up`), the Finish prefix callback (`prepare_owner`: a ready-reaching `authenticated` result needs `initSent` at the start and leaves the owner terminal), the post (`post_owner`) and the Beacon agreement (`agreement_beacons`);
- the decorated Finish (`ghost_finish_owner`): ranks do not decrease, and either the log is unchanged and no bytes are returned, or the owner was `initSent` at the start, is terminal at the end, and the log gained exactly the ready-query install `⟨.owner index, ready.reference, slotOf true mid ready.reference⟩`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeBeaconFrontend (Owner Phase Trusted)

variable {mlSource : RegistrationNativeMldsa.Source}

/-! ## Phase rank -/

/-- Lifecycle rank of a Beacon owner phase. -/
def phaseRank : Phase → Nat
  | .fresh => 0
  | .freshWithCoins _ => 0
  | .initSent _ _ => 1
  | .established _ => 2
  | .aborted _ => 2

theorem phaseRank_le (phase : Phase) : phaseRank phase ≤ 2 := by
  cases phase <;> simp [phaseRank]

/-- Every owner of `b` is present in `b'` at the same index with a rank that did not decrease. -/
def RankUp (b b' : List (Owner mlSource)) : Prop :=
  ∀ (i : Nat) (owner : Owner mlSource), b[i]? = some owner →
    ∃ owner' : Owner mlSource, b'[i]? = some owner' ∧ phaseRank owner.phase ≤ phaseRank owner'.phase

theorem rankUp_refl (b : List (Owner mlSource)) : RankUp b b := fun _ owner found => ⟨owner, found, le_rfl⟩

theorem rankUp_trans (a b c : List (Owner mlSource)) (first : RankUp a b) (second : RankUp b c) : RankUp a c := by
  intro i owner found
  obtain ⟨middle, found', le₁⟩ := first i owner found
  obtain ⟨last, found'', le₂⟩ := second i middle found'
  exact ⟨last, found'', le₁.trans le₂⟩

theorem rankUp_append (b l : List (Owner mlSource)) : RankUp b (b ++ l) := by
  intro i owner found
  refine ⟨owner, ?_, le_rfl⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

theorem rankUp_set (b : List (Owner mlSource)) (index : Nat) (current : Owner mlSource) (found : b[index]? = some current)
    (phase : Phase) (le : phaseRank current.phase ≤ phaseRank phase) : RankUp b (b.set index { current with phase }) := by
  intro i owner found'
  by_cases same : index = i
  · subst same
    have same : owner = current := Option.some.inj (found'.symm.trans found)
    rw [same]
    exact ⟨{ current with phase }, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, le⟩
  · refine ⟨owner, ?_, le_rfl⟩
    rw [List.getElem?_set_ne same]
    exact found'

/-- Writing back the original phase of the owner at `index` (the pre-verification rejection of c5ed42a8) after any rank-increasing step leaves every original rank bounded. -/
theorem rankUp_restore (b r : List (Owner mlSource)) (index : Nat) (owner : Owner mlSource) (found : b[index]? = some owner)
    (up : RankUp b r) :
    RankUp b (match r[index]? with
      | none => r
      | some c => r.set index { c with phase := owner.phase }) := by
  intro i o present
  obtain ⟨o', reached, le⟩ := up i o present
  cases hc : r[index]? with
  | none => exact ⟨o', reached, le⟩
  | some c =>
    by_cases same : index = i
    · subst same
      have equal : o = owner := Option.some.inj (present.symm.trans found)
      refine ⟨{ c with phase := owner.phase }, ?_, ?_⟩
      · show (r.set index { c with phase := owner.phase })[index]? = some { c with phase := owner.phase }
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hc).1
      · simp only [equal, le_refl]
    · refine ⟨o', ?_, le⟩
      show (r.set index { c with phase := owner.phase })[i]? = some o'
      rw [List.getElem?_set_ne same]
      exact reached

/-- Phases unchanged (owner list length included). -/
def PhaseSame (b b' : List (Owner mlSource)) : Prop := b'.map (·.phase) = b.map (·.phase)

theorem phaseSame_refl (b : List (Owner mlSource)) : PhaseSame b b := rfl

theorem phaseSame_trans (a b c : List (Owner mlSource)) (first : PhaseSame a b) (second : PhaseSame b c) : PhaseSame a c :=
  second.trans first

theorem phaseSame_get (b b' : List (Owner mlSource)) (same : PhaseSame b b') (i : Nat) (owner : Owner mlSource)
    (found : b[i]? = some owner) : ∃ owner', b'[i]? = some owner' ∧ owner'.phase = owner.phase := by
  have lookup := congrArg (fun l : List Phase => l[i]?) same
  simp only [List.getElem?_map, found, Option.map_some] at lookup
  cases found' : b'[i]? with
  | none => simp [found'] at lookup
  | some owner' =>
    simp only [found', Option.map_some, Option.some.injEq] at lookup
    exact ⟨owner', rfl, lookup⟩

theorem phaseSame_up (b b' : List (Owner mlSource)) (same : PhaseSame b b') : RankUp b b' := by
  intro i owner found
  obtain ⟨owner', found', phase⟩ := phaseSame_get b b' same i owner found
  exact ⟨owner', found', le_of_eq (congrArg phaseRank phase.symm)⟩

/-- The owner at `index` exists and is terminal (`aborted` or `established`). -/
def OwnerFinal (b : List (Owner mlSource)) (index : Nat) : Prop :=
  ∃ owner, b[index]? = some owner ∧ 2 ≤ phaseRank owner.phase

/-- The owner at `index` exists and is in phase `initSent`. -/
def OwnerStarted (b : List (Owner mlSource)) (index : Nat) : Prop :=
  ∃ owner, b[index]? = some owner ∧ phaseRank owner.phase = 1

/-- Terminal phases are never left. -/
theorem ownerFinal_up (b b' : List (Owner mlSource)) (index : Nat) (up : RankUp b b') (final : OwnerFinal b index) :
    OwnerFinal b' index := by
  obtain ⟨owner, found, two⟩ := final
  obtain ⟨owner', found', le⟩ := up index owner found
  exact ⟨owner', found', two.trans le⟩

theorem ownerStarted_final (b : List (Owner mlSource)) (index : Nat) (started : OwnerStarted b index)
    (final : OwnerFinal b index) : False := by
  obtain ⟨owner, found, one⟩ := started
  obtain ⟨owner', found', two⟩ := final
  rw [found] at found'
  cases found'
  omega

/-! ## Source frontend programs -/

section Front
variable {κ σ α β : Type} {spec : OracleSpec κ}

/-- A source frontend computation keeps every owner phase. -/
def FrontSame (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) : Prop :=
  ∀ owners env, ∀ r ∈ support ((work.run owners).run env), PhaseSame owners r.1.2

/-- A source frontend computation keeps every owner and decreases no rank. -/
def FrontUp (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) : Prop :=
  ∀ owners env, ∀ r ∈ support ((work.run owners).run env), RankUp owners r.1.2

/-- Rank monotonicity from a phase-equivalent start: run from any `owners` with the phases of `b`, the result has `RankUp b`. -/
def UpFrom (b : List (Owner mlSource)) (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) : Prop :=
  ∀ owners env, PhaseSame b owners → ∀ r ∈ support ((work.run owners).run env), RankUp b r.1.2

theorem frontSame_pure (value : α) :
    FrontSame (pure value : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) := by
  intro owners env r reached
  simp only [StateT.run_pure, mem_support_pure_iff] at reached
  subst reached
  exact phaseSame_refl _

theorem frontSame_bind (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α)
    (next : α → StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) β)
    (first : FrontSame work) (rest : ∀ value, FrontSame (next value)) : FrontSame (work >>= next) := by
  intro owners env r reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact phaseSame_trans _ _ _ (first owners env middle called) (rest middle.1.1 middle.1.2 middle.2 r continued)

theorem frontSame_lift (work : StateT σ (OracleComp spec) α) :
    FrontSame (StateT.lift work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) := by
  intro owners env r reached
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at reached
  obtain ⟨inner, _called, rfl⟩ := reached
  exact phaseSame_refl _

theorem frontSame_simulate {τ : Type} {spec' : OracleSpec τ}
    (impl : QueryImpl spec' (StateT (List (Owner mlSource)) (StateT σ (OracleComp spec))))
    (law : ∀ query, FrontSame (impl query)) (work : OracleComp spec' α) : FrontSame (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact frontSame_pure value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact frontSame_bind _ _ (law query) ih

theorem frontUp_of_same (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) (same : FrontSame work) :
    FrontUp work := fun owners env r reached => phaseSame_up _ _ (same owners env r reached)

theorem frontUp_pure (value : α) :
    FrontUp (pure value : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) :=
  frontUp_of_same _ (frontSame_pure value)

theorem frontUp_bind (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α)
    (next : α → StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) β)
    (first : FrontUp work) (rest : ∀ value, FrontUp (next value)) : FrontUp (work >>= next) := by
  intro owners env r reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact rankUp_trans _ _ _ (first owners env middle called) (rest middle.1.1 middle.1.2 middle.2 r continued)

theorem upFrom_pure (b : List (Owner mlSource)) (value : α) :
    UpFrom b (pure value : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) := by
  intro owners env same r reached
  simp only [StateT.run_pure, mem_support_pure_iff] at reached
  subst reached
  exact phaseSame_up _ _ same

theorem upFrom_bind (b : List (Owner mlSource)) (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α)
    (next : α → StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) β)
    (first : FrontSame work) (rest : ∀ value, UpFrom b (next value)) : UpFrom b (work >>= next) := by
  intro owners env same r reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact rest middle.1.1 middle.1.2 middle.2 (phaseSame_trans _ _ _ same (first owners env middle called)) r continued

theorem frontUp_get_bind (k : List (Owner mlSource) → StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α)
    (law : ∀ b, UpFrom b (k b)) : FrontUp (get >>= k) := by
  intro owners env r reached
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at reached
  exact law owners owners env (phaseSame_refl _) r reached

/-- `work *> pure value` returns `value` at the owners reached by `work`. -/
theorem seq_pure_support (work : StateT (List (Owner mlSource)) (StateT σ (OracleComp spec)) α) (value : β)
    (owners : List (Owner mlSource)) (env : σ) (r) (reached : r ∈ support (((work *> pure value).run owners).run env)) :
    r.1.1 = value ∧ ∃ m ∈ support ((work.run owners).run env), r.1.2 = m.1.2 := by
  simp only [seqRight_eq_bind, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, mem_support_pure_iff] at reached
  obtain ⟨m, called, rfl⟩ := reached
  exact ⟨rfl, m, called, rfl⟩

end Front

/-! ## Concrete source programs -/

section Programs
variable {n : Nat} {KemSK Auxiliary : Type} {ι : Type} {base : OracleSpec ι}

theorem frontSame_logEd (index : Nat) (message : Pqxdh.Bytes) (signature : PqxdhEd25519EufCma.Ed25519Signature) :
    FrontSame (RegistrationNativeBeaconFrontend.logEd (n := n) (KemSK := KemSK) (mldsaSource := mlSource)
      (Auxiliary := Auxiliary) index message signature) := by
  intro owners env r reached
  simp only [RegistrationNativeBeaconFrontend.logEd, StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at reached
  subst reached
  cases found : owners[index]? with
  | none => exact phaseSame_refl _
  | some current =>
    simp only [PhaseSame, List.map_set]
    have lookup : (owners.map (·.phase))[index]? = some current.phase := by simp [found]
    obtain ⟨below, selected⟩ := List.getElem?_eq_some_iff.mp lookup
    change (owners.map (·.phase)).set index current.phase = owners.map (·.phase)
    rw [← selected]
    exact List.set_getElem_self below

theorem frontSame_abort (owner : Owner mlSource) :
    FrontSame (RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) owner) :=
  frontSame_bind _ _ (frontSame_lift _) (fun _ => frontSame_pure _)

theorem frontSame_sample {V : Type} (work : ProbComp V) :
    FrontSame (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (mldsaSource := mlSource)
      (Auxiliary := Auxiliary) work) :=
  frontSame_simulate _ (fun _ => frontSame_lift _) work

theorem frontSame_authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    FrontSame (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup mlSource query) := by
  cases query with
  | hash request => exact frontSame_bind _ _ (frontSame_lift _) (fun _ => frontSame_pure _)
  | mldsa request | ed25519 request => exact frontSame_pure _

theorem frontSame_outgoing (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (owner : Owner mlSource)
    (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    FrontSame (RegistrationNativeBeaconFrontend.outgoing (n := n) (Auxiliary := Auxiliary) setup mlSource index owner query) := by
  classical
  rcases query with (hashRequest | signRequest) | edRequest
  · exact frontSame_lift _
  · exact frontSame_pure _
  · simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · exact frontSame_bind _ _ (frontSame_logEd index _ _) (fun _ => frontSame_pure _)
    · exact frontSame_pure _

theorem frontSame_legacy {τ V : Type} {target : OracleSpec τ} (implementation : QueryImpl (Trusted n KemSK) (OracleComp target))
    (work : RegistrationNativeBeaconFrontend.M n KemSK mlSource Auxiliary V) (law : FrontSame work) :
    FrontSame (RegistrationNativePlatformGenericBundle.liftLegacy implementation work) := by
  intro owners env r reached
  exact law owners env r (support_simulate_subset implementation _ reached)

/-- A legacy phase update at an owner whose rank (in every phase-equivalent start) does not exceed the new rank, followed by phase-preserving steps. -/
theorem upFrom_phase_bind {τ V : Type} {target : OracleSpec τ} (implementation : QueryImpl (Trusted n KemSK) (OracleComp target))
    (b : List (Owner mlSource)) (index : Nat) (phase : Phase) (current : Owner mlSource) (found : b[index]? = some current)
    (le : phaseRank current.phase ≤ phaseRank phase)
    (next : Unit → RegistrationNativePlatformGenericBundle.M mlSource Auxiliary (OracleComp target) V)
    (rest : ∀ value, FrontSame (next value)) :
    UpFrom b (RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index phase) >>= next) := by
  intro owners env same r reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨m, called, continued⟩ := reached
  have inner := support_simulate_subset implementation _ called
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at inner
  subst inner
  obtain ⟨current', found', phase'⟩ := phaseSame_get b owners same index current found
  have updated : RankUp b (owners.set index { current' with phase }) :=
    rankUp_trans _ _ _ (phaseSame_up _ _ same) (rankUp_set owners index current' found' phase (by rw [phase']; exact le))
  simp only [found'] at continued
  exact rankUp_trans _ _ _ updated (phaseSame_up _ _ (rest () _ _ r continued))

theorem frontUp_phase_top (index : Nat) (phase : Phase) (top : phaseRank phase = 2) :
    FrontUp (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (mldsaSource := mlSource)
      (Auxiliary := Auxiliary) index phase) := by
  intro owners env r reached
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at reached
  subst reached
  cases found : owners[index]? with
  | none => exact rankUp_refl _
  | some current =>
    exact rankUp_set owners index current found phase (by rw [top]; exact phaseRank_le _)

end Programs

/-! ## Init publication and bundle -/

section Bundle
variable {τ σ : Type} {target : OracleSpec τ} {Encoded : Type}

local notation "BM" => StateT (List (Owner mlSource)) (StateT σ (OracleComp target))

private theorem same_continue {Input : Type} (action : RustM Input)
    (next : Input → BM (RustM (RegistrationBeaconInitExecutor.Result Encoded)))
    (law : ∀ value, FrontSame (next value)) :
    FrontSame (RegistrationNativePlatformBeaconPublication.continueWith action next) := by
  cases action with
  | fail error | div => exact frontSame_pure _
  | ok value => exact law value

private theorem same_ready (encode : registration.InitView → BM (RustM (core.option.Option Encoded)))
    (law : ∀ view, FrontSame (encode view)) (pending : registration.BeaconInitReady) :
    FrontSame (RegistrationNativePlatformBeaconPublication.ready encode pending) := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  exact same_continue _ _ fun view => frontSame_bind _ _ (law view) fun _ => frontSame_pure _

private theorem same_hash (impl : QueryImpl RegistrationBeaconInitExecutor.Spec BM)
    (encode : registration.InitView → BM (RustM (core.option.Option Encoded)))
    (queries : ∀ query, FrontSame (impl query)) (encoding : ∀ view, FrontSame (encode view))
    (pending : registration.BeaconInitHash) :
    FrontSame (RegistrationNativePlatformBeaconPublication.fromHash impl encode pending) := by
  unfold RegistrationNativePlatformBeaconPublication.fromHash
  apply same_continue _ _
  intro request
  apply frontSame_bind _ _ (queries _)
  intro digest
  apply same_continue _ _
  intro effect
  cases effect <;> first | exact frontSame_pure _ | exact same_ready encode encoding _

private theorem same_ed (impl : QueryImpl RegistrationBeaconInitExecutor.Spec BM)
    (encode : registration.InitView → BM (RustM (core.option.Option Encoded)))
    (queries : ∀ query, FrontSame (impl query)) (encoding : ∀ view, FrontSame (encode view))
    (pending : registration.BeaconEd25519Signing) :
    FrontSame (RegistrationNativePlatformBeaconPublication.fromEd impl encode pending) := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd.eq_def]
  apply same_continue _ _
  intro request
  apply frontSame_bind _ _ (queries _)
  intro reply
  cases resumed : pending.resume reply with
  | fail error | div => exact frontSame_pure _
  | ok effect => cases effect with
    | Rejected previous => exact frontSame_pure _
    | Ed25519SigningRequested next => exact same_ed impl encode queries encoding next
    | HashRequested selected => exact same_hash impl encode queries encoding selected
    | _ => exact frontSame_pure _
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank pending reply next resumed

/-- Init publication keeps every owner phase (only the Ed signing history changes), for arbitrary crypto and writer replies. -/
theorem publication_same (impl : QueryImpl RegistrationBeaconInitExecutor.Spec BM)
    (encode : registration.InitView → BM (RustM (core.option.Option Encoded)))
    (queries : ∀ query, FrontSame (impl query)) (encoding : ∀ view, FrontSame (encode view))
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    FrontSame (RegistrationNativePlatformBeaconPublication.begin impl encode control inputs coins pin) := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply same_continue _ _
  intro effect
  cases effect <;> first | exact frontSame_pure _ | exact same_ed impl encode queries encoding _

end Bundle

section BundleProgram
variable {n : Nat} {KemSK Auxiliary E : Type} {ι : Type} {base : OracleSpec ι}

/-- The source Init bundle decreases no owner rank: only an owner of rank 0 (`fresh`/`freshWithCoins`) is moved, to `initSent`. -/
theorem bundle_up (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    FrontUp (RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := Auxiliary) E setup mlSource index) := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  apply frontUp_get_bind
  intro b
  cases found : b[index]? with
  | none => exact upFrom_pure b _
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh =>
      dsimp only
      refine upFrom_bind b _ _ (frontSame_legacy _ _ (frontSame_sample _)) (fun oneTime => ?_)
      refine upFrom_bind b _ _ (publication_same _ _
        (fun query => frontSame_legacy _ _ (frontSame_outgoing setup index owner query)) (fun _ => frontSame_lift _)
        _ _ _ _) (fun published => ?_)
      cases published with
      | fail error | div => exact upFrom_pure b _
      | ok answer => cases answer with
        | Err previous => exact upFrom_pure b _
        | Ok completed =>
          exact upFrom_phase_bind _ b index _ owner found (by rw [phase]; simp [phaseRank]) _
            (fun _ => frontSame_bind _ _ (frontSame_legacy _ _ (frontSame_lift _)) (fun _ => frontSame_pure _))
    | freshWithCoins scalar =>
      dsimp only
      refine upFrom_bind b _ _ (frontSame_pure _) (fun oneTime => ?_)
      refine upFrom_bind b _ _ (publication_same _ _
        (fun query => frontSame_legacy _ _ (frontSame_outgoing setup index owner query)) (fun _ => frontSame_lift _)
        _ _ _ _) (fun published => ?_)
      cases published with
      | fail error | div => exact upFrom_pure b _
      | ok answer => cases answer with
        | Err previous => exact upFrom_pure b _
        | Ok completed =>
          exact upFrom_phase_bind _ b index _ owner found (by rw [phase]; simp [phaseRank]) _
            (fun _ => frontSame_bind _ _ (frontSame_legacy _ _ (frontSame_lift _)) (fun _ => frontSame_pure _))
    | initSent pending oneTime => exact upFrom_pure b _
    | established completed => exact upFrom_pure b _
    | aborted control => exact upFrom_pure b _

/-- Beacon creation keeps every existing owner and phase; it may append one owner. -/
theorem create_up (setup : PqxdhServerAuthExperiment.Setup base KemSK) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    FrontUp (RegistrationNativeBeaconFrontend.create (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) setup mlSource edPin
      mlPin keyId) := by
  unfold RegistrationNativeBeaconFrontend.create
  refine frontUp_bind _ _ (fun owners env r reached => ?_) (fun chosen => ?_)
  · rw [RegistrationNativeKemBirthOwners.prepare_owners edPin mlPin keyId owners env r reached]
    exact rankUp_refl _
  · split
    · unfold RegistrationNativeBeaconFrontend.appendBorn
      refine frontUp_bind _ _ (frontUp_of_same _ (frontSame_lift _)) (fun born => ?_)
      refine frontUp_bind _ _ (frontUp_of_same _ (frontSame_lift _)) (fun worldOwner => ?_)
      refine frontUp_get_bind _ (fun b owners env _ r reached => ?_)
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at reached
      subst reached
      exact rankUp_append b _
    all_goals exact frontUp_pure _

end BundleProgram

/-! ## Finish programs -/

section FinishPrograms
variable {n : Nat} {KemSK Auxiliary : Type} {ι : Type} {base : OracleSpec ι}

/-- The Finish prefix sets its owner to `aborted` before authentication; every other owner keeps its phase. -/
theorem prefix_up (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : List (Owner mlSource)) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (r)
    (reached : r ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n)
      (source := mlSource) (Auxiliary := Auxiliary) setup index pending aborted packet).run owners).run env)) :
    RankUp owners r.1.2 ∧ ∀ current, owners[index]? = some current → OwnerFinal r.1.2 index := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare at reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨m, called, continued⟩ := reached
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at called
  subst called
  have same := frontSame_simulate _ (frontSame_authentication setup) _ _ env r continued
  cases found : owners[index]? with
  | none =>
    simp only [found] at same
    exact ⟨phaseSame_up _ _ same, fun current absent => by cases absent⟩
  | some current =>
    simp only [found] at same
    refine ⟨rankUp_trans _ _ _ (rankUp_set owners index current found _ (phaseRank_le _)) (phaseSame_up _ _ same),
      fun _ _ => ?_⟩
    obtain ⟨owner', found', phase'⟩ := phaseSame_get _ _ same index { current with phase := .aborted aborted }
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1)
    exact ⟨owner', found', by rw [phase']; exact le_rfl⟩

/-- A rejected prefix returns its literal reply and keeps every owner phase. -/
theorem rejected_support {V : Type} (owner : Owner mlSource) (reply : V) (owners : List (Owner mlSource))
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (r)
    (reached : r ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected (n := n)
      (KemSK := KemSK) (Auxiliary := Auxiliary) owner reply).run owners).run env)) :
    r.1.1 = reply ∧ PhaseSame owners r.1.2 := by
  obtain ⟨value, m, called, beacons⟩ := seq_pure_support _ _ owners env r reached
  exact ⟨value, beacons ▸ frontSame_abort owner owners env m called⟩

theorem frontSame_record_read (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    FrontSame (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := Auxiliary) setup wire query) := by
  unfold RegistrationBeaconChargedNative.read RegistrationBeaconChargedNative.charge
  exact frontSame_bind _ _ (frontSame_lift _) (fun _ => frontSame_lift _)

theorem frontSame_opening (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    FrontSame (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
      (n := n) (mlSource := mlSource) setup wire agreed output) := by
  have opened : FrontSame (simulateQ (RegistrationBeaconChargedSource.primitive
      (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := RegistrationServerRoleBackend.State)
        setup wire)) (RegistrationBeaconSeed.program setup.source agreed output)) := by
    apply frontSame_simulate
    intro query
    rw [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose]
    exact frontSame_simulate _ (frontSame_record_read setup wire) _
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
  apply frontSame_bind _ _ (frontSame_lift _)
  intro first
  dsimp only
  split
  · exact frontSame_bind _ _ (frontSame_lift _) (fun _ => opened)
  · exact opened

theorem install_up (index : Nat) (owner : Owner mlSource) (completed : registration.CompletedBeacon) :
    FrontUp (RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index owner
      completed) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  refine frontUp_bind _ _ (frontUp_of_same _ (frontSame_lift _)) (fun installed => ?_)
  split
  · exact frontUp_bind _ _ (frontUp_phase_top index _ rfl) (fun _ => frontUp_pure _)
  · exact frontUp_of_same _ (frontSame_bind _ _ (frontSame_abort owner) (fun _ => frontSame_pure _))

theorem settle_up (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    FrontUp (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle (n := n) (KemSK := KemSK)
      index owner opened) := by
  cases opened with
  | fail error | div => exact frontUp_of_same _ (frontSame_bind _ _ (frontSame_abort owner) (fun _ => frontSame_pure _))
  | ok result =>
    cases result with
    | Err error => exact frontUp_of_same _ (frontSame_bind _ _ (frontSame_abort owner) (fun _ => frontSame_pure _))
    | Ok established => exact install_up index owner established

/-- The Finish post decreases no owner rank. -/
theorem entry_after_up (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) :
    FrontUp (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
      (n := n) (KemSK := KemSK) setup wire index owner ready output) := by
  have rejected : ∀ {V : Type} (value : V), FrontUp (RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner *> pure value) :=
    fun value => frontUp_of_same _ (frontSame_bind _ _ (frontSame_abort owner) (fun _ => frontSame_pure value))
  cases ready with
  | fail error | div => exact rejected _
  | ok value =>
    cases value with
    | none => cases output <;> exact rejected _
    | some ready =>
      cases output with
      | none => exact rejected _
      | some output =>
        exact frontUp_bind _ _ (frontUp_of_same _ (frontSame_opening setup wire _ output)) (settle_up index owner)

/-- Without a completed Beacon reference the Finish post returns no bytes. -/
theorem entry_after_value (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) (incomplete : ∀ beacon, ready ≠ .ok (some beacon))
    (owners : List (Owner mlSource)) (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (r) (reached : r ∈ support (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
      (n := n) (KemSK := KemSK) setup wire index owner ready output).run owners).run env)) :
    ∀ bytes, r.1.1 ≠ .ok (some bytes) := by
  cases ready with
  | fail error =>
    obtain ⟨value, -⟩ := seq_pure_support _ _ owners env r reached
    rw [value]
    intro bytes same
    cases same
  | div =>
    obtain ⟨value, -⟩ := seq_pure_support _ _ owners env r reached
    rw [value]
    intro bytes same
    cases same
  | ok value =>
    cases value with
    | none =>
      cases output <;>
      · obtain ⟨value, -⟩ := seq_pure_support _ _ owners env r reached
        rw [value]
        intro bytes same
        cases same
    | some beacon => exact absurd rfl (incomplete beacon)

end FinishPrograms

/-! ## World leaves -/

section World
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}

/-- A World-external Beacon frontend run on the tail returns a reply and an owner list reached by the source program. -/
theorem run_frontend_support {Value : Type} (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) (before : Tail n mlSource KemSK P) (q)
    (mem : q ∈ support ((runFrontend slot work quiet).run before)) :
    ∃ r ∈ support ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world)),
      q.1 = r.1.1 ∧ q.2.beacons = r.1.2 := by
  simp only [runFrontend, StateT.run, support_map] at mem
  obtain ⟨actual, called, rfl⟩ := mem
  exact ⟨actual, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_restrict_support _ (quiet _ _)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_support (route slot) _ called), rfl, rfl⟩

/-- A Beacon frontend wrapper on the quiet coordinates writes back an owner list reached by the source program. -/
theorem core_block_support {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V)
    (finish : V → R) (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((coreBlock handler work finish).run before)) :
    ∃ r ∈ support ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world)),
      y.2.beacons = r.1.2 := by
  simp only [coreBlock, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at mem
  obtain ⟨middle, called, rfl⟩ := mem
  exact ⟨middle.1, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_run_support handler _ before
    middle called, rfl⟩

section Quiet
variable {E : Type}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every World quiet callback decreases no owner rank (Create may append an owner). -/
theorem quiet_up (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P) (y)
    (mem : y ∈ support ((quiet setup checks representation created selected pairs publicKey challenge writer query
      rootFree).run before)) :
    RankUp before.beacons y.2.beacons := by
  simp only [quiet, entryZoom_run, support_map] at mem
  obtain ⟨c, called, rfl⟩ := mem
  change RankUp (entryCore before).beacons c.2.beacons
  rcases query with (coin | command) | oversized
  · simp only [coreQuiet, worldCore] at called
    rw [lift_state _ _ c called]
    exact rankUp_refl _
  · cases command
    case create edPin mlPin keyId =>
      simp only [coreQuiet] at called
      split at called
      · rw [StateT.run_map, support_map] at called
        obtain ⟨z, inner, rfl⟩ := called
        obtain ⟨r, reached, beacons⟩ := core_block_support _ _ _ _ z inner
        rw [beacons]
        exact create_up setup _ _ _ _ _ r reached
      · rw [StateT.run_pure, mem_support_pure_iff] at called
        subst called
        exact rankUp_refl _
    case bundle owner =>
      simp only [coreQuiet] at called
      rw [StateT.run_map, support_map] at called
      obtain ⟨z, inner, rfl⟩ := called
      obtain ⟨r, reached, beacons⟩ := core_block_support _ _ _ _ z inner
      rw [beacons]
      exact bundle_up setup owner _ _ r reached
    case accept | build | finish => exact False.elim rootFree
    case hash bytes =>
      simp only [coreQuiet, worldCore] at called
      rw [lift_state _ _ c called]
      exact rankUp_refl _
    all_goals
      simp only [coreQuiet, StateT.run_pure, mem_support_pure_iff] at called
      subst called
      exact rankUp_refl _
  · cases oversized
    all_goals
      simp only [coreQuiet, StateT.run_pure, mem_support_pure_iff] at called
      subst called
      exact rankUp_refl _

end Quiet

/-- Every Beacon agreement primitive leaf keeps the owner list. -/
theorem kernel_beacons (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (t : Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime query).run t)) :
    r.2.beacons = t.beacons := by
  rcases query with (other | (provider | key)) | root
  · exact congrArg Tail.beacons (lift_state _ t r hr)
  · simp only [kernelBeacon, liftLocal, StateT.run] at hr
    have inner := count_coins_support _ r hr
    rw [support_map] at inner
    obtain ⟨w, -, rfl⟩ := inner
    rfl
  · cases exposed
    · exact congrArg Tail.beacons (lift_state _ t r hr)
    · simp only [kernelBeacon, liftLocal, StateT.run, ↓reduceIte] at hr
      have inner := count_coins_support _ r hr
      rw [support_map] at inner
      obtain ⟨w, -, rfl⟩ := inner
      rfl
  · simp only [kernelBeacon, StateT.run_pure, mem_support_pure_iff] at hr
    subst hr
    rfl

/-- The Beacon agreement interpreter keeps the owner list. -/
theorem agreement_beacons (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (t : Tail n mlSource KemSK P) (r)
    (hr : r ∈ support ((agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime query).run t)) :
    r.2.beacons = t.beacons := by
  change r ∈ support ((simulateQ (kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run
      { t with world := { t.world with requests := t.world.requests ++ RegistrationWorldAgreement.recorded query.1 } }) at hr
  refine simulateQ_run_preserves_inv_of_query _ (fun t' : Tail n mlSource KemSK P => t'.beacons = t.beacons)
    (fun q t' held z hz => (kernel_beacons setup selected pairs publicKey challenge exposed owner oneTime q t' z hz).trans held)
    _ _ ?_ r hr
  rfl

/-- The Finish prefix callback: ranks do not decrease; a `finished` result carries no bytes; an `authenticated` result needs phase `initSent` at the start and leaves the owner terminal. -/
theorem prepare_owner (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (before : Tail n mlSource KemSK P) (q)
    (mem : q ∈ support ((prepareTail (P := P) setup index packet).run before)) :
    RankUp before.beacons q.2.beacons ∧
      ((∃ result, q.1 = .finished result ∧ ∀ bytes, result ≠ .ok (some bytes)) ∨
        (∃ owner oneTime authenticated, q.1 = .authenticated owner oneTime authenticated ∧
          OwnerStarted before.beacons index ∧ OwnerFinal q.2.beacons index)) := by
  simp only [prepareTail, StateT.run_bind, StateT.run_get, pure_bind] at mem
  cases found : before.beacons[index]? with
  | none =>
    simp only [found, StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    exact ⟨rankUp_refl _, .inl ⟨_, rfl, fun bytes same => by cases same⟩⟩
  | some owner =>
    simp only [found] at mem
    cases phase : owner.phase
    case initSent pending oneTime =>
      simp only [phase] at mem
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [aborted, StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        exact ⟨rankUp_refl _, .inl ⟨_, rfl, fun bytes same => by cases same⟩⟩
      | div =>
        simp only [aborted, StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        exact ⟨rankUp_refl _, .inl ⟨_, rfl, fun bytes same => by cases same⟩⟩
      | ok value =>
        simp only [aborted, activeTail, StateT.run_bind, mem_support_bind_iff] at mem
        obtain ⟨r, called, mem⟩ := mem
        obtain ⟨res, reached, -, beacons⟩ := run_frontend_support none _ _ before r called
        obtain ⟨up₁, final₁⟩ := prefix_up setup index pending value packet _ _ res reached
        have upR : RankUp before.beacons r.2.beacons := beacons ▸ up₁
        have finalR : OwnerFinal r.2.beacons index := beacons ▸ final₁ owner found
        have rejectedCase : ∀ (reply : RustM (Option Pqxdh.Bytes)), (∀ bytes, reply ≠ .ok (some bytes)) →
            q ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished <$>
              runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
                (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)).run r.2) →
            RankUp before.beacons q.2.beacons ∧
              ((∃ result, q.1 = .finished result ∧ ∀ bytes, result ≠ .ok (some bytes)) ∨
                (∃ owner oneTime authenticated, q.1 = .authenticated owner oneTime authenticated ∧
                  OwnerStarted before.beacons index ∧ OwnerFinal q.2.beacons index)) := by
          intro reply nonsome mem
          rw [StateT.run_map, support_map] at mem
          obtain ⟨z, called', rfl⟩ := mem
          obtain ⟨res', reached', value', beacons'⟩ := run_frontend_support none _ _ r.2 z called'
          obtain ⟨replied, same⟩ := rejected_support owner reply _ _ res' reached'
          refine ⟨rankUp_trans _ _ _ upR (beacons' ▸ phaseSame_up _ _ same), .inl ⟨_, rfl, ?_⟩⟩
          rw [value', replied]
          exact nonsome
        have restoredCase : ∀ (reply : RustM (Option Pqxdh.Bytes)), (∀ bytes, reply ≠ .ok (some bytes)) →
            q ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished <$>
              runFrontend none (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply)
                (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _)).run r.2) →
            RankUp before.beacons q.2.beacons ∧
              ((∃ result, q.1 = .finished result ∧ ∀ bytes, result ≠ .ok (some bytes)) ∨
                (∃ owner oneTime authenticated, q.1 = .authenticated owner oneTime authenticated ∧
                  OwnerStarted before.beacons index ∧ OwnerFinal q.2.beacons index)) := by
          intro reply nonsome mem
          rw [StateT.run_map, support_map] at mem
          obtain ⟨z, called', rfl⟩ := mem
          obtain ⟨res', reached', value', beacons'⟩ := run_frontend_support none _ _ r.2 z called'
          obtain ⟨replied, m, stepped, same⟩ := seq_pure_support _ _ _ _ res' reached'
          simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at stepped
          subst stepped
          refine ⟨?_, .inl ⟨_, rfl, ?_⟩⟩
          · rw [beacons', same]
            exact rankUp_restore _ _ index owner found upR
          · rw [value', replied]
            exact nonsome
        unfold choiceTail at mem
        split at mem
        · exact rejectedCase _ (fun bytes same => by cases same) mem
        · exact rejectedCase _ (fun bytes same => by cases same) mem
        · exact restoredCase _ (fun bytes same => by cases same) mem
        · exact rejectedCase _ (fun bytes same => by cases same) mem
        · simp only [StateT.run_pure, mem_support_pure_iff] at mem
          subst mem
          exact ⟨upR, .inr ⟨_, _, _, rfl, ⟨owner, found, by rw [phase]; rfl⟩, finalR⟩⟩
    all_goals
      simp only [phase, StateT.run_pure, mem_support_pure_iff] at mem
      subst mem
      exact ⟨rankUp_refl _, .inl ⟨_, rfl, fun bytes same => by cases same⟩⟩

/-- The Finish post callback decreases no rank and returns no bytes without a completed reference. -/
theorem post_owner (slot : Option (PqxdhRecordLiftInterface.Slot n)) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) (before : Tail n mlSource KemSK P) (q)
    (mem : q ∈ support ((postTail slot setup wire index owner ready output).run before)) :
    RankUp before.beacons q.2.beacons ∧ ((∀ beacon, ready ≠ .ok (some beacon)) → ∀ bytes, q.1 ≠ .ok (some bytes)) := by
  obtain ⟨r, reached, value, beacons⟩ := run_frontend_support slot _ _ before q mem
  refine ⟨beacons ▸ entry_after_up setup wire index owner ready output _ _ r reached, fun incomplete => ?_⟩
  rw [value]
  exact entry_after_value setup wire index owner ready output incomplete _ _ r reached

theorem finishNote_other (index : Nat) (before : State n mlSource KemSK P) (owner : Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (incomplete : ∀ beacon, ready ≠ .ok (some beacon)) (log : Log n) :
    finishNote index before (.inr (owner, oneTime, .inr ready)) log = log := by
  cases ready with
  | fail error => rfl
  | div => rfl
  | ok value =>
    cases value with
    | none => rfl
    | some beacon => exact absurd rfl (incomplete beacon)

theorem finish_agreement_compose {S : Type}
    (handler : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT S (Env n)))
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) {α : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec α) :
    simulateQ handler (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift
      owner oneTime) work) = simulateQ (fun query => handler (.inr (owner, oneTime, query))) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift,
    simulateQ_spec_query]

theorem finish_driver_compose {S : Type}
    (handler : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec (StateT S (Env n)))
    {α : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α) :
    simulateQ handler (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift work) =
      simulateQ (fun query => handler (.inl query)) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
    simulateQ_spec_query]

/-- F2 at the decorated Finish: ranks do not decrease, and either the log is unchanged and the reply carries no bytes, or the owner was `initSent` at the start, is terminal at the end, and the log gained exactly the install written at the ready query. -/
theorem ghost_finish_owner (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostFinish setup.hmac (agreementBeacon setup selected pairs publicKey challenge exposed) setup wire index
      packet).run s),
      RankUp s.1.beacons y.2.1.beacons ∧
        ((y.2.2 = s.2 ∧ ∀ bytes, y.1 ≠ .ok (some bytes)) ∨
          (OwnerStarted s.1.beacons index ∧ OwnerFinal y.2.1.beacons index ∧
            ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
              y.2.2 = ⟨.owner index, ready.reference, slotOf true mid ready.reference⟩ :: s.2)) := by
  intro y hy
  simp only [ghostFinish, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, simulateQ_bind,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨p, hp, hy⟩ := hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s p hp
  simp only [finishHandler, StateT.run, support_map] at hr
  obtain ⟨q, hq, rfl⟩ := hr
  obtain ⟨up₁, outcome⟩ := prepare_owner setup index packet (tail s.1) q hq
  rcases q with ⟨prep, tl⟩
  rcases outcome with ⟨result, rfl, nonsome⟩ | ⟨owner, oneTime, authenticated, rfl, started, final⟩
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨up₁, .inl ⟨rfl, nonsome⟩⟩
  · dsimp only at hy
    rw [finish_agreement_compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client,
      simulateQ_bind, finish_driver_compose, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨m, hm, hy⟩ := hy
    have driver : m.2.1.beacons = tl.beacons ∧ m.2.2 = s.2 := by
      refine simulateQ_run_preserves_inv_of_query _
        (fun st : State n mlSource KemSK P × Log n => st.1.beacons = tl.beacons ∧ st.2 = s.2) ?_ _ _ ?_ m hm
      swap
      · exact ⟨rfl, rfl⟩
      intro query st held z hz
      obtain ⟨r, hr, rfl⟩ := tap_support _ _ st z hz
      refine ⟨?_, held.2⟩
      rw [← held.1]
      rcases query with selected' | query
      · rcases world_receive_shape setup.source setup.hmac selected' st.1 r hr with refused | ⟨output, received⟩
        · subst refused
          rfl
        · subst received
          rfl
      · change r ∈ support ((liftOld (agreementBeacon setup selected pairs publicKey challenge exposed owner oneTime)
          query).run st.1) at hr
        simp only [liftOld, StateT.run, support_map] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        exact agreement_beacons setup selected pairs publicKey challenge exposed owner oneTime query _ q hq
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query] at hy
    obtain ⟨z, hz, rfl⟩ := tap_support _ _ m.2 y hy
    simp only [finishHandler, StateT.run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨up₃, value⟩ := post_owner _ setup wire index owner _ _ _ w hw
    have upPost : RankUp tl.beacons w.2.beacons := by
      rw [← driver.1]
      exact up₃
    have up : RankUp s.1.beacons w.2.beacons := rankUp_trans _ _ _ up₁ upPost
    by_cases complete : ∃ ready, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1 =
        .ok (some ready)
    · obtain ⟨ready, same⟩ := complete
      refine ⟨up, .inr ⟨started, ownerFinal_up _ _ index upPost final, ready, m.2.1, ?_⟩⟩
      change finishNote index m.2.1 (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1))) m.2.2 = _
      rw [same, ← driver.2]
      rfl
    · have incomplete : ∀ beacon, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1 ≠
          .ok (some beacon) := fun beacon same => complete ⟨beacon, same⟩
      refine ⟨up, .inl ⟨?_, value incomplete⟩⟩
      change finishNote index m.2.1 (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion m.1))) m.2.2 = s.2
      rw [finishNote_other index m.2.1 owner oneTime _ incomplete]
      exact driver.2

end World

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseRank

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseRank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseRank_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.RankUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.RankUp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rankUp_set

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PhaseSame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.PhaseSame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.phaseSame_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerFinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerFinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerStarted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerStarted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerFinal_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerFinal_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerStarted_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerStarted_final

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FrontSame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FrontSame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FrontUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FrontUp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.UpFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.UpFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_of_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_of_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.upFrom_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.upFrom_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.upFrom_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.upFrom_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_get_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_get_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.seq_pure_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.seq_pure_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_logEd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_logEd

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_abort' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_abort

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_sample

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_outgoing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_legacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_legacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.upFrom_phase_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.upFrom_phase_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_phase_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontUp_phase_top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.publication_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.publication_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundle_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundle_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.create_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.create_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prefix_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prefix_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rejected_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.rejected_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_record_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_record_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontSame_opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.install_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.install_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settle_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settle_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_after_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_after_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_after_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_after_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.run_frontend_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.run_frontend_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.core_block_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.core_block_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kernel_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kernel_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.agreement_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.agreement_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNote_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNote_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_agreement_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_agreement_compose

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_driver_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_driver_compose

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_owner
