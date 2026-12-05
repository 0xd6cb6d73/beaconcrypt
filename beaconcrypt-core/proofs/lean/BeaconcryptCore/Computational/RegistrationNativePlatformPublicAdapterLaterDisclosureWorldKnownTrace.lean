-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownGhost
import BeaconcryptCore.Computational.RegistrationNativeLorRecordSecurity
import BeaconcryptCore.Computational.RegistrationNativeParsedTargetCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
import BeaconcryptCore.Computational.PqxdhDeploymentKeyMatch
/-! Trace bridge, ledger part (A-FA-17 step V2).

On every supported outcome of the decorated known World client `ghostWork` the finished ledger is a supported ledger of the literal wrapped native client `RegistrationNativeLedger.wrap` of the first-phase adversary (`ghost_ledger`; generic form `program_ledger` for `LD.GatedProgram.program`). Hence, under the original public budget, the ledger is consistent and has at most `budget.cap 4` build entries (`wrap_build_cap`).

On the transcript side, a true native observer gives the canonical designated session `session` and, for every admitted test, the literal designation `(session, target.2)` (`observer_tests`). Every designation names a successful build entry of its session (`designate_build`). Together: a supported ghost outcome with a true observer contains a successful Build of the designated session and the budget allows at least one Build (`ghost_build_cap`, step V (1)(i)). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationNativeEntropyInterface (Environment)
open RegistrationNativeEntropyRun (Outcome)
open PqxdhDeploymentTranscript (designate designateIn linkOf buildOf)
open RegistrationNativeParsedTargetCaps (classCount)

/-! ## Transcript facts -/

section Transcript
variable {Reader Response Value : Type}

/-- A peer key-ID link names a literal successful build entry of the linked session with the linked response. -/
theorem linkOf_build (transcript : List PqxdhDeploymentInterface.Entry) (keyId : U64)
    (link : Nat × PqxdhServerRegistrationPublication.Response) (found : linkOf transcript keyId = some link) :
    link.2.keyId = keyId ∧ ∃ payload,
      (⟨.inl (.inr (.build link.1 payload)), some link.2⟩ : PqxdhDeploymentInterface.Entry) ∈ transcript := by
  obtain ⟨session, response⟩ := link
  obtain ⟨entry, member, value⟩ := List.exists_of_findSome?_eq_some found
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · cases value
  · cases command with
    | build index payload =>
        cases reply with
        | none => cases value
        | some encoded =>
            simp only at value
            split at value
            · rename_i matching
              simp only [Option.some.injEq, Prod.mk.injEq] at value
              rcases value with ⟨rfl, rfl⟩
              exact ⟨matching, payload, member⟩
            · cases value
    | _ => cases value
  · cases value

/-- Every designation (Server peer or Beacon owner) names a successful build entry of the designated session. -/
theorem designate_build (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (transcript : List PqxdhDeploymentInterface.Entry) (handle : PqxdhDeploymentInterface.Handle)
    (target : Nat × Nat) (designated : designate crypto codec serverKid transcript handle = some target) :
    ∃ payload response,
      (⟨.inl (.inr (.build target.1 payload)), some response⟩ : PqxdhDeploymentInterface.Entry) ∈ transcript := by
  obtain ⟨session, k⟩ := target
  cases handle with
  | peer keyId =>
      obtain ⟨response, _, _, _, linked, _⟩ :=
        PqxdhDeploymentTranscript.designate_peer crypto codec serverKid keyId transcript session k designated
      obtain ⟨_, payload, member⟩ := linkOf_build transcript keyId (session, response) linked
      exact ⟨payload, response, member⟩
  | owner index =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, linked⟩ :=
        PqxdhDeploymentTranscript.designate_owner crypto codec serverKid transcript index session k designated
      obtain ⟨response, _, _, built, _⟩ := linked
      obtain ⟨payload, member⟩ := PqxdhDeploymentKeyMatch.buildOf_mem transcript session response built
      exact ⟨payload, response, member⟩

/-- A true native observer names the canonical session of its target and designates every admitted test handle to `(session, target.2)`; the first admitted test exists and is one of them. -/
theorem observer_tests (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) (result : Value × RegistrationNativeLedger.State)
    (hit : RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning result = true) :
    ∃ session : Fin budget.accept,
      (∃ raw, RegistrationNativePublicObservation.firstAccept wire session.val
        (result.2.transcript.map RegistrationNativeLedgerHiding.view) = some (target.1.val, raw)) ∧
      (∃ first, PqxdhRecordLiftIdeal.firstTest result.2.ledger.transcript = some first ∧
        designate crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId result.2.ledger.transcript first =
          some (session.val, target.2.val)) ∧
      RegistrationNativeLorCanonical.OnTests crypto wire serverKeyId result.2.ledger.transcript (fun handle =>
        designate crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId result.2.ledger.transcript handle =
          some (session.val, target.2.val)) := by
  obtain ⟨⟨session, raw, eligible, scanned⟩, _⟩ :=
    RegistrationNativeLorRecordSecurity.observer_good crypto wire serverKeyId budget filter guess target winning result hit
  obtain ⟨_, ⟨first, tested, designatedFirst⟩, every⟩ := eligible
  refine ⟨session, ⟨raw, scanned⟩, ⟨first, tested, ?_⟩, ?_⟩
  · exact RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some crypto _ serverKeyId budget _ first
      (session, target.2) designatedFirst
  · intro before entry after handle left right split queried admitted
    exact RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some crypto _ serverKeyId budget _ handle
      (session, target.2) (every before entry after handle left right split queried admitted)

/-- A successful build entry of the original projection is one build-class entry of the native transcript. -/
theorem build_counted (transcript : List RegistrationNativeInterface.Entry) (session : Nat)
    (payload : Option Pqxdh.Bytes) (response : PqxdhServerRegistrationPublication.Response)
    (member : (⟨.inl (.inr (.build session payload)), some response⟩ : PqxdhDeploymentInterface.Entry) ∈
      transcript.map RegistrationNativeInterface.Entry.erase) :
    1 ≤ classCount 4 transcript := by
  obtain ⟨entry, inside, erased⟩ := List.mem_map.mp member
  apply Nat.succ_le_of_lt
  unfold classCount
  rw [List.countP_pos_iff]
  refine ⟨entry, inside, ?_⟩
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · cases erased
  · cases command <;> first
      | rfl
      | (simp only [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at erased;
         cases erased)
  · cases erased

end Transcript

/-! ## Ledger of a supported run -/

section Ledger
variable {n : Nat} {E Failure Value Out Reader Response : Type}

/-- Every finished outcome of the post-extended gated World program carries a supported ledger of the literal wrapped native client, paired with its first-phase value. -/
theorem program_ledger (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → E → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × E)
    (supported : some finished ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program env
      reserve crypto codec serverKid bounds work created initial hmac continuation)) :
    (finished.2.1.1.1, finished.2.1.2) ∈ support (RegistrationNativeLedger.wrap crypto codec serverKid bounds
      (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work)) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, posted⟩ := supported
  unfold RegistrationNativePlatformGatedNativeEntropy.program at reached
  rw [support_map] at reached
  obtain ⟨result, ran, rfl⟩ := reached
  rcases result with ⟨⟨value, ledger⟩, state⟩
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, support_map,
    Set.mem_image, Option.some.injEq] at posted
  obtain ⟨output, _, rfl⟩ := posted
  have projected : (value, ledger) ∈ support ((simulateQ (RegistrationNativePlatformGatedNativeEntropy.native env reserve)
      (RegistrationNativeLedger.wrap crypto codec serverKid bounds
        (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))).run' initial) := by
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst ran
  exact OracleComp.support_simulateQ_run'_subset (RegistrationNativePlatformGatedNativeEntropy.native env reserve) _ initial
    projected

/-- Under the original public budget, a supported wrapped ledger is consistent and has at most `budget.cap 4` build-class entries. -/
theorem wrap_build_cap (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget work)
    (result : Value × RegistrationNativeLedger.State)
    (supported : result ∈ support (RegistrationNativeLedger.wrap crypto codec serverKid bounds
      (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
        (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work)))) :
    RegistrationNativeLedger.Consistent result.2 ∧ classCount 4 result.2.transcript ≤ budget.cap 4 := by
  refine ⟨RegistrationNativeLedger.program_consistent crypto codec serverKid bounds _ RegistrationNativeLedger.empty
    rfl result supported, ?_⟩
  have counted := RegistrationNativeParsedTargetCaps.ledger_count crypto codec serverKid bounds 4 _ (budget.cap 4)
    (RegistrationNativeInterface.asModeO_bound budget _
      (RegistrationNativePlatformPublicAdapterInterface.compile_bound PqxdhDeploymentInterface.Mode.P budget work bounded) 4)
    RegistrationNativeLedger.empty result supported
  simpa [classCount, RegistrationNativeLedger.empty] using counted

end Ledger

/-! ## Supported decorated known runs -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type}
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
/-- Every finished outcome of the decorated known client carries, for its started initial state, a supported ledger of the literal wrapped first-phase native client at the ghost codec. -/
theorem ghost_ledger (target : Fin budget.accept × Fin budget.capacity)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (supported : some finished ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget
      previous ensureInit identityIndex serverKeyId target)) :
    ∃ initial : RegistrationNativeExperiment.Initial n KemSK source,
      (finished.2.1.1.1, finished.2.1.2) ∈ support (RegistrationNativeLedger.wrap setup.source.crypto
        (RegistrationNativeWire.ledgerCodec
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        initial.public.serverKeyId bounds
        (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
          (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public)))) := by
  unfold ghostWork at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨started, _, rest⟩ := supported
  cases started with
  | none =>
      simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at rest
  | some initial =>
      simp only at rest
      rw [mem_support_bind_iff] at rest
      obtain ⟨prepared, _, ran⟩ := rest
      exact ⟨initial, program_ledger _ _ _ _ _ _ _ _ _ _ _ finished ran⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Step V (1)(i): on every supported finished outcome of the decorated known client whose native observer is true, the ledger contains a successful build entry of the designated session, and under the original public budget at least one Build is allowed. The observer's crypto, wire and key ID are arbitrary. -/
theorem ghost_build_cap
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Fin budget.accept × Fin budget.capacity)
    (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (kid : U64)
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool) (winning : Bool)
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (supported : some finished ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget
      previous ensureInit identityIndex serverKeyId target))
    (hit : RegistrationNativeLorRecordSecurity.observer crypto wire kid budget filter guess target winning finished.2.1 = true) :
    RegistrationNativeLedger.Consistent finished.2.1.2 ∧
      (∃ session : Fin budget.accept, ∃ payload response,
        (⟨.inl (.inr (.build session.val payload)), some response⟩ : PqxdhDeploymentInterface.Entry) ∈
          finished.2.1.2.ledger.transcript ∧
        RegistrationNativeLorCanonical.OnTests crypto wire kid finished.2.1.2.ledger.transcript (fun handle =>
          designate crypto (RegistrationNativeWire.ledgerCodec wire) kid finished.2.1.2.ledger.transcript handle =
            some (session.val, target.2.val))) ∧
      1 ≤ budget.cap 4 := by
  obtain ⟨initial, wrapped⟩ := ghost_ledger configuration bounds first second budget previous ensureInit identityIndex
    serverKeyId target finished supported
  obtain ⟨consistent, capped⟩ := wrap_build_cap _ _ _ bounds budget (first initial.public) (bounded initial.public) _ wrapped
  obtain ⟨session, _, ⟨firstHandle, _, designatedFirst⟩, tests⟩ :=
    observer_tests crypto wire kid budget filter guess target winning finished.2.1 hit
  obtain ⟨payload, response, member⟩ := designate_build crypto _ kid _ firstHandle _ designatedFirst
  refine ⟨consistent, ⟨session, payload, response, member, tests⟩, ?_⟩
  have counted : (⟨.inl (.inr (.build session.val payload)), some response⟩ : PqxdhDeploymentInterface.Entry) ∈
      finished.2.1.2.transcript.map RegistrationNativeInterface.Entry.erase := by
    have same : finished.2.1.2.ledger.transcript = finished.2.1.2.transcript.map RegistrationNativeInterface.Entry.erase :=
      consistent
    rw [← same]
    exact member
  exact (build_counted _ _ _ _ counted).trans capped

end Clients

/-! ## Probability form -/

section Probability
variable {n : Nat} {E Value : Type}

/-- Step V (3) plumbing: on any record-view distribution on whose support a true native observer implies that every admitted test handle holds a slot, the record observer and the native observer have the same probability (`RegistrationNativeLorRecordSecurity.record_event`). -/
theorem cover_probability (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool)
    (views : ProbComp (RegistrationNativeRecordPackage.View n E Value))
    (cover : ∀ view ∈ support views, RegistrationNativeSelectedRecordTrace.viewSelected
      (RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning) view = true →
      RegistrationNativeLorRecordTrace.TestsHidden crypto wire serverKeyId view) :
    Pr{let view ← views}[RegistrationNativeLorRecordSecurity.recordObserver crypto wire serverKeyId budget filter guess
        target winning view = true] =
      Pr{let view ← views}[RegistrationNativeSelectedRecordTrace.viewSelected
        (RegistrationNativeLorRecordSecurity.observer crypto wire serverKeyId budget filter guess target winning) view = true] :=
  le_antisymm
    (prEvent_mono_of_support _ _ _ fun view _ hit =>
      ((RegistrationNativeLorRecordSecurity.record_event crypto wire serverKeyId budget filter guess target winning view).mp
        hit).2)
    (prEvent_mono_of_support _ _ _ fun view member hit =>
      (RegistrationNativeLorRecordSecurity.record_event crypto wire serverKeyId budget filter guess target winning view).mpr
        ⟨cover view member hit, hit⟩)

end Probability

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.linkOf_build' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.linkOf_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.designate_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.designate_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.observer_tests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.observer_tests

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_counted' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.program_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.program_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.wrap_build_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.wrap_build_cap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_build_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_build_cap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cover_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cover_probability
