-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! On the recorded concrete current Word-source execution, every Build at the selected session handle has only selected material demands. Earlier snapshots cannot yet own the fresh handle; later snapshots carry the original protected Ready or have consumed it. Exact raw-application conversion, transcript AD hashing, allocation, all failed outcomes and source state are retained. The snapshot source uses the concrete actual selective-hidden backend and retains all material replies and World state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ)
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (budget : PqxdhDeploymentInterface.Budget) (t : Target budget) (p : Prefix KemSK)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "input" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh p.seed p.scalar
local notation "inside" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh p.seed (setup.dh.publicKey p.scalar))
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "native" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler (n := n) setup canonical route sign p.seed p.scalar p.candidate (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "State" => (RegistrationNativePlatformSecretWordOrdinary.State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK)

local notation "actualTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed (n := n)
  setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
local notation "FullState" => RegistrationNativeLedger.State × State
local notation "full" => RegistrationNativeFullCompiler.handler setup.source.crypto canonical
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step Executed entry)
/-- Every earlier recorded prestate precedes the selected fresh handle allocation, so a Build of that handle has no material demand. -/
theorem before_selected (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    {start finish : FullState} {steps : List (Step FullState)}
    (actual : Executed (full serverKid bounds actualTyped) start steps finish)
    (handle : Nat) (fresh : handle = finish.2.1.1.server.sessions.length)
    (snapshot : Step FullState) (member : snapshot ∈ steps)
    (application : Option (Slice U8)) (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((((RegistrationNativePlatformSecretWordBuild.body (n := n) setup.source view failure allocation erased helper sign
      (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer handle application).run snapshot.before.2.1.1.server).run previous)).AllQueriesSatisfy
      (fun query => match query with
        | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordMessage.eval p.candidate message)
        | .inr _ => True) := by
  obtain ⟨left, right, _recorded, _prior, called, following⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.member_cut
      (full serverKid bounds actualTyped) actual snapshot member
  have preserved := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions.path_preserves
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.executed_path
      (full serverKid bounds actualTyped) (.cons snapshot right finish called following))
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty.body_empty
    (n := n) (setup := setup) (sign := sign) (p := p) (view := view) (failure := failure) (allocation := allocation)
    (erased := erased) (helper := helper) (reservePeer := reservePeer) (reservePackets := reservePackets)
    snapshot.before.2.1.1.server handle (by rw [fresh]; exact preserved.1) application previous
/-- Every later recorded prestate retains the selected descriptor if its token is available; otherwise its Build cannot demand material. -/
theorem after_selected (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    {start finish : FullState} {steps : List (Step FullState)}
    (actual : Executed (full serverKid bounds actualTyped) start steps finish)
    (handle : Nat) (ready : RegistrationNativeSecretWordMessage.ServerReady)
    (stored : start.2.1.1.server.sessions[handle]? = some (some ready))
    (atom : ready.reference.kem = .atom)
    (protectedHead : ∀ key, input ready.reference = some key → inside key.head = true)
    (snapshot : Step FullState) (member : snapshot ∈ steps)
    (application : Option (Slice U8)) (previous : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((((RegistrationNativePlatformSecretWordBuild.body (n := n) setup.source view failure allocation erased helper sign
      (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer handle application).run snapshot.before.2.1.1.server).run previous)).AllQueriesSatisfy
      (fun query => match query with
        | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate
            (RegistrationNativeSecretWordMessage.eval p.candidate message)
        | .inr _ => True) := by
  obtain ⟨left, right, _recorded, prior, _called, _following⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.member_cut
      (full serverKid bounds actualTyped) actual snapshot member
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand.body_selected
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.executed_path _ prior)
    handle ready stored atom protectedHead application previous

/-- Every actual recorded Build at the selected session handle has only selected material demands, before any success requirement. -/
theorem builds_selected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before : State) (ownersEmpty : before.1.1.beacons = []) (keysEmpty : before.2.kem.1.keys = []) (initialCounter : before.1.1.parsedAccepts = 0) (initialMarker : before.2.kem.2 = none)
    (result : (A × Monitor) × (FullState × List (Step FullState)))
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∀ snapshot ∈ result.2.2, ∀ application : Option Pqxdh.Bytes,
      snapshot.query = .inl (.inr (.build designation.session application)) →
      ∀ previous : RegistrationNativePlatformBoundCompiler.PublicState Platform,
      ((((RegistrationNativePlatformSecretWordBuild.body (n := n) setup.source view failure allocation erased helper sign
        (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer designation.session (RegistrationNativeRawAdapter.application application)).run snapshot.before.2.1.1.server).run previous)).AllQueriesSatisfy
        (fun query => match query with
          | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate
              (RegistrationNativeSecretWordMessage.eval p.candidate message)
          | .inr _ => True) := by
  obtain ⟨call, left, selected, right, dataSplit, _leftEntries, _rightEntries, selectedEntry, firstEq, lastEq,
      _marker, prior, _called, following, ready, readyStored, atom, protectedHead, fresh⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady.ready_snapshot
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      drawn serverKid bounds bit work bounded before ownersEmpty keysEmpty initialCounter initialMarker result supported designation stored eligible unchanged picked
  intro snapshot member application queried previous
  rw [dataSplit, List.mem_append, List.mem_cons] at member
  rcases member with earlier | equal | later
  · exact before_selected setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKid bounds prior designation.session (by simpa only [firstEq] using fresh) snapshot earlier
      (RegistrationNativeRawAdapter.application application) previous
  · subst snapshot
    have impossible := congrArg RegistrationNativeInterface.Entry.query selectedEntry
    simp only [entry, queried] at impossible
    cases impossible
  · exact after_selected setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKid bounds following designation.session ready (by simpa only [lastEq] using readyStored) atom protectedHead
      snapshot later (RegistrationNativeRawAdapter.application application) previous

#guard_full_output_values before_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.member_cut, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions.path_preserves, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty.body_empty]
#guard_full_output_values after_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.member_cut, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand.body_selected]
#guard_full_output_values builds_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady.ready_snapshot, before_selected, after_selected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.before_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.before_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.after_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.after_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.builds_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryBuild.builds_selected
