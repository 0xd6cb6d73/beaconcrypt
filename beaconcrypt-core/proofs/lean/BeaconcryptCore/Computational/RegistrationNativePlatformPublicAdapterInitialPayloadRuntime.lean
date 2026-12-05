-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift
/-! Generic initial-payload handlers retain complete source callback outcomes; InitialPayloadExecution instantiates them with the actual current initialized source dispatcher. Its selected Build input and every application result stay in private instrumentation. The pre-Build receipt lives below RustT so later source failure cannot erase it. The exact receive results remain in the private source log; Private.application also retains Finish outputs. This sibling extends the original production-command Spec and does not yet compose the analysis-only ordinary-record test/fresh services. Dispatch is a frozen source receipt, not a proved honest-target event J. This module supplies source instrumentation, not a plaintext-confidentiality theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec SourceSpec OrdinarySpec Admissible Entry project)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects M)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}

/-- Eligibility inputs precede payload-dependent execution and contain no chosen bit or chosen application bytes. -/
structure Target (R :Type) where
  session :Nat
  length :Nat
  before :Objects R
  publicBefore :List Entry

structure Dispatch (R :Type) where
  session :Nat
  left :Slice U8
  right :Slice U8
  bit :Bool
  before :Objects R
  publicBefore :List Entry

def Dispatch.target (receipt :Dispatch R) :Target R :=
  ⟨receipt.session,receipt.left.length,receipt.before,receipt.publicBefore⟩

structure Private (R :Type) where
  selected :Option (Dispatch R) :=none
  application :List (Nat×Option Pqxdh.Bytes) :=[]
  transcript :List Entry :=[]

abbrev Platform (R P :Type) :=P×Private R

/-- Reading private instrumentation does not expose it through the adversary oracle. -/
def inspect (read :Private R→A) :M n KemSK R (Platform R P) A :=
  fun objects=>⟨fun backend=>pure (.ok (read backend.2.2,objects),backend)⟩

def dispatch (session :Nat) (left right :Slice U8) (bit :Bool) :Objects R→Private R→Private R :=
  fun before trace=>{trace with selected:=some ⟨session,left,right,bit,before,trace.transcript⟩}

def record (entry :Entry) :Objects R→Private R→Private R :=
  fun _ trace=>{trace with transcript:=trace.transcript++[entry]}

def applicationReply : (query :SourceSpec.Domain)→SourceSpec.Range query→List (Nat×Option Pqxdh.Bytes)
  | .inr (.finish owner _),actual=>[(owner,actual)]
  | _,_=>[]

def recordOrdinary (query :OrdinarySpec.Domain) (actual :SourceSpec.Range query) :Objects R→Private R→Private R :=
  fun _ trace=>{trace with
    application:=trace.application++applicationReply query actual
    transcript:=trace.transcript++[⟨.inl query,project query actual⟩]}

noncomputable def observedSource
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R P)) :
    QueryImpl OrdinarySpec (M n KemSK R P) :=
  fun query=>project query <$>source (.inl query)

/-- Forwarding uses every original operand, including None versus Some empty on ordinary Build. -/
noncomputable def ordinary
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (query :OrdinarySpec.Domain) :M n KemSK R (Platform R P) (OrdinarySpec.Range query) :=
  RegistrationNativePlatformPublicAdapterTraceLift.observe (source (.inl query))
    (recordOrdinary query) (project query)

/-- Removing private application observations preserves exactly the source command under the named reply projection. -/
theorem ordinary_erase
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (query :OrdinarySpec.Domain)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
        RegistrationNativePlatformPublicAdapterSourceRuntime.run (ordinary source query) before=
      RegistrationNativePlatformPublicAdapterSourceRuntime.run (project query <$>source (.inl query))
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  (RegistrationNativePlatformPublicAdapterTraceLift.observe_erase _ _ _ _).trans
    (RegistrationNativePlatformPublicAdapterTraceLift.run_map _ _ _).symm

/-- No-challenge adaptive clients recover the exact current source with private-application observation; secret-dependent clients are not projected into an identical original adversary. -/
theorem program_no_challenge
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (work :OracleComp OrdinarySpec A)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R P)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
        RegistrationNativePlatformPublicAdapterSourceRuntime.run (simulateQ (ordinary source) work) before=
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (observedSource source) work)
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.program (ordinary source)
    (observedSource source) (ordinary_erase source) work before

/-- This is the selected Build operation before its public reply is logged. The annotation precedes all actual source branches. -/
noncomputable def selectedBuild
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (bit :Bool) (session :Nat) (left right :Slice U8) :
    M n KemSK R (Platform R P) (Option PqxdhServerRegistrationPublication.Response) :=do
  RegistrationNativePlatformPublicAdapterTraceLift.annotate (dispatch session left right bit)
  RegistrationNativePlatformPublicAdapterTraceLift.lift
    (source (.inl (.inr (.build session (some (if bit then right else left))))))

/-- The exact physical Build outcome is retained, with its pre-Build challenge witness on every outcome. -/
theorem selectedBuild_run
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R P)) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.run (selectedBuild source bit session left right) before =
      (fun result=>(result.1,result.2.1,result.2.2,
        dispatch session left right bit (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2)) <$>
        RegistrationNativePlatformPublicAdapterSourceRuntime.run
          (source (.inl (.inr (.build session (some (if bit then right else left))))))
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift _ _ _

/-- A public selector supplies both alternatives. No honest-target or secret-key test controls dispatch. -/
noncomputable def challenge
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (bit :Bool) (session :Nat) (left right :Slice U8) :
    M n KemSK R (Platform R P) (Option PqxdhServerRegistrationPublication.Response) :=do
  let used←inspect (fun trace=>trace.selected.isSome)
  if !used ∧Admissible left right then
    let reply←selectedBuild source bit session left right
    RegistrationNativePlatformPublicAdapterTraceLift.annotate
      (record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply))
    pure reply
  else
    RegistrationNativePlatformPublicAdapterTraceLift.annotate
      (record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none))
    pure none

noncomputable def interpreter
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (M n KemSK R P))
    (bit :Bool) :QueryImpl Spec (M n KemSK R (Platform R P))
  | .inl query=>ordinary source query
  | .inr (.build session left right)=>challenge source bit session left right

theorem inspect_run (read :Private R→A)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R P)) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.run (inspect read) before=
      pure (.ok (read before.backend.2.2,RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),before.backend) :=rfl

/-- Invalid or repeated challenges do not execute any source callback or mutate source objects/backend; their refusal is still logged. -/
theorem challenge_refused
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R P))
    (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R P))
    (rejected :¬(!before.backend.2.2.selected.isSome ∧Admissible left right)) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.run (challenge source bit session left right) before=
      pure (.ok (none,RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        before.backend.1,before.backend.2.1,
        record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none)
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) :=by
  unfold challenge
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,inspect_run,pure_bind]
  dsimp only
  rw [ite_eq_right rejected]
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
    RegistrationNativePlatformPublicAdapterTraceLift.run_annotate,pure_bind]
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure]
  rfl

/-- An admitted challenge preserves the pre-Build witness through every actual source outcome, appending the public response only when the source returns. -/
theorem challenge_admitted
    (source :QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK R P))
    (bit :Bool) (session :Nat) (left right :Slice U8)
    (before :RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform R P))
    (admitted :!before.backend.2.2.selected.isSome ∧Admissible left right) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.run (challenge source bit session left right) before=
      (fun result=>
        let frozen:=dispatch session left right bit (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2
        match result.1 with
        | .ok (reply,after)=>(.ok (reply,after),result.2.1,result.2.2,
            record (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply) after frozen)
        | .fail error=>(.fail error,result.2.1,result.2.2,frozen)
        | .div=>(.div,result.2.1,result.2.2,frozen)) <$>
        RegistrationNativePlatformPublicAdapterSourceRuntime.run
          (source (.inl (.inr (.build session (some (if bit then right else left))))))
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=by
  unfold challenge
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,inspect_run,pure_bind]
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.join_objects,ite_eq_left admitted]
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,selectedBuild_run,bind_map_left,
    map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨result,backend⟩
  cases result with
  | fail error=>rfl
  | div=>rfl
  | ok pair=>
    rcases pair with ⟨reply,after⟩
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate,pure_bind]
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure]
    rfl

/-- Dispatch has no public input selected from the hidden bit. -/
theorem dispatch_public (session :Nat) (left right :Slice U8) (bit :Bool)
    (before :Objects R) (trace :Private R) :
    (dispatch session left right bit before trace).transcript=trace.transcript :=rfl

/-- The source eligibility snapshot does not change with the hidden choice. -/
theorem dispatch_target (session :Nat) (left right :Slice U8) (first second :Bool)
    (before :Objects R) (trace :Private R) :
    (dispatch session left right first before trace).selected.map Dispatch.target=
      (dispatch session left right second before trace).selected.map Dispatch.target :=rfl

/-- Public logging cannot mutate the pre-execution challenge witness. -/
theorem record_selected (entry :Entry) (before :Objects R) (trace :Private R) :
    (record entry before trace).selected=trace.selected :=rfl

theorem dispatch_token (session :Nat) (left right :Slice U8) (bit :Bool)
    (before :Objects R) (trace :Private R) :
    ((dispatch session left right bit before trace).selected.map
      (fun receipt=>receipt.before.tokens receipt.session))=some (before.tokens session) :=rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.ordinary_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.program_no_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.program_no_challenge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.selectedBuild_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.selectedBuild_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch_public
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch_target
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.record_selected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch_token

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.inspect_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.inspect_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted
