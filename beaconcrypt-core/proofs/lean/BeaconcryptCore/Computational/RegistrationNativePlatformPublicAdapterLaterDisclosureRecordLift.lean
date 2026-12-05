-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeRecordBounds
/-! Record-lift side conditions for the post-extended World programs of the archival later-disclosure experiment, and the record hop of the later-disclosure skeleton instantiated at those programs.

The record hop `LaterDisclosureSkeleton.record_hop` replaces real record keys by random ones for a World client `work t` once `LaterDisclosureSkeleton.RecordHyp` holds: the client respects the record part of the budget and its record schedule has a bill in every CTX cost category. This module discharges `RecordHyp` for every World client of the form "first-phase World prefix, then the archival post step" from first-phase certificates only. A first-phase adversary within its budget gives the record certificate of the unchanged gated native program (`first_records`, through the existing `GatedNativeRecordBounds.program`), hence of the post-extended program (`records_later`), because the post phase issues no record request. Each CTX category bill grows exactly by the post bill: `billLater firstBill postCaps kind = firstBill kind + postBill postCaps kind` (`bill_later`, `billed_later`). The prefix may be any World program (for example a startup step followed by the gated program), so `recordHyp_later` covers the archival World clients of later work packages, and `recordHyp_program` is the instance at the plain post-extended program. `record_hop_later` and `app_record_hop_later` are the resulting LR and APP record hops, with the existing record loss `LaterDisclosureSkeleton.recordLoss` (respectively `appRecordLoss`) at the later bill. These are resource facts and instantiations of an existing reduction; no new assumption is introduced, and the only premise of the hops besides the resource certificates is the existing source key-schedule correctness `SourceFullCorrect`. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift
open RegistrationNativeEntropyInterface (Environment)
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
open PqxdhRecordLiftCtxBills (worldBill)
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativeRecordPackage (client ctx)
local notation "PostSpec" => RegistrationNativePlatformPublicAdapterArchivalPost.Spec
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire

variable {n : Nat} {E Failure Value Out Reader Response : Type}

/-! ### Record certificates -/

/-- The unchanged Mode P gated native program of a first-phase adversary within its budget respects the record part of that budget. -/
theorem first_records (budget : PqxdhDeploymentInterface.Budget) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (respects : RegistrationNativeInterface.Respects budget work)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E) :
    PqxdhRecordLiftLaterWorlds.RecordBounded budget (client
      (RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec serverKid bounds
        PqxdhDeploymentInterface.Mode.P work created initial)) := by
  intro kind
  apply CborRecordWorldClient.client_bound
  rw [isQueryBoundP_map_iff]
  exact RegistrationNativePlatformGatedNativeRecordBounds.program env reserve crypto codec serverKid bounds
    PqxdhDeploymentInterface.Mode.P budget work respects created initial kind

/-- The post-extended gated program of a first-phase adversary within its budget respects the record part of that budget, for every adaptive post continuation. -/
theorem records_later (budget : PqxdhDeploymentInterface.Budget) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (respects : RegistrationNativeInterface.Respects budget work)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out) :
    PqxdhRecordLiftLaterWorlds.RecordBounded budget (client
      (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program env reserve crypto codec serverKid
        bounds work created initial hmac continuation)) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.records_of_first budget env reserve crypto codec
    serverKid bounds work created initial hmac continuation
    (first_records budget env reserve crypto codec serverKid bounds work respects created initial)

/-! ### Category bills -/

/-- The later bill: the first-phase bill plus the post bill of the post caps, in every CTX category. -/
def billLater (firstBill : BudgetKind → Nat) (postCaps : Fin 3 → Nat) (kind : BudgetKind) : Nat :=
  firstBill kind + RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill postCaps kind

/-- The later bill is the first-phase bill plus the post bill. -/
theorem bill_later (firstBill : BudgetKind → Nat) (postCaps : Fin 3 → Nat) (kind : BudgetKind) :
    billLater firstBill postCaps kind =
      firstBill kind + RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill postCaps kind := rfl

/-- After any World prefix with scheduled category bills `firstBill`, the archival post step of a continuation within the post caps gives scheduled category bills `billLater firstBill postCaps`. -/
theorem billed_postStep (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (first : OracleComp (WorldSpec n) (Outcome E Value))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out)
    (postCaps : Fin 3 → Nat)
    (bounded : ∀ value state,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (continuation value state))
    (firstBill : BudgetKind → Nat)
    (billed : ∀ kind, Weighted (categoryCost kind)
      (PqxdhRecordLiftProtocol.schedule decode route (client first) control) (firstBill kind)) :
    ∀ kind, Weighted (categoryCost kind)
      (PqxdhRecordLiftProtocol.schedule decode route (client (first >>=
        RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation)) control)
      (billLater firstBill postCaps kind) := fun kind =>
  RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.bills_of_bind decode route control kind first
    (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation) (firstBill kind)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill postCaps kind)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_weighted hmac postCaps continuation
      bounded kind)
    (billed kind)

/-- The post-extended gated program has scheduled category bills `billLater firstBill postCaps` whenever the unchanged first gated program has scheduled category bills `firstBill`. -/
theorem billed_later (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (env : Environment n E)
    (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (codec : Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (continuation : Value → E → OracleComp PostSpec Out)
    (postCaps : Fin 3 → Nat)
    (bounded : ∀ value state,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (continuation value state))
    (firstBill : BudgetKind → Nat)
    (billed : ∀ kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (client (RegistrationNativePlatformGatedNativeEntropy.program env reserve crypto codec serverKid bounds
        PqxdhDeploymentInterface.Mode.P work created initial)) control) (firstBill kind)) :
    ∀ kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (client (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program env reserve crypto codec
        serverKid bounds work created initial hmac continuation)) control)
      (billLater firstBill postCaps kind) :=
  billed_postStep decode route control _ hmac continuation postCaps bounded firstBill billed

/-! ### The skeleton's record side conditions -/

section Hyp
variable {EA : Type} {size : Nat} (budget : PqxdhDeploymentInterface.Budget)
variable (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)

/-- `RecordHyp` for any per-target World prefix followed by a record-free continuation with encoded World bill `extra`: the bill is the prefix bill plus `extra`. -/
theorem recordHyp_of_bind {Value' : Type} (first : Target budget → OracleComp (WorldSpec size) (Outcome EA Value))
    (next : Target budget → Outcome EA Value → OracleComp (WorldSpec size) (Outcome EA (Value' × Out)))
    (firstBill extra : Target budget → BudgetKind → Nat)
    (free : ∀ target kind outcome,
      (next target outcome).IsQueryBoundP (PqxdhRecordLiftBudget.WorldRecord kind) 0)
    (continued : ∀ target kind outcome,
      Weighted (worldBill kind) (RegistrationNativeRecordPackage.encode <$> next target outcome) (extra target kind))
    (records : ∀ target, PqxdhRecordLiftLaterWorlds.RecordBounded budget (client (first target)))
    (billed : ∀ target kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule codec.frameRead route
      (client (first target)) PqxdhRecordLiftProtocol.initialControl) (firstBill target kind)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.RecordHyp budget codec route
      (fun target => first target >>= next target) (fun target kind => firstBill target kind + extra target kind) :=
  fun target =>
    ⟨RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.records_of_bind budget (first target)
        (next target) (free target) (records target),
      fun kind => RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.bills_of_bind codec.frameRead
        route PqxdhRecordLiftProtocol.initialControl kind (first target) (next target) (firstBill target kind)
        (extra target kind) (continued target kind) (billed target kind)⟩

/-- `RecordHyp` for the archival post step after any per-target World prefix: from the prefix's record certificate and category bills and the post caps, with the later bill `billLater (firstBill target) (postCaps target)`. -/
theorem recordHyp_later (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first : Target budget → OracleComp (WorldSpec size) (Outcome EA Value))
    (continuation : Target budget → Value → EA → OracleComp PostSpec Out) (postCaps : Target budget → Fin 3 → Nat)
    (bounded : ∀ target value state,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects (postCaps target) (continuation target value state))
    (firstBill : Target budget → BudgetKind → Nat)
    (records : ∀ target, PqxdhRecordLiftLaterWorlds.RecordBounded budget (client (first target)))
    (billed : ∀ target kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule codec.frameRead route
      (client (first target)) PqxdhRecordLiftProtocol.initialControl) (firstBill target kind)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.RecordHyp budget codec route
      (fun target => first target >>=
        RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac (continuation target))
      (fun target => billLater (firstBill target) (postCaps target)) :=
  recordHyp_of_bind budget codec route first
    (fun target => RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac (continuation target))
    firstBill (fun target => RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill (postCaps target))
    (fun target kind => RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_record_bound hmac
      (continuation target) kind)
    (fun target kind => RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_weighted hmac
      (postCaps target) (continuation target) (bounded target) kind)
    records billed

/-- `RecordHyp` for the plain post-extended gated program at every target: from first-phase adversaries within the budget, continuations within the post caps, and the category bills of the unchanged first gated programs. -/
theorem recordHyp_program {ProgramReader ProgramResponse : Type} (env : Target budget → Environment size EA)
    (reserve : Target budget → Nat → StateT EA ProbComp (core.result.Result Unit Failure))
    (crypto : Pqxdh.Crypto) (programCodec : Codec ProgramReader ProgramResponse) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : Target budget → OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (respects : ∀ target, RegistrationNativeInterface.Respects budget (work target))
    (created : Target budget → PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (initial : Target budget → EA) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Target budget → Value → EA → OracleComp PostSpec Out) (postCaps : Target budget → Fin 3 → Nat)
    (bounded : ∀ target value state,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects (postCaps target) (continuation target value state))
    (firstBill : Target budget → BudgetKind → Nat)
    (billed : ∀ target kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule codec.frameRead route
      (client (RegistrationNativePlatformGatedNativeEntropy.program (env target) (reserve target) crypto programCodec
        serverKid bounds PqxdhDeploymentInterface.Mode.P (work target) (created target) (initial target)))
      PqxdhRecordLiftProtocol.initialControl) (firstBill target kind)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.RecordHyp budget codec route
      (fun target => RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program (env target)
        (reserve target) crypto programCodec serverKid bounds (work target) (created target) (initial target) hmac
        (continuation target))
      (fun target => billLater (firstBill target) (postCaps target)) :=
  recordHyp_later budget codec route hmac
    (fun target => RegistrationNativePlatformGatedNativeEntropy.program (env target) (reserve target) crypto
      programCodec serverKid bounds PqxdhDeploymentInterface.Mode.P (work target) (created target) (initial target))
    continuation postCaps bounded firstBill
    (fun target => first_records budget (env target) (reserve target) crypto programCodec serverKid bounds (work target)
      (respects target) (created target) (initial target))
    billed
end Hyp

/-! ### The record hops at the post-extended World clients -/

section Hops
variable {I KemSK EA : Type} {base : OracleSpec I} {size : Nat}
variable (setup : Setup base KemSK) (serverKeyId : U64) (budget : PqxdhDeploymentInterface.Budget)
variable (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (first : Target budget → OracleComp (WorldSpec size) (Outcome EA Value))
variable (continuation : Target budget → Value → EA → OracleComp PostSpec Out) (postCaps : Target budget → Fin 3 → Nat)
variable (firstBill : Target budget → BudgetKind → Nat)
local notation "later" => fun target => first target >>=
  RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac (continuation target)
local notation "laterBill" => fun target => billLater (firstBill target) (postCaps target)

/-- The LR record hop at the post-extended World client (any first-phase prefix, then the archival post step), proved from the first-phase record certificate and bills and the post caps; the loss is the skeleton's record loss at the later bill. -/
theorem record_hop_later (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ target value state,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects (postCaps target) (continuation target value state))
    (records : ∀ target, PqxdhRecordLiftLaterWorlds.RecordBounded budget (client (first target)))
    (billed : ∀ target kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule codec.frameRead route
      (client (first target)) PqxdhRecordLiftProtocol.initialControl) (firstBill target kind))
    (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget
        filter guess target winning <$> RegistrationNativeRecordViewCrypto.real setup codec route ((later) target)).boolDistance
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess
        target winning <$> ctx (fun _ => .random) setup codec route ((later) target))) ≤
      RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.recordLoss setup serverKeyId budget codec route
        fallback (later) (laterBill) filter guess target winning :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.record_hop setup serverKeyId budget codec route fallback
    (later) (laterBill) filter guess correct
    (recordHyp_later budget codec route hmac first continuation postCaps bounded firstBill records billed) target winning

/-- The APP record hop at the post-extended World client, with the same side conditions as `record_hop_later`; the loss is the skeleton's APP record loss at the later bill. -/
theorem app_record_hop_later (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ target value state,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects (postCaps target) (continuation target value state))
    (records : ∀ target, PqxdhRecordLiftLaterWorlds.RecordBounded budget (client (first target)))
    (billed : ∀ target kind, Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule codec.frameRead route
      (client (first target)) PqxdhRecordLiftProtocol.initialControl) (firstBill target kind))
    (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim
        target winning <$> RegistrationNativeRecordViewCrypto.real setup codec route ((later) target)).boolDistance
      (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target
        winning <$> ctx (fun _ => .random) setup codec route ((later) target))) ≤
      RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss setup serverKeyId budget codec route
        fallback (later) (laterBill) claim target winning :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.app_record_hop setup serverKeyId budget codec route
    fallback (later) (laterBill) claim correct
    (recordHyp_later budget codec route hmac first continuation postCaps bounded firstBill records billed) target winning
end Hops

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.first_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.first_records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.records_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.records_later

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.billLater' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.billLater

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.bill_later' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.bill_later

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.billed_postStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.billed_postStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.billed_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.billed_later

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.recordHyp_of_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.recordHyp_of_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.recordHyp_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.recordHyp_later

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.recordHyp_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.recordHyp_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.record_hop_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.record_hop_later

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.app_record_hop_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift.app_record_hop_later
