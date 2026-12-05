-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitializedWithholding

/-! Concrete client read syntax uses the literal arbitrary-transcript read followed by readK. Optional KEM queries inside readK are distinct from further reads; exact returned-core transport supplies the general post-readK extension condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT R U : Type}

/-- A syntactic nonread query, independent of replies or any backend/world interpretation. -/
def Nonread : VQuery → Prop
  | .read _ _ => False
  | _ => True

/-- A free program whose every query is nonread contains no read tail at any depth. -/
theorem nonread_tail (work : OracleComp (VSpec Root ObsT source KemSK) R)
    (quiet : AllQueriesSatisfy work Nonread)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) R)
    (found : ReadTail work transcript request tail) : False := by
  induction found with
  | here transcript request next =>
      exact quiet.1
  | later query next answer transcript request tail found ih =>
      exact ih (quiet.2 answer)

/-- Exact dependent head/continuation inversion for actual free query syntax; no finite-state or answer injectivity condition is used. -/
theorem query_bind_eq (query other : VQuery)
    (next : (VSpec Root ObsT source KemSK).Range query → OracleComp (VSpec Root ObsT source KemSK) R)
    (after : (VSpec Root ObsT source KemSK).Range other → OracleComp (VSpec Root ObsT source KemSK) R)
    (same : OracleComp.queryBind query next = OracleComp.queryBind other after) :
    ∃ eq : query = other, eq ▸ next = after := by
  exact (PFunctor.FreeM.liftBind_inj (P := (VSpec Root ObsT source KemSK).toPFunctor) query other next after).mp same

/-- The literal readK continuation can only make its optional allowed KEM query, including None/refused cases. -/
theorem readK_nonread (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (reply : ReadReply source KemSK) :
    AllQueriesSatisfy (readK (ObsT := ObsT) refused request before reply) Nonread := by
  cases reply with
  | policy => exact allQueriesSatisfy_pure _ _
  | stopped => exact allQueriesSatisfy_pure _ _
  | value reply => exact allQueriesSatisfy_pure _ _
  | kem handle =>
      cases handle with
      | none => exact allQueriesSatisfy_pure _ _
      | some handle =>
          by_cases same : refused = some handle
          · simp only [readK, same, ↓reduceIte, pure_bind]
            exact allQueriesSatisfy_pure _ _
          · simp only [readK, same, ↓reduceIte]
            change AllQueriesSatisfy (OracleComp.queryBind (.kem handle) (fun answer =>
              pure (Option.map Secret.kem answer, { before with history :=
                RegistrationNativePlatformPublicAdapterLiveDisclosure.note request (Option.map Secret.kem answer) before.history }))) Nonread
            constructor
            · trivial
            · intro answer
              trivial

/-- Every actual read tail of ONE literal read with ANY transcript is its SAME readK continuation. Optional KEM inside that continuation cannot introduce another read. -/
theorem read_continues (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (publicTranscript transcript : List PqxdhDeploymentInterface.Entry) (requested : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK)
      (Option (Secret source KemSK) × StateG Root source KemSK))
    (found : ReadTail (OracleComp.queryBind (.read publicTranscript request) (readK (ObsT := ObsT) refused request before)) transcript requested tail) :
    ReadContinued refused id requested tail := by
  generalize same : OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) (.read publicTranscript request) (readK (ObsT := ObsT) refused request before) = work at found
  cases found with
  | here =>
      change OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) (.read publicTranscript request)
        (readK refused request before) = OracleComp.queryBind (.read transcript requested) tail at same
      obtain ⟨queryEq, nextEq⟩ := query_bind_eq _ _ _ _ same
      cases queryEq
      cases nextEq
      exact SlotClient.readK_continued refused request before
  | later query next answer found =>
      change OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) (.read publicTranscript request)
        (readK refused request before) = OracleComp.queryBind query next at same
      obtain ⟨queryEq, nextEq⟩ := query_bind_eq _ _ _ _ same
      cases queryEq
      cases nextEq
      apply False.elim
      apply nonread_tail _ (readK_nonread refused request before answer) transcript requested tail
      assumption

/-- The record client's actual readG uses its captured ledger transcript and exact same returned core. -/
theorem readG_continues (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (transcript : List PqxdhDeploymentInterface.Entry) (requested : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK)
      (Option (Secret source KemSK) × StateG Root source KemSK))
    (found : ReadTail ((readG (ObsT := ObsT) refused request).run before) transcript requested tail) :
    ReadContinued refused id requested tail :=
  read_continues refused request before before.ledger.ledger.transcript transcript requested tail found

/-- Every concrete lowG call and arbitrary adaptive low-only suffix issue only the original view/low queries. This is syntax, not a restriction on backend state changes. -/
theorem low_program_nonread (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp Low R) (before : StateG Root source KemSK) :
    AllQueriesSatisfy ((simulateQ (lowG lastOf scope) work).run before) Nonread := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      change AllQueriesSatisfy (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun view =>
        OracleComp.queryBind (.low view.parsed query) (fun result =>
          (simulateQ (lowG lastOf scope) (next result.1)).run
            (afterLowG lastOf scope query result.1 result.2 view before)))) Nonread
      exact ⟨True.intro, fun view => ⟨True.intro, fun result => ih result.1 _⟩⟩

/-- Each actual low callback retains earlier keys/flags; adaptive composition uses the SAME returned core at every continuation. -/
theorem low_program_extends (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp Low R) (before : StateG Root source KemSK)
    (result : R × StateG Root source KemSK)
    (supported : result ∈ support ((simulateQ (lowG lastOf scope) work).run before)) :
    ClientExtends before result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      have same := eq_of_mem_support_pure _ supported
      subst result
      exact SlotClient.extends_refl before
  | query_bind query next ih =>
      change result ∈ support (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK) .view (fun view =>
        OracleComp.queryBind (.low view.parsed query) (fun reply =>
          (simulateQ (lowG lastOf scope) (next reply.1)).run
            (afterLowG lastOf scope query reply.1 reply.2 view before)))) at supported
      obtain ⟨view, suffix⟩ := PFunctor.FreeM.mem_support_liftBind.mp supported
      obtain ⟨reply, returned⟩ := PFunctor.FreeM.mem_support_liftBind.mp suffix
      exact SlotClient.extends_trans before _ result.2
        (low_extends lastOf scope query reply.1 reply.2 view before) (ih reply.1 _ returned)

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The literal ledger branch's private transcript update adds no read query. -/
theorem ledger_low_nonread (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG Root source KemSK) :
    AllQueriesSatisfy ((ledgerLowG lastOf crypto serverKid bounds query).run before) Nonread := by
  change AllQueriesSatisfy (((simulateQ (lowG lastOf (scopeG query before))
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run before.ledger)).run before) >>= fun result =>
      pure (result.1.1, { result.2 with ledger := result.1.2 })) Nonread
  exact allQueriesSatisfy_bind (low_program_nonread lastOf (scopeG query before) _ before)
    (fun _ => allQueriesSatisfy_pure _ _)

/-- The actual ledger result commits only its ledger field over the SAME returned core and retains every earlier key/flag. -/
theorem ledger_low_extends (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG Root source KemSK)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × StateG Root source KemSK)
    (supported : result ∈ support ((ledgerLowG lastOf crypto serverKid bounds query).run before)) :
    ClientExtends before result.2 := by
  change result ∈ support (((simulateQ (lowG lastOf (scopeG query before))
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run before.ledger)).run before) >>= fun reached =>
      pure (reached.1.1, { reached.2 with ledger := reached.1.2 })) at supported
  obtain ⟨reached, actual, returned⟩ := mem_support_bind_peel _ _ supported
  have same := eq_of_mem_support_pure _ returned
  subst result
  exact low_program_extends lastOf (scopeG query before) _ before reached actual

/-- Every actual record-client read tail satisfies the GENERAL post-readK extension law through exact returned-core transport. -/
theorem ledger_read (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK) (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × StateG Root source KemSK))
    (found : ReadTail ((ledgerG lastOf crypto serverKid bounds refused query).run before) transcript request tail) :
    ReadContinued refused id request tail := by
  cases query with
  | inl query => exact False.elim (nonread_tail _ (ledger_low_nonread lastOf crypto serverKid bounds query before) transcript request tail found)
  | inr requested => exact readG_continues refused requested before transcript request tail found

/-- Every literal record-client query retains prior material disclosures and the sticky flag, including optional/refused KEM. -/
theorem ledger_extends (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × StateG Root source KemSK)
    (supported : result ∈ support ((ledgerG lastOf crypto serverKid bounds refused query).run before)) :
    ClientExtends before result.2 := by
  cases query with
  | inl query => exact ledger_low_extends lastOf crypto serverKid bounds query before result supported
  | inr request =>
      change result ∈ support (OracleComp.queryBind (spec := VSpec Root ObsT source KemSK)
        (.read before.ledger.ledger.transcript request) (readK refused request before)) at supported
      obtain ⟨reply, actual⟩ := PFunctor.FreeM.mem_support_liftBind.mp supported
      exact ReadHistory.readK_extends refused request before reply result actual

/-- The pure sticky-flag gate; any other original event data can remain in the separate private gate. -/
def client_ok {A : Type} (result : A × StateG Root source KemSK) : Bool := !result.2.flag

/-- Exact material-key candidates from the actual known core history, preserving aliases by their byte value. -/
noncomputable def client_candidates {A : Type} (result : A × StateG Root source KemSK) : List CtxRomAuth.CtxKey :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] result.2.history).map RawCtxSelectedQueryTrace.rootVector

/-- A concrete instance for the literal record ledgerG: both operational laws and pure history/flag laws are internally derived, with no caller read/core/backend certificate. -/
theorem ledger_client {A : Type} (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :
    SlotClient (ledgerG (source := source) (KemSK := KemSK) lastOf crypto serverKid bounds refused) id refused
      (client_ok (A := A)) client_candidates := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ledger_read lastOf crypto serverKid bounds refused
  · exact ledger_extends lastOf crypto serverKid bounds refused
  · intro result accepted
    cases flagged : result.2.flag <;> simp_all [client_ok]
  · intro result value present
    exact List.mem_map.mpr ⟨value, present, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.Nonread' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.Nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.nonread_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.nonread_tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.query_bind_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.query_bind_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readK_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readK_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.read_continues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.read_continues

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readG_continues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readG_continues

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_ok

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_candidates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.nonread_tail includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadTail.rec]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.query_bind_eq includes [
  PFunctor.FreeM.liftBind_inj]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readK_nonread includes [
  OracleComp.allQueriesSatisfy_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.read_continues includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.query_bind_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readK_nonread,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.readK_continued]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readG_continues includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.read_continues]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_nonread includes [
  OracleComp.inductionOn]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_nonread includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_nonread,
  OracleComp.allQueriesSatisfy_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.low_program_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_read includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.readG_continues,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_nonread]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_low_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_ok includes [
  Bool.not]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.client_candidates includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known,
  BeaconcryptCore.Computational.RawCtxSelectedQueryTrace.rootVector]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_read,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ClientReadSyntax.ledger_extends]
