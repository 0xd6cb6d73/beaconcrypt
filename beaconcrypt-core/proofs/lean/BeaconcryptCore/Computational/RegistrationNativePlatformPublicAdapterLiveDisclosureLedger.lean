-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile
/-! The original complete secrecy ledger and original observation mode are preserved while selected live reads are forwarded to the same source dispatcher. Test/fresh operations use their original source draws and sends; a live-read reply changes no ledger field. This compiler introduces disclosure capability, not a cryptographic reduction or a secrecy assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
variable {source : RegistrationNativeMldsa.Source} {KemSK Reader Response A : Type}

abbrev Spec (mode : PqxdhDeploymentInterface.Mode) :=
  RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode +
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec +
  RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

/-- This is exactly the original mode adapter, including the original mode-P public receive projection. -/
def upper : (mode : PqxdhDeploymentInterface.Mode) →
    QueryImpl (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) (OracleComp RegistrationNativeInterface.FullSpec)
  | .O => RegistrationNativePlatformPublicAdapterInterface.modeAdapter .O
  | .P => RegistrationNativeInterface.observeFull ∘ₛ RegistrationNativePlatformPublicAdapterInterface.modeAdapter .P

theorem upper_program (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) A) :
    simulateQ (upper mode) work = RegistrationNativeInterface.asModeO mode
      (RegistrationNativePlatformPublicAdapterInterface.compile mode work) := by
  cases mode with
  | O => rfl
  | P => exact QueryImpl.simulateQ_compose _ _ _

noncomputable def originalHandler (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode)
      (StateT RegistrationNativeLedger.State (OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec)) :=
  (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
    (RegistrationNativeLedger.handler crypto codec serverKid bounds)) ∘ₛ upper mode

/-- Stateful per-query compilation recovers the complete original ledger compiler, not a reinitialized ledger at each command. -/
theorem original_program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) A) :
    (simulateQ (originalHandler crypto codec serverKid bounds mode) work).run RegistrationNativeLedger.empty =
      RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKid bounds mode work := by
  rw [originalHandler, QueryImpl.simulateQ_compose, upper_program,
    ← QueryImpl.simulateQ_mapStateTBase_run]
  rfl

noncomputable def handler (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode)
      (StateT RegistrationNativeLedger.State (OracleComp (LowSpec (source := source) (KemSK := KemSK))))
  | .inl query => fun ledger => simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec)
      ((originalHandler crypto codec serverKid bounds mode query).run ledger)
  | .inr request => fun ledger => (fun reply => (reply, ledger)) <$>
      ((LowSpec (source := source) (KemSK := KemSK)).query (.inr request) :
        OracleComp (LowSpec (source := source) (KemSK := KemSK)) _)

noncomputable def program (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A) :
    OracleComp (LowSpec (source := source) (KemSK := KemSK)) (A × RegistrationNativeLedger.State) :=
  (simulateQ (handler crypto codec serverKid bounds mode) work).run RegistrationNativeLedger.empty

/-- A live read forwards exactly one requested source read and preserves the complete ordinary ledger. -/
theorem read_step (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (ledger : RegistrationNativeLedger.State) :
    (handler (source := source) (KemSK := KemSK) crypto codec serverKid bounds mode (.inr request)).run ledger =
      (fun reply => (reply, ledger)) <$> ((LowSpec (source := source) (KemSK := KemSK)).query (.inr request) :
        OracleComp (LowSpec (source := source) (KemSK := KemSK)) _) := rfl

/-- Original clients can be embedded without any live-read calls. -/
def embed (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode)
      (OracleComp (Spec (source := source) (KemSK := KemSK) mode)) :=
  fun query => (Spec (source := source) (KemSK := KemSK) mode).query (.inl query)

private theorem handler_embed (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) :
    handler (source := source) (KemSK := KemSK) crypto codec serverKid bounds mode ∘ₛ embed mode =
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec).mapStateTBase
        (originalHandler crypto codec serverKid bounds mode) := by
  funext query ledger
  rw [QueryImpl.apply_compose, embed, simulateQ_spec_query]
  rfl

/-- The compiled no-disclosure program is the literal embedded original complete ledger program. -/
theorem program_no_disclosure (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) A) :
    program crypto codec serverKid bounds mode (simulateQ (embed (source := source) (KemSK := KemSK) mode) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec)
        (RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKid bounds mode work) := by
  unfold program
  rw [← QueryImpl.simulateQ_compose, handler_embed, ← QueryImpl.simulateQ_mapStateTBase_run, original_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.original_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.original_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.read_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program_no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program_no_disclosure
