-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatNative

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true

/-! The accepted Ghost taps with only their execution slot choice parameterized. The original D2 notes, early Finish note, most-recent log order, startup and all source outcomes remain literal. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec Slot coinLift)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeEntropyInterface (Environment)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

section Family
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The slot-parameterized Finish leaf handler (`finishHandler` at `hide`) on the log-extended entry state, logging the ready query through `finishNote`. -/
noncomputable def ghostFinishHandlerWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (State n mlSource KemSK P × Log n) (Env n)) := fun query =>
  tap (finishHandler hide hmac old setup wire index packet query) fun before _ log => finishNote index before query log

/-- The slot-parameterized Finish callback (`finish` at `hide`) under `ghostFinishHandlerWith`. -/
noncomputable def ghostFinishWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (State n mlSource KemSK P × Log n) (Env n) (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (ghostFinishHandlerWith hide hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

/-- The slot-parameterized decorated template service: `templateService` at `hide` on the log-extended entry state; Build is logged through `buildNote`, Finish runs `ghostFinishWith`, every other query keeps the log. -/
noncomputable def ghostTemplateWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (State n mlSource KemSK P × Log n) (Env n))
  | .inl (ordinal, .inl (.inr (.build session payload))) =>
      tap (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper hide selectedAccept
        (.inl (ordinal, .inl (.inr (.build session payload)))))
        fun before reply log => buildNote session before reply log
  | .inl (ordinal, .inl (.inr (.finish owner raw))) => RegistrationNativeRawAdapter.resultOption <$>
      ghostFinishWith hide setup.hmac
        (agreementBeacon setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish owner raw))))))
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
  | query => tap (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query)
        fun _ _ log => log


omit primitive in
private theorem ghost_map_erasure {σ τ A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (proj : σ → τ) (observe : A → B) (left : StateT σ m A) (right : StateT τ m A) (before : σ)
    (erased : Prod.map id proj <$> left.run before = right.run (proj before)) :
    Prod.map id proj <$> (observe <$> left).run before = (observe <$> right).run (proj before) := by
  simp only [StateT.run_map]
  rw [← erased, Functor.map_map, Functor.map_map]
  rfl

omit primitive in
private theorem ghostFinishWith_erase (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostFinishWith hide hmac old setup wire index packet).run s =
      (finish hide hmac old setup wire index packet).run s.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun _ state => tap_erase _ _ state) _ s

private theorem ghostTemplateWith_erase (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (s : State n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostTemplateWith setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run s =
      (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query).run s.1 := by
  rcases query with ⟨ordinal, low⟩ | other
  · rcases low with (coin | command) | refused
    · simp only [ghostTemplateWith]
      exact tap_erase _ _ s
    · cases command with
      | finish owner raw =>
        simp only [ghostTemplateWith]
        let old := agreementBeacon (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish owner raw)))))
        let wire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
        let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)
        exact ghost_map_erasure Prod.fst RegistrationNativeRawAdapter.resultOption
          (ghostFinishWith hide setup.hmac old setup wire owner packet)
          (finish hide setup.hmac old setup wire owner packet) s
          (ghostFinishWith_erase hide setup.hmac old setup wire owner packet s)
      | create edPin mlPin keyId | bundle index | accept raw | build session payload | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
        simp only [ghostTemplateWith]
        exact tap_erase _ _ s
    · cases refused <;> simp only [ghostTemplateWith] <;> exact tap_erase _ _ s
  · cases other <;> simp only [ghostTemplateWith] <;> exact tap_erase _ _ s

end Family

section Step
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- Mirror of `serviceA` at the chosen slot rule with `ghostTemplateWith`. -/
noncomputable def ghostServiceAWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (EA n mlSource KemSK P × Log n) (Env n)) := fun query s =>
  ghostZoom (ghostTemplateWith setup checks representation s.1.created selected prepared.pairs prepared.publicKey prepared.challenge
    writer credential view failure allocation reserveRegistration reservePeer erased helper hide selectedAccept query) s

/-- Mirror of `annotatedA` with `ghostServiceAWith`; the archive capture acts on the environment coordinate. -/
noncomputable def ghostAnnotatedWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (StateT (EA n mlSource KemSK P × Log n) (Env n)) :=
  fun query => do
    let before ← (·.1.entry) <$> get
    let reply ← ghostServiceAWith setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper hide selected prepared selectedAccept (.inl (before.parsedAccepts, query))
    let after ← (·.1.entry) <$> get
    modify fun s => ({ s.1 with archive := s.1.archive ++ fields s.1.created (native zeroRoots before) ++
      (fields s.1.created (native zeroRoots after) ++ ephemeral (native zeroRoots after)) }, s.2)
    pure reply

/-- Mirror of `stepA` with `ghostAnnotatedWith`. -/
noncomputable def ghostStepWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    QueryImpl RegistrationNativeEntropyInterface.EnvSpec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EnvEffects n))) := fun command =>
  simulateQ (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper hide selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))

/-- Mirror of `envA` (with no startup, as `envOf`) with `ghostStepWith`. -/
noncomputable def ghostEnvWith (hide : State n mlSource KemSK P → Key → Option (Slot n)) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    Environment n (EA n mlSource KemSK P × Log n) :=
  ⟨pure none, ghostStepWith setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper hide selectedAccept selected prepared⟩


private theorem ghostServiceAWith_erase (hidden : Bool) (selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostServiceAWith setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper (slotOf hidden) selected prepared selectedAccept query).run s =
      (serviceA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper hidden selected prepared selectedAccept query).run s.1 :=
  ghostZoom_erase _ _ (fun state => ghostTemplateWith_erase setup checks representation s.1.created selected prepared.pairs
    prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased
    helper (slotOf hidden) selectedAccept query state) s

private theorem ghostAnnotatedWith_erase (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostAnnotatedWith setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper (slotOf hidden) selectedAccept selected prepared query).run s =
      (annotatedA setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper hidden selectedAccept selected prepared query).run s.1 := by
  simp only [ghostAnnotatedWith, annotatedA, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify,
    pure_bind, map_pure, bind_pure_comp]
  rw [← ghostServiceAWith_erase, Functor.map_map, Functor.map_map]
  rfl

private theorem ghostStepWith_erase (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvSpec.Domain) (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostStepWith setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper (slotOf hidden) selectedAccept selected prepared command).run s =
      (stepA setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper hidden selectedAccept selected prepared command).run s.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun query state => ghostAnnotatedWith_erase setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query state) _ s

end Step


section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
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

/-- The configured decorated environment at an arbitrary execution slot rule. The original tap notes still record their literal D2 slots. -/
noncomputable def ghostEnvOfWith (hide : State n source KemSK P → Key → Option (Slot n))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    Environment n (EA n source KemSK P × Log n) :=
  ghostEnvWith setup checks configuration.agreement.representation
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
    configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) hide selectedAccept selected prepared

/-- The accepted Ghost client with only its execution slot choice parameterized. Startup, Prepared, the exact old notes and the complete native/ledger/post programs remain unchanged. -/
noncomputable def ghostWorkWith (hide : State n source KemSK P → Key → Option (Slot n))
    (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (WorldSpec n) (Outcome (EA n source KemSK P × Log n) (Value × Out)) := do
  let started ← startW (n := n) (KemSK := KemSK) setup source ensureInit identityIndex serverKeyId
  match started with
  | none => pure none
  | some initial =>
    let prepared ← simulateQ coinLift (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
      (ghostEnvOfWith configuration hide initial target.1.val target.2.val prepared)
      (ghostReserve configuration.reserveFrame)
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) setup.hmac
      (ghostContinuation (second initial.public))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The known specialization is the accepted Ghost client by definitional equality, with the original joint output and actual log distribution. -/
theorem ghostWorkWith_known (target : Fin budget.accept × Fin budget.capacity) :
    ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
      (slotOf false) target =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Erasing only the log gives the literal actual World client in either mode, retaining every Rust/optional outcome and the entire source state. -/
theorem ghostWorkWith_erase (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    eraseOutcome <$> ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf hidden) target =
      workWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
        serverKeyId hidden target := by
  rw [workWith_unfold]
  unfold ghostWorkWith
  rw [map_bind]
  refine bind_congr fun started => ?_
  cases started with
  | none => exact map_pure _ _
  | some initial =>
    rw [map_bind]
    refine bind_congr fun prepared => ?_
    exact gated_program_erase _ _ _ _ Prod.fst
      (fun command state => ghostStepWith_erase setup checks configuration.agreement.representation
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential
        configuration.keyView configuration.sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) hidden target.1.val target.2.val prepared
        command state)
      (fun amount state => by
        simp only [ghostReserve, StateT.run, Functor.map_map]
        exact id_map' _)
      _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The erased hidden decoration is exactly the original hidden record-view computation. This does not substitute the ghost slot map for the physical map. -/
theorem ghostWorkWith_hidden_real {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    RegistrationNativeRecordViewCrypto.real setup codec route
      (eraseOutcome <$> ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf true) target) =
      RegistrationNativeRecordViewCrypto.real setup codec route
        (work (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex serverKeyId target) := by
  rw [ghostWorkWith_erase]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual decorated hidden run inherits supported no-repeat by forward log erasure. Its real log remains in the output; no log is chosen or recovered from a projected distribution. -/
theorem ghostWorkWith_hidden_no_repeat {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf true) target)).run (initialAttempts n))) : result.2.violation = false := by
  have erasedRun : (eraseOutcome result.1, result.2) ∈ support ((simulateQ (attemptWorld setup codec route)
      (workWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId true target)).run (initialAttempts n)) := by
    rw [← ghostWorkWith_erase configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target,
      simulateQ_map, StateT.run_map, support_map]
    exact ⟨result, reached, rfl⟩
  exact work_hidden_no_repeat configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route target (eraseOutcome result.1, result.2) erasedRun

end Clients
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishHandlerWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishHandlerWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishHandlerWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNote, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishHandlerWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostTemplateWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostTemplateWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostTemplateWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildNote, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostFinishWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostServiceAWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostServiceAWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostServiceAWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostZoom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostTemplateWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostAnnotatedWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostAnnotatedWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostAnnotatedWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostServiceAWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostStepWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostStepWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostStepWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile.lower, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostAnnotatedWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostStepWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvOfWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvOfWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvOfWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEnvOfWith, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostReserve, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostContinuation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_known

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_known includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_erase

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_erase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_program_erase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_hidden_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_hidden_real

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_hidden_real includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_erase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_hidden_no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_hidden_no_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_hidden_no_repeat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_erase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_no_repeat]
