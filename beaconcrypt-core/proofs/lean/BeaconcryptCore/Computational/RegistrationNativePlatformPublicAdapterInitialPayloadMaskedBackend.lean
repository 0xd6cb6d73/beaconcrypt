-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand
import BeaconcryptCore.Computational.RegistrationNativeSelectiveHiddenInterpreter
/-! The current eager selective backend has a material-free key-service state. Opaque KEM state and native signing receipts remain literal. The old material-returning leaf is excluded from the nonmaterial interface, and its replacement returns only the checked masked slot/nonce reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (WorldSpec EnvEffects Slot effectLift)
open RegistrationNativeHiddenInterpreter (Provider)
open PqxdhDeploymentHiddenLayout (Material)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice mask)
variable {n : Nat} {ι KemSK ProviderState A : Type} {base : OracleSpec ι}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before
abbrev OriginalSpec (n : Nat) (KemSK : Type) := RegistrationNativePublicFrontend.Spec n KemSK
abbrev NonmaterialInput (n : Nat) (KemSK : Type) :=
  { query : (OriginalSpec n KemSK).Domain // ¬ RegistrationNativePublicCaps.IsDemand query }
def NonmaterialSpec (n : Nat) (KemSK : Type) : OracleSpec (NonmaterialInput n KemSK) :=
  fun query => (OriginalSpec n KemSK).Range query.1
abbrev Spec (n : Nat) (KemSK : Type) := NonmaterialSpec n KemSK + (RegistrationNativeRelatedFamily.Message →ₒ Option (Choice n))

structure State (n : Nat) (KemSK ProviderState : Type) where
  keys : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n
  pool : PqxdhLiveKemBirth.Pool KemSK
  provider : ProviderState
  receipts : List RegistrationSigningShared.Receipt

abbrev M (n : Nat) (KemSK ProviderState A : Type) :=
  StateT (State n KemSK ProviderState) (OracleComp (WorldSpec n)) A

def initial (provider : ProviderState) : State n KemSK ProviderState :=
  ⟨RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.initial, PqxdhLiveKemBirth.empty, provider, []⟩

def embed (materials : Slot n → Material) (before : State n KemSK ProviderState) :
    RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState :=
  (⟨(RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed materials before.keys).1,
    before.pool, before.provider, before.receipts⟩, before.keys.known)

def onKeys (work : StateT (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n)
    (OracleComp (EnvEffects n)) A) : M n KemSK ProviderState A := fun before =>
  (fun result => (result.1, { before with keys := result.2 })) <$> simulateQ effectLift (work.run before.keys)

def effect (query : (EnvEffects n).Domain) : M n KemSK ProviderState ((EnvEffects n).Range query) :=
  StateT.lift (effectLift query)

def routed (provider : Provider KemSK ProviderState) (query : (RegistrationNativePublicFrontend.RoutedKem KemSK).Domain) :
    M n KemSK ProviderState ((RegistrationNativePublicFrontend.RoutedKem KemSK).Range query) := fun before =>
  (fun result => (result.1, { before with pool := result.2.1, provider := result.2.2 })) <$>
    simulateQ PqxdhRecordLiftInterface.coinLift ((provider query).run (before.pool, before.provider))

noncomputable def publication (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (query : RegistrationBoundPublication.Spec.Domain) : M n KemSK ProviderState (RegistrationBoundPublication.Spec.Range query) := fun before =>
  (fun result => (result.1, { before with receipts := result.2 })) <$>
    simulateQ effectLift ((RegistrationBoundSourceCompiler.compiler setup.source wire.frameWrite sign query).run before.receipts)

noncomputable def original (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (provider : Provider KemSK ProviderState) :
    QueryImpl (OriginalSpec n KemSK) (M n KemSK ProviderState)
  | .inl (.inl message) => onKeys (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare
      (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar) message)
  | .inl (.inr (.inl (.inl _message))) => pure none
  | .inl (.inr (.inl (.inr (.inl query)))) => publication setup wire sign query
  | .inl (.inr (.inl (.inr (.inr query)))) => effect query
  | .inl (.inr (.inr query)) => routed provider query
  | .inr query => StateT.lift ((WorldSpec n).query (.inr (.inr query)))

noncomputable def handler (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) : QueryImpl (Spec n KemSK) (M n KemSK ProviderState)
  | .inl query => original setup wire sign seed scalar provider query.1
  | .inr message => onKeys (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand setup.source
      (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
      (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar)))
      candidate nonces message)

/-- Every actual nonmaterial callback retains the complete eager source state through the constructed material-free state embedding. -/
theorem original_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → Material) (query : (OriginalSpec n KemSK).Domain)
    (ordinary : ¬RegistrationNativePublicCaps.IsDemand query) (before : State n KemSK ProviderState) :
    (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider query).run (embed materials before) =
      Prod.map id (embed materials) <$> (original setup wire sign seed scalar provider query).run before := by
  rcases query with (message | (message | common) | kem) | record
  · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
      RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.onKeys,
      RegistrationNativeHiddenService.prepare, original, onKeys,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed,
      embed, StateT.run, simulateQ_pure, map_pure, Prod.map_def, id_eq]
  · exact (ordinary trivial).elim
  · cases common with
    | inl query =>
      simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
        RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.publication,
        original, publication, embed, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed,
        StateT.run, Functor.map_map, Prod.map_def, id_eq]
    | inr query =>
      simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
        RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.effect,
        original, effect, embed, StateT.run, lift_apply, Functor.map_map, Prod.map_def, id_eq]
  · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
      RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.routed,
      original, routed, embed, StateT.run, Functor.map_map, Prod.map_def, id_eq]
  · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
      RegistrationNativeHiddenInterpreter.handler, original, embed, StateT.run,
      lift_apply, Functor.map_map, Prod.map_def, id_eq]

noncomputable def actual (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) :
    QueryImpl (Spec n KemSK) (RegistrationNativeSelectiveHiddenInterpreter.M n KemSK ProviderState)
  | .inl query => RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider query.1
  | .inr message => Option.map mask <$>
      RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider (.inl (.inr (.inl (.inl message))))

/-- The actual eager backend keeps all private source fields under the material-free executable interpreter, for every reply shape. -/
theorem query_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → Material) (query : (Spec n KemSK).Domain) (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      (handler setup wire sign seed scalar candidate provider (fun slot => (materials slot).2) query).run before =
      (actual setup wire sign seed scalar candidate provider query).run (embed materials before) := by
  cases query with
  | inl query => exact (original_source setup wire sign seed scalar candidate provider materials query.1 query.2 before).symm
  | inr message =>
    have mapped := congrArg (fun computation =>
      (fun result => (result.1, ({ (embed materials before).1 with keys := result.2.1 }, result.2.2))) <$>
        simulateQ effectLift computation)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand_full setup.source
        (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
        (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar)))
        candidate materials message before.keys).symm
    simp only [handler, actual, onKeys, RegistrationNativeSelectiveHiddenInterpreter.handler,
      RegistrationNativeSelectiveHiddenInterpreter.onKeys, embed, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.embed,
      StateT.run, map_apply, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] at mapped ⊢
    exact mapped

/-- Every adaptive masked backend program executes the actual eager source callbacks with its complete private source state restored only by interpretation. -/
theorem program_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → Material) (work : OracleComp (Spec n KemSK) A) (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      (simulateQ (handler setup wire sign seed scalar candidate provider (fun slot => (materials slot).2)) work).run before =
      (simulateQ (actual setup wire sign seed scalar candidate provider) work).run (embed materials before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (embed materials)
    (query_source setup wire sign seed scalar candidate provider materials) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.program_source
