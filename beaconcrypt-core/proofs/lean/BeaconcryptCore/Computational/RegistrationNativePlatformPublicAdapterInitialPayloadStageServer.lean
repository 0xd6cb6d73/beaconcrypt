-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformServerFrontendProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicFrontend
/-! The literal current Server frontend folds its pin, owned transcript-hash, reservation, occupancy and admitted-service leaves into the masked initial-key compiler. Material requests have a separate private oracle whose reply omits key32. A monotone private stop coordinate is separate from every native Rust outcome and original receipt/platform field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer
open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {n : Nat} {P E A S : Type}

abbrev Spec (n : Nat) := (RegistrationNativeRelatedFamily.Message →ₒ Option (Choice n)) +
  RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n

def stage : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (OracleComp (Spec n)) :=
  fun query => (Spec n).query (.inr query)

def retain (work : StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) A) :
    StateT (S × Bool) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) A := fun before =>
  (fun result => (result.1, (result.2, before.2))) <$> work.run before.1

def liftStage (work : StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) A) :
    StateT S (OracleComp (Spec n)) A := fun before => simulateQ stage (work.run before)

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

noncomputable def target : QueryImpl RegistrationNativePlatformServerFrontendProgram.Spec
    (StateT (PublicState P × Bool) (OracleComp (Spec n)))
  | .adHash pending => liftStage (retain (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
      (RegistrationNativePlatformServerRestrictedService.adHash pending)))
  | .pin current => liftStage (retain (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
      (RegistrationNativePlatformServerRestrictedService.pin current)))
  | .reserve => liftStage (retain (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
      (RegistrationNativePlatformBoundCompiler.liftPlatform (RegistrationNativePlatformEffectCompiler.compile reserve))))
  | .present keyId => StateT.lift ((Spec n).query (.inr (.inl (.inr (.peerPresent keyId)))) : OracleComp (Spec n) Bool)
  | .service control initial message => do
    let choice ← StateT.lift ((Spec n).query (.inl message) : OracleComp (Spec n) _)
    match choice with
    | none => pure (.ok (.Err control))
    | some choice => liftStage (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch
        source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice)

noncomputable def build (handle : Nat) (application : Option (Slice U8)) (before : RegistrationServerMaterialFrontend.State) :
    StateT (PublicState P × Bool) (OracleComp (Spec n))
      (RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8) × RegistrationServerMaterialFrontend.State) :=
  simulateQ (target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder)
    ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before)

/-- The masked compiler executes the actual extracted frontend's five derived service leaves, including one-use take and cancellation. -/
theorem build_interpret (handle : Nat) (application : Option (Slice U8)) (before : RegistrationServerMaterialFrontend.State) :
    build (n := n) source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder handle application before =
      (RegistrationNativePlatformServerMaterialFrontend.build
        (fun pending => target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder (.adHash pending))
        (fun current => target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder (.pin current))
        (target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder .reserve)
        (fun keyId => target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder (.present keyId))
        (fun control initial message => target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder
          (.service control initial message)) handle application).run before :=
  RegistrationNativePlatformServerFrontendProgram.interpret _ handle application before

noncomputable def native {mldsa : RegistrationNativeMldsa.Source} (handle : Nat) (application : Option (Slice U8)) :
    StateT (RegistrationNativePlatformPublicFrontend.State mldsa P × Bool) (OracleComp (Spec n))
      (RustM (Option (U64 × Pqxdh.Bytes))) := fun before =>
  (fun result => (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    (({ before.1.1 with server := result.1.2, environment := { before.1.1.environment with receipts := result.2.1.1, recordRequests := [] } }, result.2.1.2), result.2.2))) <$>
      (build source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder handle application before.1.1.server).run
        ((before.1.1.environment.receipts, before.1.2), before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build_interpret
