-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel
/-! Kernel omission commutes with the complete effectful source response publication program in every lawful monad. Interpreter and writer behavior, including their full state, remain identical; only the successful returned kernel is replaced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram
open RegistrationNativePlatformServerPublication
open RegistrationSigningShared (Spec)
open RegistrationWorldServerPublication (Result)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust result)
variable {A B Input Encoded : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- An unchanged Rust prefix preserves every stop while mapping only the eventual successful kernel. -/
theorem continueWith_map (kernel : Kernel) (action : RustM Input) (next : Input → m (RustM (Result Encoded))) :
    result kernel <$> continueWith action next =
      continueWith action (fun value => result kernel <$> next value) := by
  cases action <;> first | rfl | simp only [continueWith, map_pure]; rfl

/-- A carried intermediate object may be replaced without changing any rejection or effectful continuation. -/
theorem continueResult_map (kernel : Kernel) (change : A → B)
    (action : RustM (core.result.Result A pqxdh.ServerState))
    (next : A → m (RustM (Result Encoded))) (replaced : B → m (RustM (Result Encoded)))
    (compatible : ∀ value, result kernel <$> next value = replaced (change value)) :
    result kernel <$> continueResult action next = continueResult (rust change action) replaced := by
  cases action with
  | fail error | div => simp only [continueResult, rust, map_pure]; rfl
  | ok outcome => cases outcome <;> first | exact compatible _ | simp only [continueResult, rust,
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, map_pure]; rfl

/-- The writer sees the identical signed view and retains its complete effectful outcome and state. -/
theorem ready (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (pending : registration.ServerResponseReady) (kernel : Kernel) :
    RegistrationNativePlatformServerPublication.ready encode { pending with kernel := kernel } =
      result kernel <$> RegistrationNativePlatformServerPublication.ready encode pending := by
  unfold RegistrationNativePlatformServerPublication.ready
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.message]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.message)
  funext view
  rw [map_bind]
  apply bind_congr
  intro encoded
  cases encoded with
  | fail error | div => simp only [map_pure]; rfl
  | ok value =>
    rw [map_pure]
    exact congrArg pure (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.publish pending kernel value).symm

/-- ML signing and every signature-rejection branch are unchanged when carrying a replacement kernel. -/
theorem signing (impl : QueryImpl Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (payload : MldsaTranscriptAuth.Payload) (digest : CtxRomAuth.CtxDigest)
    (pending : registration.ServerResponseSigning) (kernel : Kernel) :
    RegistrationNativePlatformServerPublication.signing impl encode payload digest { pending with kernel := kernel } =
      result kernel <$> RegistrationNativePlatformServerPublication.signing impl encode payload digest pending := by
  unfold RegistrationNativePlatformServerPublication.signing
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.signing_request]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro signature
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.signing_resume pending kernel signature]
  exact continueResult_map kernel (fun next : registration.ServerResponseReady => { next with kernel := kernel })
    (pending.resume signature) (RegistrationNativePlatformServerPublication.ready encode)
    (RegistrationNativePlatformServerPublication.ready encode) (fun next => (ready encode next kernel).symm)

/-- The full hash/sign/write program omits the carried kernel from every external request and effect. -/
theorem program (impl : QueryImpl Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (pending : registration.ServerResponseHash) (kernel : Kernel) :
    RegistrationNativePlatformServerPublication.program impl encode { pending with kernel := kernel } =
      result kernel <$> RegistrationNativePlatformServerPublication.program impl encode pending := by
  unfold RegistrationNativePlatformServerPublication.program
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.hash_request]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro digest
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.hash_resume pending kernel
    (.Some (RegistrationAuthenticationShared.digestArray digest))]
  exact continueResult_map kernel (fun next : registration.ServerResponseSigning => { next with kernel := kernel })
    (pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest)))
    (RegistrationNativePlatformServerPublication.signing impl encode ⟨.server, BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request⟩ digest)
    (RegistrationNativePlatformServerPublication.signing impl encode ⟨.server, BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request⟩ digest)
    (fun next => (signing impl encode _ digest next kernel).symm)

/-- Arbitrary shared interpreter/writer poststate is preserved exactly, including every stop. -/
theorem program_run {State : Type} (impl : QueryImpl Spec (StateT State m))
    (encode : registration.SignedResponseView → StateT State m (RustM (core.option.Option Encoded)))
    (pending : registration.ServerResponseHash) (kernel : Kernel) (before : State) :
    (RegistrationNativePlatformServerPublication.program impl encode { pending with kernel := kernel }).run before =
      (fun outcome => (result kernel outcome.1, outcome.2)) <$>
        (RegistrationNativePlatformServerPublication.program impl encode pending).run before := by
  rw [program, StateT.run_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.continueWith_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.continueWith_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.continueResult_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.continueResult_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.ready
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.signing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.signing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.program_run
