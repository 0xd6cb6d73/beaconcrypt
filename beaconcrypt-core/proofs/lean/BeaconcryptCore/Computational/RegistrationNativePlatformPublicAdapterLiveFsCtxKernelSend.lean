-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
/-! Material interpretation for the actual handle-based send controller preserves exhaustion, exact advancement and optional seal failure. No material-map injectivity is required. The source-specific CTX adapter discharges the local callback equations separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend
open RawCtxChainSend RawCtxMaterialInterpretation
variable {Send Receive : Type}
private theorem map_branch {Input Output : Type} (f : Input → Output) (condition : Prop)
    [Decidable condition] (yes no : RustM Input) :
    f <$> (if condition then yes else no) = (if condition then f <$> yes else f <$> no) := by
  by_cases held : condition <;> simp only [held, ite_true, ite_false]

def mapKdf {Material Value Context : Type} (interpret : Material → Value) (pending : Kdf Send Receive Material Context) :
    Kdf Send Receive Value Context :=
  ⟨mapRefined interpret pending.entry, pending.context, pending.committed_control,
    pending.logical, pending.sequence, pending.request⟩

def mapSeal {Material Value Context : Type} (interpret : Material → Value) (pending : Seal Send Receive Material Context) :
    Seal Send Receive Value Context :=
  ⟨mapRefined interpret pending.advanced, pending.context, pending.logical,
    pending.sequence, interpret pending.material⟩

def mapStart {Material Value Context : Type} (interpret : Material → Value) : Start Send Receive Material Context → Start Send Receive Value Context
  | .exhausted entry context => .exhausted (mapRefined interpret entry) context
  | .requested pending => .requested (mapKdf interpret pending)

/-- Arbitrary noninjective material interpretation preserves the complete source continuation, including diagnostics. -/
theorem resume_map {Material Value Context : Type} (interpret : Material → Value) (pending : Kdf Send Receive Material Context)
    (step : RustM (Send × Material)) :
    resume (mapKdf interpret pending) ((fun reply => (reply.1, interpret reply.2)) <$> step) =
      mapSeal interpret <$> resume pending step := by
  simp only [resume, mapKdf, bind_map_left, map_bind, rust_map_ok, mapSeal, mapRefined]

/-- Every admission branch preserves the original payload interpretation and complete retained receive slots. -/
theorem begin_map {Material Value Context : Type} (interpret : Material → Value)
    (kernel : RefinedRatchet Send Receive Material) (context : Context) :
    beginSend (mapRefined interpret kernel) context = mapStart interpret <$> beginSend kernel context := by
  simp only [beginSend, mapRefined, map_bind]
  congr 1
  funext advanced
  cases sequence : advanced.sequence
  all_goals simp only [map_branch, map_bind, rust_map_ok, mapStart, mapKdf, mapRefined]

theorem normalBegin_map {Material Value Context : Type} (interpret : Material → Value)
    (kernel : RefinedRatchet Send Receive Material) (context : Context) :
    normalBegin (mapRefined interpret kernel) context = mapStart interpret (normalBegin kernel context) := by
  apply RustM.ok.inj
  rw [← normalBegin_exact]
  simpa only [normalBegin_exact, rust_map_ok] using begin_map interpret kernel context

theorem ready_map {Material Value Context : Type} (interpret : Material → Value)
    (pending : Kdf Send Receive Material Context) (reply : Send × Material) :
    ready (mapKdf interpret pending) (reply.1, interpret reply.2) = mapSeal interpret (ready pending reply) := rfl

/-- Compatible callbacks preserve the complete source send computation in any lawful stateful monad. -/
theorem program_map {Material Value Context Output : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (interpret : Material → Value)
    (labels : QueryImpl (SendSpec Send Receive Material Context Output) m)
    (values : QueryImpl (SendSpec Send Receive Value Context Output) m)
    (kdf : ∀ request, values (.inl request) =
      (fun reply => (reply.1, interpret reply.2)) <$> labels (.inl request))
    (sealing : ∀ pending, values (.inr (mapSeal interpret pending)) = labels (.inr pending))
    (start : Start Send Receive Material Context) :
    simulateQ values (program (mapStart interpret start)) =
      (fun result => (mapRefined interpret result.1, result.2)) <$> simulateQ labels (program start) := by
  cases start with
  | exhausted entry context => simp only [mapStart, program, simulateQ_pure, map_pure]
  | requested pending =>
    simp only [mapStart, program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      mapKdf, kdf, map_bind, map_pure]
    dsimp only [OracleSpec.Range, SendSpec, OracleSpec.add_def, Sum.elim_inl, OracleSpec.ofFn]
    rw [bind_map_left]
    apply bind_congr
    intro reply
    change (do let sealed ← values (.inr (ready (mapKdf interpret pending) (reply.1, interpret reply.2)))
               pure ((ready (mapKdf interpret pending) (reply.1, interpret reply.2)).advanced, sealed)) = _
    rw [ready_map, sealing]
    rfl

theorem execute_map {Material Value Context Output : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (interpret : Material → Value)
    (labels : QueryImpl (SendSpec Send Receive Material Context Output) m)
    (values : QueryImpl (SendSpec Send Receive Value Context Output) m)
    (kdf : ∀ request, values (.inl request) =
      (fun reply => (reply.1, interpret reply.2)) <$> labels (.inl request))
    (sealing : ∀ pending, values (.inr (mapSeal interpret pending)) = labels (.inr pending))
    (entry : RefinedRatchet Send Receive Material) (context : Context) :
    simulateQ values (execute (mapRefined interpret entry) context) =
      (fun result => (mapRefined interpret result.1, result.2)) <$> simulateQ labels (execute entry context) := by
  simpa only [execute, normalBegin_map] using program_map interpret labels values kdf sealing (normalBegin entry context)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapKdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapKdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapStart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.mapStart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.resume_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.resume_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.begin_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.begin_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.normalBegin_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.normalBegin_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.ready_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.ready_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.program_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.program_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.execute_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.execute_map

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.execute_map includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.program_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelSend.begin_map, BeaconcryptCore.Computational.RawCtxChainSend.execute]
