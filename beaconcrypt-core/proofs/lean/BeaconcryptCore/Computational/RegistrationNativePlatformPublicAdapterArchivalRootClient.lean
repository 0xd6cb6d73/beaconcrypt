-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped
/-! The complete archival first/reveal/post client records every actual honest root and admitted public HMAC query in the same persistent private Book. Real erasure recovers the already proved current-source ordinary indexed-KEM client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec

noncomputable def get : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (RegistrationNativeKemServerState.State n source) :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)

noncomputable def annotated (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) :
    QueryImpl LowSpec (StateT Archive (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))) := fun query past => do
  let before ← get
  let reply ← RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query
  let after ← get
  pure (reply, past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before ++
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created after ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after))

/-- Actual boundary-by-boundary classical capture retains the identical old ordinary indexed program after real root/HMAC erasure. -/
theorem annotated_real (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (query : LowSpec.Domain) (past : Archive) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((annotated (n := n) (source := source) (E := E) setup checks created query).run past) =
      (RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated (setup := setup) (checks := checks) created query).run past := by
  simp only [annotated, RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated, get,
    StateT.run, simulateQ_bind, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real,
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_real, simulateQ_pure]

/-- Every adaptive actual first phase retains its chronological classical capture under real private root/HMAC erasure. -/
theorem annotated_program_real (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (work : OracleComp LowSpec Value) (past : Archive) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      ((simulateQ (annotated (n := n) (source := source) (E := E) setup checks created) work).run past) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated (setup := setup) (checks := checks) created) work).run past := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, StateT.run_bind, annotated_real, ih]

noncomputable def post (setup : Setup base KemSK) : QueryImpl RegistrationNativePlatformPublicAdapterArchivalPost.Spec
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inr (.hmac key message) => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr (key, message)))
  | query => simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemPost.free setup query)

/-- Adaptive post HMAC reads the same already accumulated cache; real erasure retains the actual earlier post interface. -/
theorem post_real (setup : Setup base KemSK) (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (post (n := n) (source := source) (E := E) setup query) =
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free setup query := by
  cases query with
  | inl coin => exact RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real setup _
  | inr query => cases query <;> rfl

/-- The arbitrary disclosure-dependent post program preserves all actual replies after real private instrumentation erasure. -/
theorem post_program_real (setup : Setup base KemSK)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Value) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (simulateQ (post (n := n) (source := source) (E := E) setup) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemPost.free setup) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, post_real, ih]

noncomputable def client (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool := do
  let result ← (simulateQ (annotated setup checks created) first).run past
  let terminal ← get
  simulateQ (post setup) (after (.ok result.1) (disclose
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created initial ++ result.2 ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created terminal)))

/-- The whole actual first/reveal/post client is the same current ordinary-KEM client after real root instrumentation; no caller whole-client equation is supplied. -/
theorem client_real (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp LowSpec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (client (E := E) setup checks created initial past first after) =
      RegistrationNativePlatformPublicAdapterArchivalKemExecution.client (setup := setup) (checks := checks) created initial past first after := by
  simp only [client, RegistrationNativePlatformPublicAdapterArchivalKemExecution.client,
    simulateQ_bind, annotated_program_real, get, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real,
    post_program_real]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.annotated_program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.post_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.post_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.post_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.post_program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootClient.client_real
