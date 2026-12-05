-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildSource
/-! The complete actual Build uses the configured original native ambient callback and fixed canonical writer codec. Its typed byte reply and candidate-free Word AST keep the same key identifier, encoded response and every source failure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

/-- The original full native Server lens and final mask are exactly the configured ambient Build callback. -/
theorem byte_build_ambient (token : Nat) (application : Option (Slice U8)) (before : StateB n source P KemSK) :
    Prod.map id byteMask <$>
      (byteServerWork (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer (RegistrationNativeMldsa.owned source cfg.credential)
        cfg.helper cfg.writer token application)).run before =
      (byteAmbient cfg (.inr (.build token application))).run before := by
  simp only [byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, RegistrationNativePlatformPackedState.pack,
    byteServerWork, byteMask, StateT.run, map_apply, Functor.map_map, Prod.map_def, id_eq]

/-- The complete actual Build projects to the literal original ambient callback under the original token invariant. -/
theorem build_ambient_source (root : PqxdhSecretInputKdf.RootOutput)
    (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer token application).run before) =
      (byteAmbient cfg (.inr (.build token application))).run (projW cfg.setup.source root before) := by
  rw [← byte_build_ambient]
  exact build_source cfg.setup _ cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
    root token application before prior

omit primitives in
/-- The original typed Build reply retains all Rust outcomes and maps only its encoded response to public bytes. -/
def typedBuildReply (result : RustM (Option (U64 × alloc.vec.Vec U8))) : RustM (Option (U64 × Pqxdh.Bytes)) := do
  let optional ← result
  .ok (optional.map fun value => (value.1, TranscriptAuthParts.absSlice value.2))

/-- The original typed Build AST contains exactly its one literal ambient callback and original reply map. -/
theorem typed_build_ast (token : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks cfg.wire (.inr (.build token application)) =
      typedBuildReply <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
          (.inl (.inr (.build token application))) := by
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_build_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_build_ambient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_ambient_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_ambient_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typedBuildReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typedBuildReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typed_build_ast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typed_build_ast
