-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame
/-! The actual public constructor and Init callback retain the application quotient through native owner storage, selected-scalar repacking, stateful encoding and the full frontend embedding. Every callback still returns its original Rust result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication
variable {source : RegistrationNativeMldsa.Source} {P E A B : Type} {n : Nat} {KemSK I : Type} {base : OracleSpec I}

/-- Observing both poststates retains every public reply even when the native owner frame was stated as a strong operational projection. -/
theorem beacon_source
    (work : RegistrationNativePlatformPublicOwners.M source RegistrationServerRoleBackend.State
      (RegistrationNativePlatformPublicFrontend.Base n KemSK P) A)
    (framed : RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.Frame work)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.beacon work).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.beacon work).run (project before) := by
  have normalized := RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.beacon_source work framed (project before)
  rw [project_idem] at normalized
  exact (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.beacon_source work framed before).trans normalized.symm

/-- Applying the actual frontend reply conversion preserves an already established source quotient. -/
theorem reply_source (convert : A → B) (work : RegistrationNativePlatformPublicFrontend.LocalM n KemSK P source A)
    (before : RegistrationNativePlatformPublicFrontend.State source P)
    (framed : Prod.map id project <$> work.run before = Prod.map id project <$> work.run (project before)) :
    Prod.map id project <$> (convert <$> work).run before =
      Prod.map id project <$> (convert <$> work).run (project before) := by
  have transported := congrArg (Functor.map (Prod.map convert id)) framed
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using transported

/-- The literal public constructor retains the complete native generation, KEM pool, World allocation and platform/oracle run after observing only stored completed applications. -/
theorem create_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selectedOwner : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.beacon
      (RegistrationNativePlatformPublicOwners.create (n := n) RegistrationNativePlatformPublicFrontend.trusted setup source
        selectedOwner publicPrekey edPin mlPin keyId))).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.beacon
        (RegistrationNativePlatformPublicOwners.create RegistrationNativePlatformPublicFrontend.trusted setup source
          selectedOwner publicPrekey edPin mlPin keyId))).run (project before) := by
  apply execute_local_source
  exact beacon_source _
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.create_source _ setup selectedOwner publicPrekey edPin mlPin keyId) before

/-- The entire literal public Init callback retains the original writer and byte conversion, including every signing, encoding and phase-refusal branch. -/
theorem bundle_source
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selectedOwner : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding) (index : Nat)
    (before : RegistrationNativePlatformPublicFrontend.State source P) :
    Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.bundleBytes <$>
      RegistrationNativePlatformPublicFrontend.beacon (RegistrationNativePlatformPublicOwners.bundle (n := n)
        RegistrationNativePlatformPublicFrontend.trusted (RegistrationNativePlatformPublicFrontend.writer writer) setup source
          selectedOwner publicPrekey index))).run before =
      Prod.map id project <$> (RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.bundleBytes <$>
        RegistrationNativePlatformPublicFrontend.beacon (RegistrationNativePlatformPublicOwners.bundle
          RegistrationNativePlatformPublicFrontend.trusted (RegistrationNativePlatformPublicFrontend.writer writer) setup source
            selectedOwner publicPrekey index))).run (project before) := by
  apply execute_local_source
  apply reply_source
  exact beacon_source _
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.bundle_source _ _ setup selectedOwner publicPrekey index) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.beacon_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.reply_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.reply_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.create_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.create_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.bundle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendPublicSource.bundle_source
