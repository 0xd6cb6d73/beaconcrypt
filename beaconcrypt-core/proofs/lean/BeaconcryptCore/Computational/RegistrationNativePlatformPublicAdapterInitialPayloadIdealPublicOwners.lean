-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame
/-! Restoring and repacking the public owner table preserves the exact completed-application quotient, including selected public-prekey replacement and every ordinary scalar. The actual constructor and Init callback therefore inherit the literal native operational frame laws without a source-coupling premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication (owner nativeOwner restore_owner)
open RegistrationNativePublicOwners (restore pack)
open RegistrationWorldAgreementCompiler (EnvState)
variable {source : RegistrationNativeMldsa.Source} {Auxiliary A E : Type}
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {n : Nat} {KemSK I : Type} {base : OracleSpec I}

/-- Public repacking changes the selected prekey and scalar visibility exactly as before, and the source application observer commutes with both branches. -/
theorem pack_source (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    (pack selected publicPrekey owners).map owner = pack selected publicPrekey (owners.map nativeOwner) := by
  apply List.ext_getElem?
  intro index
  simp only [pack, List.getElem?_map, List.getElem?_mapIdx]
  cases found : owners[index]? with
  | none => rfl
  | some current =>
    simp only [Option.map_some]
    split_ifs <;> rfl

def observe (result : (A × RegistrationNativePublicOwners.State source) × EnvState Auxiliary) :=
  ((result.1.1, result.1.2.map owner), result.2)

def Frame (work : RegistrationNativePlatformPublicOwners.M source Auxiliary m A) : Prop := ∀ owners env,
  observe <$> (work.run owners).run env = (work.run (owners.map owner)).run env

/-- The actual public owner restoration, native source operation and selected-scalar repacking inherit the proved native operational law. -/
theorem execute_source (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (work : RegistrationNativePlatformGenericBundle.M source Auxiliary m A)
    (framed : RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.Frame work) :
    Frame (RegistrationNativePlatformPublicOwners.executeLocal selected publicPrekey work) := by
  intro owners env
  have restored : (owners.map owner).map restore = (owners.map restore).map nativeOwner := by
    simp only [List.map_map, Function.comp_def, restore_owner]
  have transported := congrArg (fun action =>
    (fun result => ((result.1.1, pack selected publicPrekey result.1.2), result.2)) <$> action)
      (framed (owners.map restore) env)
  simpa only [RegistrationNativePlatformPublicOwners.executeLocal, StateT.run, restored,
    Functor.map_map, observe, RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.observe,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.project, pack_source] using transported

/-- The complete actual public constructor preserves the stored-application quotient and the same source-generated owner index. -/
theorem create_source
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    Frame (RegistrationNativePlatformPublicOwners.create (Auxiliary := Auxiliary) implementation setup source
      selected publicPrekey edPin mlPin keyId) :=
  execute_source selected publicPrekey _
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealOwnerFrame.create_frame implementation setup edPin mlPin keyId)

/-- The entire actual public Init callback retains every native receipt, stateful writer result and original failure effect under the quotient. -/
theorem bundle_source
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding) (index : Nat) :
    Frame (RegistrationNativePlatformPublicOwners.bundle (Auxiliary := Auxiliary) implementation writer setup source
      selected publicPrekey index) :=
  execute_source selected publicPrekey _
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealBundleFrame.bundle_frame implementation writer setup index)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.pack_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.pack_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.execute_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.execute_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.create_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.create_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.bundle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublicOwners.bundle_source
