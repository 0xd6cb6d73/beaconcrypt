-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure
/-! Endpoint-named archival controls. PC1 reuses the accepted empty-post LR/APP conservative-extension identities at the endpoint aliases. PC3 exhibits a post client meeting the exact endpoint postBounded shape and retains the actual shared-cache post execution equation. PC2/PC4 and NC6/NC7 remain in accepted ControlsWorld; PC5 is accepted ReachabilityControl.positive/both_directions. NC1 is the external negative snippet, NC2-NC5 are ValueGuards/ComponentGuards, and optional NC8 remains skipped for the accepted archive-type reason. Copied-KEM routing is covered by the accepted A17 facts and designate_peer_smallest. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire


/-- PC1 at the endpoint LR alias, for either event bit and the original optional startup. -/
theorem no_post_lor (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosure.lorBroad (Out := Unit) configuration identityIndex
        serverKeyId rng bounds adversary (fun _ _ _ => pure ()) budget previous (fun p => filter (p.1.1, p.2))
        (guess ∘ Prod.fst) winning] =
      𝒟[RegistrationNativePlatformPublicAdapterFullOutputSecurity.lorBroad configuration identityIndex serverKeyId rng bounds
        adversary budget previous filter guess winning] := by
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosure.lorBroad] using
    (RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_lor configuration identityIndex serverKeyId rng
      bounds adversary budget previous filter guess winning)

/-- PC1 at the endpoint APP alias, retaining the actual source and empty post. -/
theorem no_post_app (claim : Value → Option (Nat × Pqxdh.Bytes)) :
    𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosure.appBroad (Out := Unit) configuration identityIndex
        serverKeyId rng bounds adversary (fun _ _ _ => pure ()) budget previous (claim ∘ Prod.fst)] =
      𝒟[RegistrationNativePlatformPublicAdapterFullOutputSecurity.appBroad configuration identityIndex serverKeyId rng bounds
        adversary budget previous claim] := by
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosure.appBroad] using
    (RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_app configuration identityIndex serverKeyId rng
      bounds adversary budget previous claim)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto [AdapterServerConstructorPrimitive.Standard] in
/-- PC3 in the exact endpoint postBounded quantifier shape: one shared hash and no coin or HMAC query. -/
theorem post_bounded (message : Pqxdh.Bytes) :
    ∀ (publication : RegistrationNativeExperiment.Public) (reply : RustM Value) (reveal : Reveal),
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects ![0, 0, 1]
      ((fun (_ : RegistrationNativeExperiment.Public) (_ : RustM Value) (_ : Reveal) =>
        RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient message) publication reply reveal) :=
  fun _ _ _ => RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient_respects message

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers [AdapterServerConstructorPrimitive.Standard] in
/-- PC3 retains the original actual post run and the same terminal shared BLAKE2b cache. -/
theorem post_live {n : Nat} {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (m : Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects ![0, 0, 1] (RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient m) ∧
      ∀ (auxiliary : RegistrationServerRoleBackend.State) (pool : PqxdhLiveKemBirth.Pool KemSK) (previous : P)
        (world : PqxdhRecordLiftWorld.State n),
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
            RegistrationNativePlatformMldsaProgram.coins) (RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient m)).run
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend auxiliary pool previous world) =
          Prod.map id (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend auxiliary pool previous) <$>
            (simulateQ (PqxdhRecordLiftWorld.handler setup codec route)
              (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld setup.hmac)
                (RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient m))).run world ∧
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.postBackend auxiliary pool previous world).1.world.primitive.2 =
          world.primitive.2 :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.post_live setup checks representation created codec route m

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.no_post_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.no_post_lor
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.no_post_lor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_lor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.no_post_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.no_post_app
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.no_post_app includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.no_post_app]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.post_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.post_bounded
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.post_bounded includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.hashClient_respects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.post_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.post_live
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControls.post_live includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureControlsWorld.post_live]
