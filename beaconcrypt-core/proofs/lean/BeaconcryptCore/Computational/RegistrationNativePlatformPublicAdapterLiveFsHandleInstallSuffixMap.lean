-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSigning
/-! The unchanged opaque-kernel suffix commutes with a common interpreter. The transport retains allocator, hash, writer, signing, installation and all Rust outcomes, and is used with the concrete checked callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
section SuffixMap
variable {K Encoded : Type} {left right : Type → Type} [Monad left] [LawfulMonad left] [Monad right] [LawfulMonad right]
variable {F : ∀ {Value : Type}, left Value → right Value}
variable (hom : Cslib.IsMonadHom left right F)
include hom
variable
    (sealing : record_effects.AeadSealRequest → left (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → left RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → left (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec left)
    (encode : registration.SignedResponseView → left (RustM (core.option.Option Encoded)))
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → left Bool)

private theorem hom_map {Value Next : Type} (f : Value → Next) (work : left Value) :
    F (f <$> work) = f <$> F work := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, hom.map_bind, hom.map_pure]

private theorem seal_suffix_map (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program sealing hash writer pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
        (fun request => F (sealing request)) (fun request => F (hash request)) (fun request => F (writer request)) pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
  rw [hom_map hom, RegistrationNativePlatformSourceRecord.fromAeadWithHash_map hom]

private theorem publish_suffix_map (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program sign encode pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
        (fun query => F (sign query)) (fun view => F (encode view)) pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
  rw [hom_map hom, RegistrationNativePlatformBuildInterpret.Publication.program hom]

omit [LawfulMonad left] [LawfulMonad right] in
private theorem publish_continue_map
    (outcome : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) pqxdh.ServerState))
    (next : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K →
      left (RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) pqxdh.ServerState))) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult outcome next) =
      RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult outcome (fun response => F (next response)) := by
  cases outcome with
  | fail error | div => exact hom.map_pure _
  | ok value => cases value with
    | Err previous => exact hom.map_pure _
    | Ok response => rfl

private theorem publication_suffix_map
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead sealing hash writer sign encode pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead
        (fun request => F (sealing request)) (fun request => F (hash request)) (fun request => F (writer request))
        (fun query => F (sign query)) (fun view => F (encode view)) pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead
  rw [hom.map_bind, seal_suffix_map hom]
  apply bind_congr
  intro outcome
  rw [publish_continue_map hom]
  apply congrArg (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult outcome)
  funext response
  exact publish_suffix_map hom sign encode response

omit [LawfulMonad left] [LawfulMonad right] in
private theorem install_suffix_map (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program install control published) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
        (fun key binding kernel => F (install key binding kernel)) control published := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  cases reached : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error | div => exact hom.map_pure _
  | ok value => cases value with
    | Err previous => exact hom.map_pure _
    | Ok pending =>
        rw [hom.map_bind]
        apply bind_congr
        intro inserted
        exact hom.map_pure _

omit [LawfulMonad left] [LawfulMonad right] in
private theorem install_after_map (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) pqxdh.ServerState)) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after install control outcome) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
        (fun key binding kernel => F (install key binding kernel)) control outcome := by
  cases outcome with
  | fail error | div => exact hom.map_pure _
  | ok value => cases value with
    | Err previous => exact hom.map_pure _
    | Ok published => exact install_suffix_map hom install control published

/-- A common concrete interpreter preserves the entire unchanged opaque-kernel completion suffix and every returned source failure. -/
theorem suffix_map (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    F (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead sealing hash writer sign encode install control pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (fun request => F (sealing request)) (fun request => F (hash request)) (fun request => F (writer request))
        (fun query => F (sign query)) (fun view => F (encode view))
        (fun key binding kernel => F (install key binding kernel)) control pending := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
  rw [hom.map_bind, publication_suffix_map hom]
  apply bind_congr
  intro published
  exact install_after_map hom install control published
end SuffixMap
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.suffix_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.suffix_map
