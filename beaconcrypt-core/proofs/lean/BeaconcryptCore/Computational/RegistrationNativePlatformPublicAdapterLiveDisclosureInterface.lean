-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeMldsa
import BeaconcryptCore.Computational.PqxdhJointIdentity
import BeaconcryptCore.Computational.PqxdhJointGapDh
import BeaconcryptCore.Extraction.Types
/-! Selected live-disclosure addresses, typed optional secret replies and chronological private history. The Beacon ML request spelling is retained for compatibility, while current operational reads return no Beacon ML secret. The Server ML request remains available. The data interface contains no source Store, caller RNG, application plaintext, journal, or backend. Operational reads and cryptographic claims are separate modules. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

inductive IdentityOwner where
  | server
  | beacon (index : Nat)
  deriving DecidableEq

inductive RecordOwner where
  | serverPeer (identifier : U64)
  | beacon (index : Nat)
  deriving DecidableEq

inductive BeaconField where
  | prekey | oneTime | kem
  deriving DecidableEq

inductive Request where
  | identity (owner : IdentityOwner)
  | mldsa (owner : IdentityOwner)
  | beacon (index : Nat) (field : BeaconField)
  | tokenRoot (session : Nat)
  | tokenInput (session : Nat)
  | sendChain (owner : RecordOwner)
  | receiveChain (owner : RecordOwner)
  | skipped (owner : RecordOwner) (sequence : U64)
  deriving DecidableEq

inductive Secret (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  | identity (seed : PqxdhJointIdentity.IdentitySeed)
  | mldsa (secret : source.SigningKey)
  | dh (scalar : PqxdhJointGapDh.ScalarBytes)
  | kem (secret : KemSK)
  | chain (chain : ratchet.RatchetChain)
  | material (value : ratchet.RatchetMaterial)
  | rootInput (input : pqxdh.RootKeyInput)

abbrev Spec (source : RegistrationNativeMldsa.Source) (KemSK : Type) : OracleSpec Request :=
  fun _ => Option (Secret source KemSK)

structure History (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  /-- Index of lowered interface queries, including delegated coin/service calls and rejected initial challenge attempts. Exact source-callback ordinals are recorded separately; this is neither a wire sequence nor a successful-session ordinal. -/
  position : Nat
  observations : List (Nat × Request × Option (Secret source KemSK))

def tick (history : History source KemSK) : History source KemSK :=
  { history with position := history.position + 1 }

def note (request : Request) (reply : Option (Secret source KemSK)) (history : History source KemSK) : History source KemSK :=
  ⟨history.position + 1, history.observations ++ [(history.position, request, reply)]⟩

/-- An original client can be embedded without issuing any live-read query. -/
def embed {Q : Type} (spec : OracleSpec Q) :
    QueryImpl spec (OracleComp (spec + Spec source KemSK)) :=
  fun query => (spec + Spec source KemSK).query (.inl query)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
