-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto
/-! A finite control schedule can supply selected parent cells to one concrete HMAC evaluation function. The same Extract/Expand function serves root32, initial64 and ongoing76. This deliberately insecure fixture maps the distinct initial and message domains to equal first-block outputs for the same selected parent; it makes no such claim about production HMAC. These functional lookup laws do not assert primitive security, hidden entropy, nonaliasing of a chosen schedule or positive source freshness. The later fixture must construct a finite table and derive every actual source lookup. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf

structure Cell where
  left : RootOutput
  right : RootOutput

def firstBlock (cell : Cell) : HmacBlock := ⟨cell.left.toList ++ cell.right.toList, by simp⟩

def rootBlock (root : RootOutput) : HmacBlock := ⟨root.toList ++ List.replicate 32 0, by simp⟩

def ffHalf : RootOutput := ⟨List.replicate 32 255, by simp⟩

def firstHalf (block : HmacBlock) : RootOutput := ⟨block.toList.take 32, by simp⟩

def lastHalf (block : HmacBlock) : RootOutput := ⟨block.toList.drop 32, by simp⟩

def rootPrk : HmacBlock := ⟨List.replicate 64 2, by simp⟩

def cellPrk (parent : RootOutput) : HmacBlock := ⟨ffHalf.toList ++ parent.toList, by simp⟩

noncomputable def hmac (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes) (root : RootOutput) : HmacSha512 where
  eval key message :=
    if key = zeroSalt then
      if message = rootInput then rootPrk
      else if width : message.length = 32 then cellPrk (⟨message, width⟩ : RootOutput) else zeroSalt
    else if key = rootPrk then
      if message = rootExpandInput then rootBlock root else zeroSalt
    else if firstHalf key = ffHalf then
      if message = firstExpandInput .ratchet ∨ message = firstExpandInput .initial then
        ((table (lastHalf key)).map firstBlock).getD zeroSalt
      else zeroSalt
    else zeroSalt

/-- The schedule's local PRK tags retain their exact left marker and original parent bytes. -/
theorem cell_halves (parent : RootOutput) : firstHalf (cellPrk parent) = ffHalf ∧ lastHalf (cellPrk parent) = parent := by
  constructor
  · apply List.Vector.toList_injective
    change (ffHalf.toList ++ parent.toList).take 32 = ffHalf.toList
    simp
  · apply List.Vector.toList_injective
    change (ffHalf.toList ++ parent.toList).drop 32 = parent.toList
    simp

/-- Root output conversion preserves its exact first32 source bytes. -/
theorem root_block (root : RootOutput) : first32 (rootBlock root) = root := by
  apply List.Vector.toList_injective
  change (root.toList ++ List.replicate 32 0).take 32 = root.toList
  simp

theorem root_prk_ne_zero : rootPrk ≠ zeroSalt := by decide

theorem cell_prk_ne_zero (parent : RootOutput) : cellPrk parent ≠ zeroSalt := by
  intro same
  have first := congrArg (fun block : HmacBlock => block.toList.head?) same
  change some (255 : UInt8) = some 0 at first
  exact (by decide : (some (255 : UInt8) : Option UInt8) ≠ some 0) first

theorem cell_prk_ne_root (parent : RootOutput) : cellPrk parent ≠ rootPrk := by
  intro same
  have first := congrArg (fun block : HmacBlock => block.toList.head?) same
  change some (255 : UInt8) = some 2 at first
  exact (by decide : (some (255 : UInt8) : Option UInt8) ≠ some 2) first

/-- A typed known parent retains its exact selected Extract tag; the root input's actual192-byte shape keeps the two source domains separate. -/
theorem extract_cell (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) :
    extract (hmac table rootInput root) parent.toList = cellPrk parent := by
  have different : parent.toList ≠ rootInput := by
    intro same
    have lengths := congrArg List.length same
    rw [List.Vector.toList_length, shape] at lengths
    omega
  dsimp only [extract, hmac]
  rw [ite_eq_left rfl, ite_eq_right different, dite_eq_left parent.toList_length]
  rfl

/-- The actual complete192-byte source root input has its own exact Extract tag. -/
theorem extract_root (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes) (root : RootOutput) :
    extract (hmac table rootInput root) rootInput = rootPrk := by
  dsimp only [extract, hmac]
  rw [ite_eq_left rfl, ite_eq_left rfl]

/-- First-block source lookup preserves both literal32-byte coordinates of the supplied cell. -/
theorem expand_cell (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes) (root parent : RootOutput)
    (cell : Cell) (found : table parent = some cell) :
    (hmac table rootInput root).eval (cellPrk parent) (firstExpandInput .ratchet) = firstBlock cell := by
  dsimp only [hmac]
  rw [ite_eq_right (cell_prk_ne_zero parent), ite_eq_right (cell_prk_ne_root parent), ite_eq_left (cell_halves parent).1,
    ite_eq_left (Or.inl rfl), (cell_halves parent).2, found]
  rfl

private theorem second_ne_initial (first : HmacBlock) :
    secondExpandInput .ratchet first ≠ firstExpandInput .initial := by
  intro same
  have lengths := congrArg List.length same
  simp [secondExpandInput, firstExpandInput, PqxdhJointKdfGame.FixedHkdfDomain.info,
    Pqxdh.INFO_R, Pqxdh.INFO_INIT] at lengths

/-- The second actual Expand call retains the fixture's original zero nonce block, with its true dependent message. -/
theorem expand_second (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes) (root parent : RootOutput)
    (first : HmacBlock) :
    (hmac table rootInput root).eval (cellPrk parent) (secondExpandInput .ratchet first) = zeroSalt := by
  dsimp only [hmac]
  rw [ite_eq_right (cell_prk_ne_zero parent), ite_eq_right (cell_prk_ne_root parent), ite_eq_left (cell_halves parent).1,
    ite_eq_right (not_or.mpr ⟨secondExpandInput_ne_first .ratchet first, second_ne_initial first⟩)]

/-- Root Expand uses its literal original PQXDH input under the separate root Extract tag. -/
theorem expand_root (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes) (root : RootOutput) :
    (hmac table rootInput root).eval rootPrk rootExpandInput = rootBlock root := by
  dsimp only [hmac]
  rw [ite_eq_right root_prk_ne_zero, ite_eq_left rfl, ite_eq_left rfl]

/-- The exact complete ratchet output preserves both chosen coordinates and the nonce block in one source evaluation. -/
theorem full_cell (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    expandFull (hmac table rootInput root) .ratchet (extract (hmac table rootInput root) parent.toList) =
      joinBlocks (firstBlock cell) zeroSalt := by
  rw [extract_cell table rootInput shape root parent]
  dsimp only [expandFull]
  rw [expand_cell table rootInput root parent cell found]
  rw [expand_second]

private theorem initial_cell (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    expandFull (hmac table rootInput root) .initial (extract (hmac table rootInput root) parent.toList) =
      joinBlocks (firstBlock cell) zeroSalt := by
  rw [extract_cell table rootInput shape root parent]
  dsimp only [expandFull, hmac]
  rw [ite_eq_right (cell_prk_ne_zero parent), ite_eq_right (cell_prk_ne_root parent),
    ite_eq_left (cell_halves parent).1, ite_eq_left (Or.inr rfl), (cell_halves parent).2, found]
  simp only [Option.map, Option.getD]
  have first_ne_ratchet : secondExpandInput .initial (firstBlock cell) ≠ firstExpandInput .ratchet := by
    intro same
    have lengths := congrArg List.length same
    simp [secondExpandInput, firstExpandInput, PqxdhJointKdfGame.FixedHkdfDomain.info,
      Pqxdh.INFO_R, Pqxdh.INFO_INIT] at lengths
  rw [ite_eq_right (cell_prk_ne_zero parent), ite_eq_right (cell_prk_ne_root parent),
    ite_eq_left (cell_halves parent).1,
    ite_eq_right (not_or.mpr ⟨first_ne_ratchet, secondExpandInput_ne_first .initial (firstBlock cell)⟩)]

/-- Both original initial chains are projections of this same complete scheduled source cell. -/
theorem source_initial (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    Pqxdh.rootChains (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto
      (hmac table rootInput root)) parent.toList =
      PqxdhJointKdf.initialProjection (joinBlocks (firstBlock cell) zeroSalt) := by
  exact ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct
    (hmac table rootInput root)).initialChains parent.toList).trans
      (congrArg PqxdhJointKdf.initialProjection (initial_cell table rootInput shape root parent cell found))

/-- The original ongoing step reads all 76 bytes from the same scheduled source cell. -/
theorem source_step (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    Pqxdh.ratchetOut (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto
      (hmac table rootInput root)) parent.toList =
      (joinBlocks (firstBlock cell) zeroSalt).toList := by
  exact ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct
    (hmac table rootInput root)).ratchetStep parent.toList).trans
      (congrArg List.Vector.toList (full_cell table rootInput shape root parent cell found))

/-- The actual complete root input maps to its supplied 32-byte source root under this same HMAC. -/
theorem source_root (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes) (root : RootOutput) :
    Pqxdh.rootSecret (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto
      (hmac table rootInput root)) rootInput = root.toList := by
  calc
    _ = (expandRoot (hmac table rootInput root) (extract (hmac table rootInput root) rootInput)).toList :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.root_correct (hmac table rootInput root) rootInput
    _ = root.toList := by
      unfold expandRoot
      rw [extract_root, expand_root, root_block]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.cell_halves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.cell_halves
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.root_block' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.root_block
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.root_prk_ne_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.root_prk_ne_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.cell_prk_ne_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.cell_prk_ne_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.cell_prk_ne_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.cell_prk_ne_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.extract_cell' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.extract_cell
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.extract_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.extract_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.expand_cell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.expand_cell
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.expand_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.expand_second
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.expand_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.expand_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.full_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.full_cell
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.source_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.source_initial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.source_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.source_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.source_root
