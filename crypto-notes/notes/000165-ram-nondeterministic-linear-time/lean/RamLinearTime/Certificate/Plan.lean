import RamLinearTime.Background.Link
import RamLinearTime.Certificate.Network

/-! # The plan of a certificate

A plan says where every value goes, which XORs the certificate holds, and which blocks each test reruns. It depends only on the
sequence of cells that the computation accesses: step `i` accesses `cell i`. -/

namespace RamLinearTime

open Finset

/-- The first `blocks * blockLength` steps, cut into blocks. A link from one block to another is a record, and the records are bundled
into packets. -/
structure Routing (cell : ℕ → ℕ) extends Network where
  (blocks blockLength packetLength : ℕ)
  /-- The packet into which step `i` puts its record. A step without a record has a tag that is not a packet. -/
  tag : ℕ → ℕ
  /-- A bound on the numbers that name blocks and packets. -/
  names : ℕ
  blocks_le : blocks ≤ names
  packet_lt : ∀ e ∈ packets, e < names
  tag_lt : ∀ i, tag i < names
  forward : ∀ e ∈ packets, writer e < reader e
  card_le : ∀ e ∈ packets, #{i ∈ range (blocks * blockLength) | tag i = e} ≤ packetLength
  /-- Every link between two blocks is in a packet. -/
  sent : ∀ i j, Link cell i j → j < blocks * blockLength → i / blockLength ≠ j / blockLength → tag i ∈ packets
  /-- A packet holds only links from its writer to its reader. -/
  linked : ∀ i < blocks * blockLength, tag i ∈ packets →
    writer (tag i) = i / blockLength ∧ ∃ j, Link cell i j ∧ reader (tag i) = j / blockLength

structure Plan (cell : ℕ → ℕ) extends Routing cell where
  xors : Finset (Finset ℕ)
  /-- A bound on the number of terms of an XOR. -/
  terms : ℕ
  terms_pos : 0 < terms
  xors_subset : ∀ X ∈ xors, X ⊆ packets ∧ #X ≤ terms
  /-- The blocks to rerun in order to replay the block `q`. -/
  rerun : ℕ → Finset ℕ
  replayable : ∀ q < blocks, q ∈ rerun q ∧ toNetwork.Replayable xors (rerun q)

namespace Plan

variable {cell : ℕ → ℕ} (P : Plan cell)

/-- The number of words in the XORs. -/
def size : ℕ := #P.xors * P.packetLength

/-- The work of replaying the block `q`: the steps of the blocks that are rerun, and the cancellations that recover their packets. -/
def work (q : ℕ) : ℕ := #(P.rerun q) * P.blockLength + #{e ∈ P.packets | P.reader e ∈ P.rerun q} * P.packetLength * P.terms

end Plan

end RamLinearTime
