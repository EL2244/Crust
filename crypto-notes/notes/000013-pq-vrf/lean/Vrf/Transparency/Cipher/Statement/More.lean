import Vrf.Transparency.Cipher.Statement.Trees
import Vrf.Vole.Statement.Complete
/-! # Trees from a cipher: completeness, layouts for AES-128, and numbers -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Nets Alternating

/-- On the listed shapes an honest proof fails only if no counter passes, at one of `q + 1` transcripts after `q` classical queries. -/
def CipherComplete : Prop := ∀ (F : Whole) (K : Blocks F) (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y)
    (e : C.Exact (F.dm + 1)) (rel : S → Key × Key → Prop) (J : I → Job C rel) (a : (i : I) → Laid K (J i)) (G : Type) (RG : G → Type)
    (E : Env G RG) B q, Sized F → Nonempty Key → Leaves (fun x : S × Key × Key => ∃ i, ∃ t : ((J i).live F).St, (J i).claim t.1 = x.1) B →
  Law.Calls Sum.isRight B q → let A i := (a i).part e
  (Part.system A).incomplete (Core.beside E (Part.env A (cipher F))) B ≤ card I * ((q + 1) * F.faker.stuck)

/-- ref.py's sizes, with numbered nodes. The width `w` of a digest plays no part here. -/
abbrev numbered (dm g cap c t w : ℕ) := covering (padded dm g cap c t) w
/-- A block is a salt of 96 bits and a counter of 32, and a commitment is cut in halves. -/
def aesBlocks (dm g cap c t w : ℕ) : Blocks (numbered dm g cap c t w) where
  B := Bits (Fin 96)
  N := Bits (Fin 32)
  blk := (Fin.appendEquiv 96 32).toEmbedding
  com := (Fin.appendEquiv 128 128).symm.toEmbedding
/-- A job has a layout of `b ≤ 512` blocks if they hold the commitment, the witness and eleven bits for each mask. -/
def Layouts : Prop := ∀ (dm g cap c t w b : ℕ) (Key Pub U Y S : Type) (C : Keys (numbered dm g cap c t w).G.K Key Pub U Y)
    (rel : S → Key × Key → Prop) (j : Job C rel), 0 < c → Finite j.A.St → Nonempty (j.live _).St → b ≤ 512 →
  256 + card (Task.Tail C j.κ j.N) + 11 * (dm + 4 + card j.z.Pad) ≤ 128 * b → ∃ a : Laid (aesBlocks dm g cap c t w) j, a.blocks = b
/-- The three directories meet the premises of `CipherTrees`, with leaves of 256 blocks, for shards of up to `2^22` rows and lookups of up to 64 labels. -/
def LaidOut : Prop := ∀ (S X : Type) [Fintype S] [Nonempty S] long (P : Block.Padding X Block) (c t w ν ν' D : ℕ) o o', 0 < c → ν ≤ 22 → ν' ≤ 22 → D ≤ 64 →
  (∀ dm g cap, card (aesBlocks dm g cap c t w).B = 2 ^ 96 ∧ (numbered dm g cap c t w).G.τ = 11 ∧ (numbered dm g cap c t w).cap = cap) ∧
  (∀ i, ∃ a : Laid (aesBlocks 8 9 106 c t w) ((asconRotation _ S long).jobs (ν := ν) o D i), a.blocks = 256) ∧
  (∀ i, ∃ a : Laid (aesBlocks 14 10 109 c t w) ((aesRotate _ S P).jobs (ν := ν) o D i), a.blocks = 256) ∧
  ∀ i, ∃ a : Laid (aesBlocks 8 9 106 c t w) (anchoredJobs _ S long (ν := ν) (ν' := ν') o o' D i), a.blocks = 256
/-- With 256 blocks and up to 1,812 rounds a routine makes at most `2^25` calls to the cipher, so `2^40` proofs of other shapes add `2^65`
classical calls. Hiding counts ten times in Theorem 2 with lookups of three labels, and twelve times in Theorem 4. One more bit of work
passes 1/2. The salts serve `2^63` proofs, and not `2^64`. -/
def CipherFigures : Prop := (∀ dm g cap c t w r, 256 ≤ w → r ≤ 1812 → 256 * calls (numbered dm g cap c t w) r ≤ 2 ^ 25) ∧
  (∀ stuck W n : ℝ, 0 ≤ W → W ≤ 2 ^ 120 → 0 ≤ n → stuck ≤ 1 / 2 ^ 160 → (n ≤ 2 ^ 40 →
    cipherErr stuck W n ≤ √(4.001 * W / 2 ^ 128) + 1 / 2 ^ 59 ∧ (W ≤ 2 ^ 117 → 10 * cipherErr stuck W n ≤ 1 / 2) ∧
    (W ≤ 2 ^ 116 → 12 * cipherErr stuck W n ≤ 1 / 2) ∧ (W ≤ 2 ^ 65 → 12 * cipherErr stuck W n ≤ 1 / 2 ^ 26)) ∧
    (n ≤ 2 ^ 63 → W ≤ 2 ^ 100 → 12 * cipherErr stuck W n ≤ 1 / 2)) ∧
  (∀ h : ℝ, 0 ≤ h → Core.work 0 0 h = h) ∧
  1 / 2 < 10 * cipherErr 0 (2 ^ 118) 0 ∧ 1 / 2 < 12 * cipherErr 0 (2 ^ 117) 0 ∧ 1 / 2 < 10 * cipherErr 0 0 (2 ^ 64)
end Vrf.Transparency.Post
