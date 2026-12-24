import LatticeGap.Sampling.Width
import LatticeGap.Statements
import Shared.Probability.Basic
/-! # The sizes of keys and ciphertexts (Proposition 8.2) -/
namespace LatticeGap
open Complexity Cryptography

variable {β γ : Type} [Coded β] [Coded γ] {n : ℕ}

private theorem codeLength_pair (x : β) (y : γ) : codeLength (x, y) = codeLength x + codeLength y + 1 := by
  simp only [codeLength_eq]
  rfl

private theorem codeLength_list {l : List β} {B : ℕ} (h : ∀ x ∈ l, codeLength x ≤ B) :
    codeLength l ≤ l.length * (B + 1) + 1 := by
  simp only [codeLength_eq] at h ⊢
  linarith [size_enc_list_le h]

private theorem codeLength_nat (i : ℕ) : codeLength i = 2 * i + 1 := by rw [codeLength_eq, size_enc_nat]

/-- A table also holds its indices, which costs little if the entries are long. -/
private theorem codeLength_table {k s C : ℕ} {f : Fin k → β} (pos : 1 ≤ k) (few : k ≤ 4 * s)
    (h : ∀ i, codeLength (f i) ≤ C * s) : codeLength f ≤ k * ((C + 10) * s) := by
  have entries : codeLength f ≤ _ :=
    codeLength_list (l := (allOf (Fin k)).map fun i => (⟨i, f i⟩ : Σ _ : Fin k, β)) (B := 2 * k + C * s) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      refine (codeLength_pair i.val (f i)).trans_le ?_
      linarith [codeLength_nat i, h i, i.2]
  rw [List.length_map, length_allOf, Nat.card_eq_fintype_card, Fintype.card_fin] at entries
  linarith [Nat.mul_le_mul_left k (by omega : 2 * k + 2 ≤ 10 * s)]

private theorem codeLength_number (hn : 1 ≤ n) {x : ℕ} (h : x ≤ 2 ^ (n + 1)) : codeLength (Binary.mk x) ≤ 13 * n := by
  have digits : codeLength (Binary.mk x) ≤ _ :=
    codeLength_list (l := (List.range (x.log2 + 1)).map x.testBit) (B := 3) fun b _ => by cases b <;> decide
  have short : x.log2 < n + 2 := by
    obtain rfl | ne := eq_or_ne x 0
    · simp
    · exact (Nat.log2_lt ne).2 (h.trans_lt (Nat.pow_lt_pow_succ Nat.one_lt_two))
  rw [List.length_map, List.length_range] at digits
  omega

private theorem side_range (n : ℕ) : n ≤ side n ∧ side n ≤ 4 * n := by
  have : Nat.clog 2 (n ^ 3) ≤ n * 3 :=
    Nat.clog_le_of_le_pow (pow_mul 2 n 3 ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
  rw [side_eq_clog]
  omega

private theorem codeLength_write (hn : 1 ≤ n) (q : Modulus n) (v : Vec n q.val) :
    codeLength (write v) ≤ 92 * n ^ 2 := by
  obtain ⟨low, high⟩ := side_range n
  refine (codeLength_table (hn.trans low) high fun i => codeLength_number hn ((v i).val_lt.le.trans q.upper)).trans ?_
  linarith [Nat.mul_le_mul_right n high]

theorem scheme_is_small : SchemeIsSmall := by
  refine ⟨614, fun P n ℓ μ pos few v hv => ?_⟩
  have hn : 1 ≤ n := pos.trans few
  have square : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  obtain ⟨low, high⟩ := side_range n
  simp only [view, Encryption.view, scheme, Law.mem_support_bind, Law.mem_support_map] at hv
  obtain ⟨_, ⟨q, -, A, -, keys, -, rfl⟩, text, sent, rfl⟩ := hv
  have row := codeLength_write hn q
  constructor
  · have matrix := codeLength_table (hn.trans low) (by omega) fun i => row (A i)
    have vectors := codeLength_table pos (by omega) fun j => row (keys j).1
    simp only [codeLength_pair]
    linarith [codeLength_number hn q.upper, Nat.mul_le_mul_right (n ^ 2) high, Nat.mul_le_mul_right (n ^ 2) few,
      Nat.le_self_pow three_ne_zero n]
  · refine (codeLength_table (C := 604) (s := n ^ 2) (f := text) pos (by omega) fun j => ?_).trans_eq (by ring)
    obtain ⟨⟨u, c⟩, -, eq⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 sent j)
    have byte : codeLength c = 2 * c.val + 1 := codeLength_nat c.val
    rw [← eq, codeLength_pair]
    linarith [row u, c.val_lt]

end LatticeGap
