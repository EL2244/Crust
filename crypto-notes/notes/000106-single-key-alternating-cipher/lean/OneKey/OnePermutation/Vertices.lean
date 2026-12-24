import OneKey.Statements
import OneKey.OnePermutation.Forest

/-!
# The vertices, for given round keys

A vertex is a class of inputs and outputs of `P`, in which an output `v` goes with the input `kᵢ + v` for every inner
round key. A plaintext belongs to the vertex of the input that it leads to, and a ciphertext to that of the output that it
comes from. Any two of these at one vertex differ by the sum of the round keys in some set of `𝒮ᵣ`, which is why those
sums must be hard to guess.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset

variable {n r : ℕ}

@[simp] theorem xor_cancel (u v : Block n) : u + (u + v) = v := by rw [← add_assoc, ZModModule.add_self, zero_add]

theorem addLeft_symm_apply (u v : Block n) : (Equiv.addLeft u).symm v = u + v := (symm_apply_eq _).2 (xor_cancel u v).symm

theorem exists_indicator (s : Fin r → ZMod 2) : ∃ S : Finset (Fin r), ∀ i, (if i ∈ S then 1 else 0) = s i :=
  ⟨univ.filter (s · = 1), fun i => by
    simp only [mem_filter, mem_univ, true_and]
    exact (by decide : ∀ b : ZMod 2, (if b = 1 then 1 else 0) = b) _⟩

/-- The members of `𝒮ᵣ`. -/
abbrev LinkSet (r : ℕ) := {S : Finset (Fin (r + 1)) // IsLinkSet S}

instance : Fintype (LinkSet r) := Fintype.ofFinite _

/-- An input of `P`, `P⁻¹`, `E` or `E⁻¹`. -/
abbrev Port (n : ℕ) := Letter (Option Unit) × Block n

/-- 0 for plaintexts and inputs of `P`, and 1 for ciphertexts and outputs of `P`. -/
def side (σ : Letter (Option Unit)) : ZMod 2 := if σ.2 then 0 else 1

/-- 1 for plaintexts. -/
def plain (σ : Letter (Option Unit)) : ZMod 2 := if σ = (none, true) then 1 else 0

/-- 1 for ciphertexts. -/
def ciphered (σ : Letter (Option Unit)) : ZMod 2 := if σ = (none, false) then 1 else 0

variable (k : Fin (r + 1) → Block n)

/-- The sums of inner round keys, each with the parity of its number of terms. -/
def innerSums : Submodule (ZMod 2) (ZMod 2 × Block n) := .span _ ((fun i => (1, k i)) '' {0, Fin.last r}ᶜ)

theorem exists_of_mem_innerSums {w : ZMod 2 × Block n} (mem : w ∈ innerSums k) :
    ∃ s : Fin (r + 1) → ZMod 2, s 0 = 0 ∧ s (Fin.last r) = 0 ∧ (∑ i, s i, ∑ i, s i • k i) = w := by
  obtain ⟨s, inner, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 mem
  rw [Finsupp.mem_supported'] at inner
  exact ⟨s, inner _ (by simp), inner _ (by simp),
    by simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, prod_mk_sum]⟩

/-- The input `u` of `P` is the class of `(0, u)`, and the output `v` is the class of `(1, v)`. -/
abbrev Vertex := (ZMod 2 × Block n) ⧸ innerSums k

/-- The vertex at which a port lies. -/
def vertexOf (a : Port n) : Vertex k :=
  Submodule.Quotient.mk (side a.1, plain a.1 • k 0 + ciphered a.1 • k (Fin.last r) + a.2)

/-- The round keys other than the first and the last are distinct. -/
def InnerDistinct : Prop := ∀ i j : Fin (r + 1), i ≠ 0 → j ≠ 0 → i ≠ Fin.last r → j ≠ Fin.last r → k i = k j → i = j

/-- The rounds of the cipher, without its first and last key additions. -/
def rounds (pos : 0 < r) (distinct : InnerDistinct k) : Rounds r (Block n) (Vertex k) where
  link t := if h : t + 1 < r then Equiv.addLeft (k ⟨t + 1, by omega⟩) else 1
  inp u := Submodule.Quotient.mk (0, u)
  out v := Submodule.Quotient.mk (1, v)
  pos := pos
  link_last := dite_eq_right (by omega)
  inp_link t v lt := by
    rw [dite_eq_left lt, Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨⟨t + 1, by omega⟩, by simp [Fin.ext_iff, lt.ne], by simp⟩
  distinct s t v hs ht eq := by
    rw [dite_eq_left hs, dite_eq_left ht] at eq
    have := distinct ⟨s + 1, by omega⟩ ⟨t + 1, by omega⟩ (fun eq => absurd (congrArg Fin.val eq) (by simp))
      (fun eq => absurd (congrArg Fin.val eq) (by simp)) (fun eq => hs.ne (congrArg Fin.val eq))
      (fun eq => ht.ne (congrArg Fin.val eq)) (add_right_cancel eq)
    exact Nat.succ_injective (congrArg Fin.val this)

theorem keyAlternating_const (k : Fin (r + 1 + 1) → Block n) (link : ℕ → Perm (Block n))
    (h : ∀ t (lt : t < r), link t = Equiv.addLeft (k ⟨t + 1, by omega⟩)) (P : Perm (Block n)) (x : Block n) :
    keyAlternating k (fun _ => P) x = k (Fin.last _) + P (run link P r (k 0 + x)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [keyAlternating, run, h r r.lt_succ_self]
    exact congrArg (k (Fin.last _) + P ·) (ih (Fin.init k) fun t lt => h t (by omega))

theorem onePermutation_eq_run (pos : 0 < r) (distinct : InnerDistinct k) (P : Unit → Perm (Block n)) (x : Block n) :
    onePermutation k P x = k (Fin.last r) + run (rounds k pos distinct).link (P ()) r (k 0 + x) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  rw [run, show (rounds k pos distinct).link r = 1 from (rounds k pos distinct).link_last]
  exact keyAlternating_const k (rounds k pos distinct).link (fun t lt => dite_eq_left (by omega)) _ x

variable {k}

/-- Two different ports at one vertex differ by a sum of round keys over a member of `𝒮ᵣ`. -/
theorem exists_linkSet (pos : 0 < r) {a b : Port n} (same : vertexOf k a = vertexOf k b) (ne : a ≠ b) :
    ∃ S : LinkSet r, ∑ i ∈ S.val, k i + a.2 = b.2 := by
  obtain ⟨σ, u⟩ := a
  obtain ⟨τ, v⟩ := b
  obtain ⟨s, s0, sr, eq⟩ := exists_of_mem_innerSums k ((Submodule.Quotient.eq' _).1 same)
  have parity : ∑ i, s i = -side σ + side τ := congrArg Prod.fst eq
  have total : ∑ i, s i • k i = -(plain σ • k 0 + ciphered σ • k (Fin.last r) + u) +
    (plain τ • k 0 + ciphered τ • k (Fin.last r) + v) := congrArg Prod.snd eq
  have ends : (0 : Fin (r + 1)) ≠ Fin.last r := fun eq => pos.ne (congrArg Fin.val eq)
  -- To the inner keys we add the first if just one port is a plaintext, and the last if just one is a ciphertext.
  obtain ⟨S, hS⟩ := exists_indicator fun i =>
    s i + (if i = 0 then plain σ - plain τ else 0) + if i = Fin.last r then ciphered σ - ciphered τ else 0
  have first : (if 0 ∈ S then 1 else 0) = plain σ - plain τ := by rw [hS, s0, ite_eq_left rfl, ite_eq_right ends, zero_add, add_zero]
  have last : (if Fin.last r ∈ S then 1 else 0) = ciphered σ - ciphered τ := by
    rw [hS, sr, ite_eq_right ends.symm, ite_eq_left rfl, zero_add, zero_add]
  have size : (#S : ZMod 2) = -side σ + side τ + (plain σ - plain τ) + (ciphered σ - ciphered τ) := by
    have := sum_congr (s₁ := univ) rfl fun i _ => hS i
    simpa only [sum_ite_mem, univ_inter, sum_const, nsmul_one, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, parity]
      using this
  have links : ∑ i ∈ S, k i + u = v := by
    have := sum_congr (s₁ := univ) rfl fun i _ => congrArg (· • k i) (hS i)
    simp only [add_smul, ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter, sum_add_distrib, sum_ite_eq', mem_univ,
      ite_true, total, sub_smul] at this
    rw [this]
    abel
  refine ⟨⟨S, nonempty_iff_ne_empty.2 ?_, fun ⟨⟨m, even⟩, has0, hasr⟩ => ?_⟩, links⟩
  · rintro rfl
    have letters : ∀ σ τ, 0 = plain σ - plain τ → 0 = ciphered σ - ciphered τ →
      0 = -side σ + side τ + (plain σ - plain τ) + (ciphered σ - ciphered τ) → σ = τ := by decide
    exact ne (Prod.ext (letters σ τ (by simpa using first) (by simpa using last) (by simpa using size))
      (by simpa using links))
  · have odd : ∀ σ τ, 1 = plain σ - plain τ → 1 = ciphered σ - ciphered τ →
      0 ≠ -side σ + side τ + (plain σ - plain τ) + (ciphered σ - ciphered τ) := by decide
    rw [even, Nat.cast_add, CharTwo.add_self_eq_zero] at size
    exact odd σ τ ((ite_eq_left has0).symm.trans first) ((ite_eq_left hasr).symm.trans last) size

/-- A bound on the number of ports at a vertex. -/
def maxDegree (r : ℕ) : ℕ := Fintype.card (Letter (Option Unit) × Finset (Fin (r + 1)))

theorem card_ports_le [DecidableEq (Vertex k)] (pos : 0 < r) (z : Vertex k) : #{a | vertexOf k a = z} ≤ maxDegree r := by
  obtain none | ⟨a, ha⟩ := Finset.eq_empty_or_nonempty {a | vertexOf k a = z}
  · rw [none]
    exact Nat.zero_le _
  refine le_trans (card_le_card fun b hb => mem_image.2 ?_)
    (card_image_le (s := univ) (f := fun p : Letter (Option Unit) × Finset (Fin (r + 1)) => (p.1, ∑ i ∈ p.2, k i + a.2)))
  obtain rfl | ne := eq_or_ne a b
  · exact ⟨(a.1, ∅), mem_univ _, by simp⟩
  · obtain ⟨S, hS⟩ := exists_linkSet pos ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) ne
    exact ⟨(b.1, S), mem_univ _, Prod.ext rfl hS⟩

end OneKey.OnePermutation
