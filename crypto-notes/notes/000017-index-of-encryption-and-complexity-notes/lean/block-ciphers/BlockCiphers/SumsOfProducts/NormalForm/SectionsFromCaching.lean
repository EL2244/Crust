import BlockCiphers.SumsOfProducts.NormalForm.CodedCaching
import Foundations.Math.Roots

/-! A `Section` splits each column's unit vector into shares, for each class of rows and each label. A row's stored
space contains the shares whose index agrees little with the label's word. For a large number `n` of columns, coded
caching gives dimension at most `n^(1/e)` and polynomially many classes (`exists_section`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset Module

/-- A section at one place, with columns `C` and labels indexed by `P`, each label having a word of `β` code
symbols in `Fin q`. The row `w` stores the space `D w`. Within one class of rows, the unit vector of a
column has one sharing for each `p`, and every share that agrees with the word of `p` on at most `β / a`
digits is stored. -/
structure Section (C P : Type) [DecidableEq C] (q β a : ℕ) (Cl : Type) where
  /-- the space that a row stores -/
  D : (P → Fin β → Fin q) → Submodule F2 (C → F2)
  /-- the class of a row with respect to a column -/
  cl : C → (P → Fin β → Fin q) → Cl
  /-- the shares into which the unit vector of a column is split -/
  z : C → Cl → P → (Fin β → Option (Fin q)) → C → F2
  sum_z : ∀ j c p, ∑ ω, z j c p ω = Pi.single j 1
  z_mem : ∀ j w p ω, a * #{d | ω d = some (w p d)} ≤ β → z j (cl j w) p ω ∈ D w

namespace Section

variable {C C' P Cl Cl' : Type} [DecidableEq C] [DecidableEq C'] {q β a : ℕ}

/-- The section restricted to a subset of its columns. -/
def comap (σ : Section C' P q β a Cl) (f : C ↪ C') : Section C P q β a Cl where
  D w := (σ.D w).map (LinearMap.funLeft F2 F2 f)
  cl j := σ.cl (f j)
  z j c p ω := LinearMap.funLeft F2 F2 f (σ.z (f j) c p ω)
  sum_z j c p := by
    rw [← map_sum, σ.sum_z]
    funext x
    simp [LinearMap.funLeft_apply, Pi.single_apply]
  z_mem j w p ω h := Submodule.mem_map_of_mem (σ.z_mem (f j) w p ω h)

/-- The section with its classes encoded by `enc`. -/
def recode (σ : Section C P q β a Cl) (enc : Cl → Cl') (dec : Cl' → Cl) (h : Function.LeftInverse dec enc) :
    Section C P q β a Cl' where
  D := σ.D
  cl j w := enc (σ.cl j w)
  z j c := σ.z j (dec c)
  sum_z j c := σ.sum_z j (dec c)
  z_mem j w p ω hω := by rw [h]; exact σ.z_mem j w p ω hω

/-- The section on the points `Fin β → X` defined by a caching scheme. -/
def ofCaching {M : Type} (K : Caching P (Fin β) M) (X : Type) [DecidableEq X] (q a : ℕ) :
    Section (Fin β → X) P q β a (M → Fin q → X → F2) where
  D w := K.stored w fun p ω => a * #{d | ω d = some (w p d)} ≤ β
  cl := K.matrix
  z := K.share
  sum_z := K.sum_share
  z_mem j _ p ω h := Submodule.subset_span ⟨j, p, ω, h, rfl⟩

/-- If each digit has `Q ^ a` symbols and at most a fraction `1 / a` of the digits is open, then a stored
share depends on at most `2 β / a` digits, and these take at most `Q ^ (2 β)` values. -/
theorem finrank_ofCaching_le [Fintype P] {M : Type} (K : Caching P (Fin β) M) (hK : ∀ p, a * #(K.held p) ≤ β)
    {Q : ℕ} [NeZero Q] (w : P → Fin β → Fin q) :
    finrank F2 ((ofCaching K (Fin (Q ^ a)) q a).D w) ≤ Fintype.card P * (q + 1) ^ β * Q ^ (2 * β) := by
  have := K.finrank_stored_le (X := Fin (Q ^ a)) w (fun p ω => a * #{d | ω d = some (w p d)} ≤ β)
    (B := Q ^ (2 * β)) fun p ω h => by
      rw [Fintype.card_fin, ← pow_mul]
      refine Nat.pow_le_pow_right (NeZero.pos Q) ((Nat.mul_le_mul_left a (card_union_le _ _)).trans ?_)
      rw [mul_add, two_mul]
      exact Nat.add_le_add (hK p) h
  rw [Fintype.card_fin, Fintype.card_fin] at this
  exact this

end Section

/-- Non-asymptotic form of a section at one place: there are `β = a ^ card P * v` digits, each with
`(q + 1) ^ a` symbols. -/
theorem exists_section_of_le (C P : Type) [Fintype C] [DecidableEq C] [Fintype P] (q : ℕ) {a : ℕ} (ha : 0 < a)
    (v : ℕ) {β N : ℕ} (hβ : β = a ^ Fintype.card P * v) (hC : Fintype.card C ≤ ((q + 1) ^ a) ^ β)
    (hN : 2 ^ (a * β * (q * (q + 1) ^ a)) ≤ N) :
    ∃ σ : Section C P q β a (Fin N), ∀ w, finrank F2 (σ.D w) ≤ Fintype.card P * (q + 1) ^ (3 * β) := by
  classical
  subst hβ
  obtain ⟨M, _, K, hM, hK⟩ := Caching.exists_caching P ha v
  obtain ⟨f⟩ : Nonempty (C ↪ (Fin (a ^ Fintype.card P * v) → Fin ((q + 1) ^ a))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hC)
  obtain ⟨enc⟩ : Nonempty ((M → Fin q → Fin ((q + 1) ^ a) → F2) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, hM, ← pow_mul]
      exact le_of_eq_of_le (by ring) hN)
  refine ⟨((Section.ofCaching K _ q a).comap f).recode enc _ (Function.leftInverse_invFun enc.injective), fun w => ?_⟩
  refine (Submodule.finrank_map_le _ _).trans ((Section.finrank_ofCaching_le K hK w).trans_eq (by ring))

/-- For `n` columns there is a section at one place whose dimensions are at most `n ^ (1 / e)` and which has
at most `n ^ E` classes, with `E` independent of the number of labels. -/
theorem exists_section (e : ℕ) : ∃ a : ℕ, 0 < a ∧ ∀ q : ℕ, 0 < q → ∃ X E : ℕ, ∀ (P : Type) [Fintype P], ∃ n₀ : ℕ,
    ∀ (C : Type) [Fintype C] [DecidableEq C], n₀ ≤ Fintype.card C → ∃ β : ℕ,
      Fintype.card C ≤ 2 ^ (X * β) ∧ q ^ β ≤ Fintype.card C ^ 2 ∧
      (Fintype.card P * (q + 1) ^ β) ^ e ≤ Fintype.card C ∧
      ∃ σ : Section C P q β a (Fin (Fintype.card C ^ E)), ∀ w, finrank F2 (σ.D w) ^ e ≤ Fintype.card C := by
  set a := 12 * e + 1 with ha
  refine ⟨a, by omega, fun q hq => ⟨(q + 1) ^ a, 2 * (q * (q + 1) ^ a), fun P _ =>
    ⟨((q + 1) ^ a) ^ a ^ Fintype.card P + Fintype.card P ^ (2 * e), fun C _ _ hn => ?_⟩⟩⟩
  have hQ : 1 < q + 1 := by omega
  have hY := Nat.one_lt_pow (Nat.pow_pos (by omega : 0 < a) (n := Fintype.card P)).ne'
    (Nat.one_lt_pow (by omega : a ≠ 0) hQ)
  obtain ⟨v, hlo, hhi⟩ := exists_le_pow_le_mul hY (x := Fintype.card C) (by omega)
  replace hhi := (hhi.trans (Nat.mul_le_mul_right _ (le_of_add_le_left hn))).trans_eq (sq _).symm
  rw [← pow_mul] at hlo hhi
  generalize hβ : a ^ Fintype.card P * v = β at hlo hhi
  rw [← pow_mul] at hhi
  -- the (2 e)-th power of the dimension bound does not exceed n * n
  have hdim : (Fintype.card P * (q + 1) ^ (3 * β)) ^ e ≤ Fintype.card C := by
    have h1 : (q + 1) ^ (6 * e * β) ≤ Fintype.card C := by
      refine (Nat.pow_le_pow_iff_left two_ne_zero).1 (le_trans ?_ hhi)
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hQ.le (by rw [ha]; nlinarith)
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    calc ((Fintype.card P * (q + 1) ^ (3 * β)) ^ e) ^ 2
        = Fintype.card P ^ (2 * e) * (q + 1) ^ (6 * e * β) := by ring
      _ ≤ Fintype.card C * Fintype.card C := Nat.mul_le_mul (le_of_add_le_right hn) h1
      _ = Fintype.card C ^ 2 := (sq _).symm
  refine ⟨β, hlo.trans ?_, le_trans ?_ hhi, le_trans ?_ hdim, ?_⟩
  · exact pow_le_two_pow_mul _ _
  · exact (Nat.pow_le_pow_left (Nat.le_succ q) β).trans
      (Nat.pow_le_pow_right hQ.le (Nat.le_mul_of_pos_left β (by omega)))
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ.le (by omega))) e
  · obtain ⟨σ, hσ⟩ := exists_section_of_le C P q (by omega : 0 < a) v hβ.symm hlo
      (N := Fintype.card C ^ (2 * (q * (q + 1) ^ a))) (by
        rw [pow_mul, pow_mul (Fintype.card C)]
        exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hQ _).trans hhi) _)
    exact ⟨σ, fun w => (Nat.pow_le_pow_left (hσ w) e).trans hdim⟩

end Pke.NormalForm
