import OneHardCode.Hinting.Degree

/-!
# A tree of syndromes (Section 12.2)

A key is a list of `w` column indices of `b` bits. Its syndrome masks `R` further keys, whose syndromes mask `R²` keys, and so on.
One induction gives the three bounds that are used later: on circuits, on formulas and on the degree. Formulas take the
place of the paper's branching programs.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 ι ι' X : Type} [Fintype ι] {w b R c n d size leaves degree : ℕ} {ε δ : ℝ}

/-- One row of a parity-check matrix, with one masked bit. -/
abbrev Row (b : ℕ) : Type := ((Fin b → F2) → F2) × F2

/-- Unmasking the bit: add the entries in the columns that the key lists. -/
def unmask (p : Row b) (key : Fin w × Fin b → F2) : F2 := p.2 + ∑ i, p.1 fun t => key (i, t)

theorem unmask_eq (p : Row b) (key : Fin w × Fin b → F2) :
    unmask p key = p.2 + ∑ i, ∑ a : Fin b → F2, (∏ t, (key (i, t) + a t + 1)) * p.1 a := by
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  simp [F2.prod_add_add_one fun t => key (i, t)]

theorem deg_unmask {G : Type} {v : X → G → F2} (p : Row b) {key : X → Fin w × Fin b → F2} (h : ∀ i, Deg v d fun x => key x i) :
    Deg v (b * d) fun x => unmask p (key x) :=
  ((Deg.const _).add (.sum _ fun _ => .sum _ fun _ => ((Deg.prod _ fun _ => ((h _).add (.const _)).add (.const 1)).mul
    (.const (d := 0) _)).mono (by simp))).congr fun _ => unmask_eq _ _

theorem formula_unmask [AddCommGroup X] {p : X → Row b} {key : X → Fin w × Fin b → F2} (hp : Affine p)
    (h : ∀ i, Formula (fun x => key x i) n) (pos : 0 < n) (cost : w * (2 ^ b * (3 * b + 2) + 1) + 2 ≤ c) :
    Formula (fun x => unmask (p x) (key x)) (c * n) := by
  refine (formula_congr ((Formula.leaf hp.snd).add (formula_sum Finset.univ fun i => formula_sum Finset.univ fun a : Fin b → F2 =>
    (formula_prod Finset.univ fun t => ((h (i, t)).add (.leaf (.const (a t)))).add (.leaf (.const 1))).mul
      (.leaf (hp.fst.additive (· a) fun _ _ => rfl)))) fun _ => unmask_eq _ _).mono
    (le_trans ?_ (Nat.mul_le_mul_right n cost))
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Finset.card_univ, card_fun, card_fin, ZMod.card]
  exact Nat.le.intro (k := (w * (2 ^ b * (2 * b + 2) + 1) + 2) * n) (by ring)

/-- Any string indexed by `ι` can be hidden as the output of a public seed on some key. The whole output has a circuit of this
`size`. Each of its bits has a formula with this many `leaves`, and this `degree` in the key. -/
inductive Generator (𝒦 ι : Type) (size leaves degree : ℕ) (ε : ℝ) : Prop
  | intro (W : Type) [AddCommGroup W] [Module F2 W] [Finite W] (stream : W × (𝒦 → F2) → ι → F2)
    (short : dim W ≤ size) (ands : Ands stream size) (formula : ∀ i, Formula (fun p => stream p i) leaves)
    (poly : ∀ seed i, Poly degree fun key => stream (seed, key) i)
    (hides : Hides ε fun (m : ι → F2) (seed : W) => ∃ key, stream (seed, key) = m)

namespace Generator

theorem mono [Fintype ι'] {size' : ℕ} (h : Generator 𝒦 ι size leaves degree ε) (fewer : card ι' ≤ card ι) (larger : size ≤ size')
    (le : ε ≤ δ) : Generator 𝒦 ι' size' leaves degree δ := by
  obtain ⟨W, stream, short, ands, formula, poly, hides⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fewer
  exact ⟨W, fun p i => stream p (e i), short.trans larger, (ands.post fun y i => y (e i)).mono larger, fun _ => formula _,
    fun _ _ => poly _ _, (hides.mono le).comap (fun m => Function.extend e m 0) fun m _ h =>
      h.imp fun _ h => funext fun i => (congrFun h _).trans (e.injective.extend_apply _ _ i)⟩

/-- The root of the tree. -/
theorem root (𝒦 : Type) : Generator 𝒦 𝒦 1 1 1 0 :=
  ⟨F2, fun p => p.2, by simp, .of_affine (by affine), fun _ => .leaf (by affine), fun _ i => .var i, .const 0 fun m => ⟨m, rfl⟩⟩

end Generator

/-- One syndrome masks `R` keys. The number `c` bounds the cost of one node. -/
structure Stretches (w b R c : ℕ) (ε : ℝ) : Prop where
  hides : Hides ε fun (m : Fin R × Fin w × Fin b → F2) (p : Fin R × Fin w × Fin b → Row b) =>
    ∃ key : Fin w × Fin b → F2, ∀ i, unmask (p i) key = m i
  two : 2 ≤ R
  pos : 0 < w * b
  cost : w * (2 ^ b * (3 * b + 2) + 1) + 2 ≤ c
  row : 2 ^ b + 1 ≤ c
  rows : R * (w * b) ≤ c

/-- Masking by a syndrome, with the errors written as a key. -/
theorem hides_of_masks {r : ℕ} (h : Masks n r w ε) (columns : n < 2 ^ b) (rows : card ι ≤ r) :
    Hides ε fun (m : ι → F2) (p : ι → Row b) => ∃ key : Fin w × Fin b → F2, ∀ i, unmask (p i) key = m i :=
  (h.columns (ι → F2) (by simpa using rows) (Fin b → F2) (by simpa using columns)).map id (fun p i => (fun a => p.1 a i, p.2 i))
    fun m p ⟨σ, eq⟩ => ⟨fun q => σ q.1 q.2, fun i => by simpa [unmask, Finset.sum_apply] using (congrFun eq i).symm⟩

namespace Stretches
variable (h : Stretches w b R c ε)
include h

/-- One more level. -/
theorem grow (G : Generator (Fin w × Fin b) (ι × Fin w × Fin b) size leaves degree δ) (pos : 0 < leaves) :
    Generator (Fin w × Fin b) (ι × Fin R × Fin w × Fin b) (size + card ι * c ^ 2) (c * leaves) (b * degree) (card ι * ε + δ) := by
  obtain ⟨W, stream, short, ands, formula, poly, hides⟩ := G
  have node : Ands (fun p : Row b × (Fin w × Fin b → F2) => unmask p.1 p.2) (c * 1) :=
    formula_ands (formula_unmask (by affine) (fun _ => .leaf (by affine)) one_pos h.cost)
  have bound {x : ℕ} (le : x ≤ c) : card ι * (R * (w * b) * x) ≤ card ι * c ^ 2 :=
    Nat.mul_le_mul_left _ ((Nat.mul_le_mul h.rows le).trans_eq (sq c).symm)
  refine ⟨(ι → Fin R × Fin w × Fin b → Row b) × W, fun p i => unmask (p.1.1 i.1 i.2) fun k => stream (p.1.2, p.2) (i.1, k),
    ?_, ?_, fun i => ?_, fun seed i => deg_unmask (seed.1 i.1 i.2) fun k => poly seed.2 _, ?_⟩
  · have := bound h.row
    simp only [dim_prod, dim_fun, dim_F2, card_prod, card_fin, card_fun, ZMod.card, mul_one]
    omega
  · let Input := ((ι → Fin R × Fin w × Fin b → Row b) × W) × (Fin w × Fin b → F2)
    have leaf (i : ι × Fin R × Fin w × Fin b) :=
      node.pre fun q : Input × (ι × Fin w × Fin b → F2) => (q.1.1.1 i.1 i.2, fun k => q.2 (i.1, k))
    have all := (ands.pre fun p : Input => (p.1.2, p.2)).share (.pi leaf)
    refine all.mono ?_
    have := bound le_rfl
    simp only [card_prod, card_fin]
    linarith
  · exact formula_unmask (by affine) (fun k => formula_pre (formula (i.1, k)) fun p : (_ × W) × _ => (p.1.2, p.2)) pos h.cost
  · refine (((Hides.pi fun _ : ι => h.hides).imp fun _ _ h => Classical.skolem.1 h).seq
      (hides.comap (fun (keys : ι → Fin w × Fin b → F2) i => keys i.1 i.2) fun _ _ h => h)).comap (fun m i k => m (i, k)) ?_
    rintro m p ⟨keys, last, key, eq⟩
    exact ⟨key, funext fun i => by simpa only [eq] using last i.1 i.2⟩

/-- **The tree generator (Lemma 12.1).** -/
theorem tree (height : ℕ) (fits : card ι ≤ R ^ height) :
    Generator (Fin w × Fin b) ι (R ^ height * c ^ 2) (c ^ height) (b ^ height) (R ^ height * ε) := by
  have hε := h.hides.nonneg
  have hc : 0 < c := (Nat.succ_pos _).trans_le h.row
  suffices ∀ n, Generator (Fin w × Fin b) (Fin (R ^ n) × Fin w × Fin b) (R ^ n * c ^ 2) (c ^ n) (b ^ n) (R ^ n * ε) from
    (this height).mono (fits.trans (by simpa using Nat.le_mul_of_pos_right _ h.pos)) le_rfl le_rfl
  intro n
  induction n with
  | zero => exact (Generator.root _).mono (by simp) (Nat.succ_le_of_lt (Nat.mul_pos one_pos (Nat.pow_pos hc))) (by positivity)
  | succ n ih =>
    rw [pow_succ' c n, pow_succ' b n]
    refine (h.grow ih (by positivity)).mono (by simp [pow_succ, mul_assoc]) ?_ ?_
    · rw [card_fin, pow_succ R n]
      linarith [Nat.mul_le_mul_left (R ^ n * c ^ 2) h.two]
    · rw [card_fin, Nat.cast_pow, pow_succ]
      linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ R by exact_mod_cast h.two) (show 0 ≤ (R : ℝ) ^ n * ε by positivity)]

end Stretches
end OneHardCode.Hinting
