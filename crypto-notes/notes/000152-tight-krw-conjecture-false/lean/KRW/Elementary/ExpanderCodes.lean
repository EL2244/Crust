import KRW.Elementary.Design
import Shared.Complexity.Definitions.PolyTime
import Shared.Complexity.LinearSize.Tanner
import Shared.Complexity.LinearSize.Expanders
import Shared.Complexity.LinearSize.InnerCode
import Shared.Complexity.PolyTime.Bridge

/-!
# The code and the expander exist (Fact B.2)

The code is that of Sipser and Spielman. Its bits sit on the edges of a bipartite expander, and at each vertex they must lie in
a fixed small code. The expanders are powers of the Margulis graph, so membership can be tested in polynomial time.
-/

noncomputable section

namespace KRW.Elementary

open Complexity Finset Matrix

section Tanner

variable {V : Type} {q s : ℕ} (π : Fin q → Equiv.Perm V) (H : Matrix (Fin (32 * s)) (Fin q) F2)

/-- The edge `(i, v)` joins `v` on the left to `π i v` on the right. The bits at each vertex pass the parity checks `H`. -/
def tannerCode : LocalCode (Fin q × V) q where
  window side e i := (i, bif side then (π i).symm e.2 else e.2)
  accepts p := H *ᵥ p = 0

/-- The results of all the parity checks. -/
def syndrome (w : Fin q × V → F2) (side : Bool) (v : V) : Fin (32 * s) → F2 :=
  H *ᵥ fun i => w (i, bif side then (π i).symm v else v)

theorem syndrome_sub (w w' : Fin q × V → F2) : syndrome π H (w - w') = syndrome π H w - syndrome π H w' :=
  funext₂ fun _ _ => mulVec_sub H _ _

theorem isCodeword_tannerCode (hq : 0 < q) {w : Fin q × V → F2} : (tannerCode π H).IsCodeword w ↔ syndrome π H w = 0 :=
  ⟨fun h => funext₂ fun side v => h side (⟨0, hq⟩, v), fun h side e => congrFun₂ h side e.2⟩

variable [Fintype V] [DecidableEq V] (degree : q = 128 * s) (large : 2048 ≤ s)

include degree large

/-- There are only half as many checks as bits. -/
theorem card_tannerCode : 2 ^ Fintype.card V ≤ Nat.card {w // (tannerCode π H).IsCodeword w} := by
  let φ := AddMonoidHom.ofMapSub (syndrome π H) (syndrome_sub π H)
  have count : Nat.card (Fin q × V → F2) ≤ Nat.card (Bool → V → Fin (32 * s) → F2) * Nat.card φ.ker := by
    rw [← φ.ker.index_mul_card, AddSubgroup.index_ker]
    exact Nat.mul_le_mul_right _ φ.range.card_le_card_addGroup
  have words : Nat.card (Fin q × V → F2) = 2 ^ (q * Fintype.card V) := by simp [Nat.card_eq_fintype_card]
  have syndromes : Nat.card (Bool → V → Fin (32 * s) → F2) = ((2 ^ (32 * s)) ^ Fintype.card V) ^ 2 := by
    simp [Nat.card_eq_fintype_card]
  rw [words, syndromes, ← pow_mul, ← pow_mul] at count
  simp only [isCodeword_tannerCode π H (by omega)]
  refine Nat.le_of_mul_le_mul_left (le_trans ?_ count) (Nat.two_pow_pos _)
  rw [← pow_add, degree]
  exact Nat.pow_le_pow_right two_pos (by nlinarith)

/-- Two codewords differ on more edges than there are vertices on a side. -/
theorem distance_tannerCode (expander : SpansFewEdges π 512)
    (inner : ∀ z, hammingNorm z ≤ s → 2 * hammingNorm z ≤ hammingNorm (H *ᵥ z)) (w w' : Fin q × V → F2)
    (hw : (tannerCode π H).IsCodeword w) (hw' : (tannerCode π H).IsCodeword w') (ne : w ≠ w') : Often q fun j => w j ≠ w' j := by
  rw [isCodeword_tannerCode π H (by omega)] at hw hw'
  have zero : syndrome π H (w - w') = 0 := by rw [syndrome_sub, hw, hw', sub_self]
  have left (v : V) : H *ᵥ Tanner.view (fun _ => 1) (w - w') v = 0 := congrFun₂ zero false v
  have right (v : V) : H *ᵥ Tanner.view π (w - w') v = 0 := congrFun₂ zero true v
  have heavy : Fintype.card V < hammingNorm (w - w') := by
    by_contra light
    have := Tanner.hammingNorm_le_checks (w - w') expander ((Fintype.card_fin q).trans degree) large inner (by omega)
    simp [left, right, sub_eq_zero, ne] at this
  refine ⟨univ.filter ((w - w') · ≠ 0), ?_, fun j hj => sub_ne_zero.1 (mem_filter.1 hj).2⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_lt_mul_of_pos_left heavy (by omega)

end Tanner

/-- The coordinates of the code that is used at the length `n`. There are between `n / 6` and `n / 3` of them. -/
abbrev Coordinate (q n : ℕ) : Type := Fin q × Fin (n / (3 * q))

theorem card_coordinate_le (q n : ℕ) : 3 * Fintype.card (Coordinate q n) ≤ n := by
  simpa [mul_assoc] using Nat.mul_div_le n (3 * q)

theorem le_card_coordinate {q n : ℕ} (hq : 0 < q) (hn : 6 * q ≤ n) : n ≤ 6 * Fintype.card (Coordinate q n) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  linarith [Nat.lt_mul_div_succ n (show 0 < 3 * q by omega)]

private theorem ptime_window {q : ℕ} {back : ∀ n, Fin q → Fin (n / (3 * q)) → Fin (n / (3 * q))} (written : PTime enc back) :
    PTime enc fun n (side : Bool) (e : Coordinate q n) i => (i, bif side then back n i e.2 else e.2) := by ptime

private theorem polyDecidable_isCodeword {q : ℕ} {window : ∀ n, Bool → Coordinate q n → Fin q → Coordinate q n}
    (written : PTime enc window) (accepts : (Fin q → F2) → Prop) :
    PolyDecidable {x : Σ n, Coordinate q n → F2 | (LocalCode.mk (window x.1) accepts).IsCodeword x.2} := by
  obtain ⟨check, rfl⟩ : ∃ check : (Fin q → F2) → Bool, accepts = (check · = true) := by classical exact ⟨(accepts ·), by simp⟩
  have fixed : PTime (enc : ℕ → Complexity.Tree) fun _ => check := .const _
  have : PDec (Complexity.ext enc fun n => Coordinate q n → F2) fun x =>
      ∀ side j, (check fun l => x.2 (window x.1 side j l)) = true := by ptime
  exact PDec.polyDecidable this

/-- **Fact B.2.** There are designs of every size with the same constants, and their codewords are recognized in polynomial
time. -/
theorem exists_designs : ∃ (q r : ℕ) (S : ∀ n, Design (Coordinate q n) q r),
    PolyDecidable {x : Σ n, Coordinate q n → F2 | (S x.1).IsCodeword x.2} := by
  obtain ⟨s, q, large, degree, π, written, expander⟩ : ∃ s q, 2048 ≤ s ∧ q = 128 * s ∧
      ∃ π : ∀ n, Fin q → Equiv.Perm (Fin (n / (3 * q))),
        (PTime enc fun n i v => (π n i).symm v) ∧ ∀ n, SpansFewEdges (π n) 512 := by
    obtain ⟨d, pos, expanders⟩ := exists_ptime_expander 512
    obtain ⟨c, hc⟩ : ∃ c, c = 128 * 2048 := ⟨_, rfl⟩
    obtain ⟨π, -, hπ⟩ := expanders c (e := (enc : ℕ → Complexity.Tree)) (V := fun n => Fin (n / (3 * (c * d)))) (by ptime)
    exact ⟨d * 2048, c * d, by omega, by rw [hc]; omega, π, hπ⟩
  obtain ⟨H, inner⟩ := exists_doubling_matrix (Fin q) ((Fintype.card_fin q).trans degree)
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  obtain ⟨r, hr, graphs⟩ := exists_isExpandingFamily.{0} (inv_pos.2 hq)
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  choose σ hσ using fun n => graphs (Coordinate q n)
  refine ⟨q, r, fun n => ⟨tannerCode (π n) H, by omega, ?rate, distance_tannerCode (π n) H degree large (expander n) inner,
    fun j l => σ n l j, ?expands⟩, ?time⟩
  case rate =>
    rw [Fintype.card_prod, Fintype.card_fin q, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((lg_two_pow _).ge.trans (lg_mono (card_tannerCode (π n) H degree large))) hq.le
  case expands =>
    rintro P Q ⟨J, hJ, hP⟩ ⟨J', hJ', hQ⟩
    have dense {J : Finset (Coordinate q n)} (h : Fintype.card (Coordinate q n) < q * #J) :
        (q : ℝ)⁻¹ * Fintype.card (Coordinate q n) < #J := (inv_mul_lt_iff₀ hq).2 (by exact_mod_cast h)
    obtain ⟨l, j, hj, hl⟩ := (hσ n).exists_edge (S := J) (T := J')
      ((sq _).trans_lt (mul_lt_mul'' (dense hJ) (dense hJ') (by positivity) (by positivity)))
    exact ⟨j, l, hP j hj, hQ _ hl⟩
  case time => exact polyDecidable_isCodeword (ptime_window written) fun p => H *ᵥ p = 0

end KRW.Elementary
