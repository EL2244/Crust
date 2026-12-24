import PlainMinRank.Rules.Tests
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.Logb

/-!
# An anticommutation relation (Lemma 20.3)

There are nearly square matrices with `B v * A w + A' w * B' v = [v = w]`. The positions of a string come in `d` groups of
`m`, and each label `a` picks one position in each group. The first product is right between rows and columns with the same
label. The second product cancels it between different labels, and is thin because two labels pick few positions in common.
-/

noncomputable section
namespace PlainMinRank.Anticommutation
open Complexity Cryptography Matrix

variable {d m : ℕ} (pick : Fin d → Str d → Fin m)

/-- `4` to the power of the number of positions that both labels pick. -/
def overlap (a a' : Str d) : ℕ := ∏ i, if pick i a = pick i a' then 4 else 1

/-- **Step 1.** Random picks overlap little on average. -/
theorem exists_design {q : ℕ} (pos : 0 < q) (le : q ≤ d) (large : 64 * d ≤ m * q) :
    ∃ pick : Fin d → Str d → Fin m, ∑ c : {c : Str d × Str d // c.1 ≠ c.2}, overlap pick c.1.1 c.1.2 ≤ 4 ^ d * 2 ^ q := by
  replace pos : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m * q by omega)
  have : NeZero m := ⟨pos.ne'⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 pos
  have pair {a a' : Str d} (ne : a ≠ a') : ((unif (Fin d → Str d → Fin m)).ex fun pick => overlap pick a a') ≤ 2 ^ q := by
    have one : ((unif (Str d → Fin m)).ex fun p => if p a = p a' then 4 else 1) = 3 / m + 1 := by
      rw [unif_pi, Law.ex_pi_update _ a]
      simp only [Function.update_self, Function.update_of_ne ne.symm, Law.ex_ite, pr_unif_eq, Fintype.card_fin, Law.ex_const]
      ring
    simp only [overlap, Nat.cast_prod, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one]
    rw [ex_unif_prod fun (_ : Fin d) (p : Str d → Fin m) => if p a = p a' then 4 else 1]
    simp only [one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) d).trans ?_
    rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hm]
    have : (64 * d : ℝ) ≤ m * q := by exact_mod_cast large
    linarith [mul_le_mul_of_nonneg_left Real.half_lt_log_two.le (show (0 : ℝ) ≤ m * q by positivity), Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨pick, h⟩ := (unif (Fin d → Str d → Fin m)).exists_le_ex fun pick =>
    ∑ c : {c : Str d × Str d // c.1 ≠ c.2}, (overlap pick c.1.1 c.1.2 : ℝ)
  rw [Law.ex_sum] at h
  replace h := h.trans (Finset.sum_le_sum fun c _ => pair c.2)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  refine ⟨pick, le_trans (by exact_mod_cast h) (Nat.mul_le_mul_right (2 ^ q)
    ((Fintype.card_subtype_le fun c : Str d × Str d => c.1 ≠ c.2).trans_eq (by simp [← mul_pow])))⟩

/-- The label `a` picks the position `p`. -/
abbrev Picks (a : Str d) (p : Fin d × Fin m) : Prop := p.2 = pick p.1 a

/-- A label, with a bit for each position that it does not pick. -/
abbrev Row : Type := Σ a : Str d, {p // ¬Picks pick a p} → F2

/-- Two different labels, with a bit for each position that both or neither of them pick. -/
abbrev Inner : Type := Σ c : {c : Str d × Str d // c.1 ≠ c.2}, {p // Picks pick c.1.1 p ↔ Picks pick c.1.2 p} → F2

/-- A partial string, completed with the bit `v i` in group `i`. -/
def complete {P : Fin d × Fin m → Prop} [DecidablePred P] (v : Str d) (x : {p // P p} → F2) (p : Fin d × Fin m) : F2 :=
  if h : P p then x ⟨p, h⟩ else v p.1

theorem card_positions (P : Fin d × Fin m → Prop) [DecidablePred P] :
    Fintype.card ({p // P p} → F2) * ∏ i, 2 ^ (Finset.univ.filter fun j => ¬P (i, j)).card = 2 ^ (d * m) := by
  rw [Finset.prod_pow_eq_pow_sum, Fintype.card_fun, ZMod.card, ← pow_add, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr (g := fun _ => 1) rfl fun j _ => by by_cases h : P (i, j) <;> simp [h]]
  simp

theorem card_row : Fintype.card (Row pick) = 2 ^ (d * m) := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) ?_
  rw [Fintype.card_sigma, Finset.sum_mul, Finset.sum_congr (g := fun _ => 2 ^ (d * m)) rfl fun a _ => ?_]
  · simp [mul_comm]
  · rw [← card_positions fun p => ¬Picks pick a p]
    exact congrArg _ (by simp [Picks, Finset.filter_eq'])

/-- **Step 4.** The inner dimension of the second product exceeds the side by the average overlap. -/
theorem card_inner : Fintype.card (Inner pick) * 4 ^ d =
    (∑ c : {c : Str d × Str d // c.1 ≠ c.2}, overlap pick c.1.1 c.1.2) * 2 ^ (d * m) := by
  rw [Fintype.card_sigma, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← card_positions fun p => Picks pick c.1.1 p ↔ Picks pick c.1.2 p, mul_left_comm, overlap, ← Finset.prod_mul_distrib,
    Finset.prod_congr (g := fun _ => 4) rfl fun i _ => ?_, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs with h
  · simp [Picks, h]
  · rw [show Finset.univ.filter _ = {pick i c.1.1, pick i c.1.2} by ext j; simp [Picks]; grind, Finset.card_pair h]
    rfl

/-- **Step 3.** Two completed rows agree exactly if some inner string fits both, and then only one does. -/
theorem sum_fits (v w a a' : Str d) (x : {p // ¬Picks pick a p} → F2) (x' : {p // ¬Picks pick a' p} → F2) :
    ∑ y : {p // Picks pick a p ↔ Picks pick a' p} → F2,
      (if complete w x = complete w y ∧ complete v x' = complete v y then 1 else 0 : F2) =
      if complete v x = complete w x' then 1 else 0 := by
  rw [Finset.sum_eq_single (fun p => complete w x p.1) (fun y _ ne => ite_eq_right fun h => ne (funext fun p => ?_)) (by simp)]
  · refine if_congr ?_ rfl rfl
    simp only [funext_iff, ← forall_and]
    refine forall_congr' fun p => ?_
    simp only [complete]
    grind
  · rw [h.1, complete, dite_eq_left p.2]

/-- **Equation (20.1),** for any choice of the picks. -/
theorem exists_relation :
    ∃ (B : Str d → Matrix (Row pick) (Fin d × Fin m → F2) F2) (A' : Str d → Matrix (Row pick) (Inner pick) F2)
    (B' : Str d → Matrix (Inner pick) (Row pick) F2), ∀ v w, B v * (B w)ᵀ + A' w * B' v = if v = w then 1 else 0 := by
  refine ⟨fun v => .of fun x z => if complete v x.2 = z then 1 else 0,
    fun w => .of fun x y => if y.1.1.1 = x.1 ∧ complete w x.2 = complete w y.2 then 1 else 0,
    fun v => .of fun y x => if y.1.1.2 = x.1 ∧ complete v x.2 = complete v y.2 then 1 else 0, fun v w => ?_⟩
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [← ite_and]
  by_cases same : a = a'
  · subst same
    rw [Finset.sum_eq_zero fun y _ => ite_eq_right fun h => y.1.2 (h.1.1.trans h.2.1.symm), add_zero]
    have : complete w x' = complete v x ↔ v = w ∧ x = x' := ⟨fun h =>
      ⟨funext fun i => by simpa [complete] using (congrFun h (i, pick i a)).symm,
        funext fun p => by simpa only [complete, dite_eq_left p.2] using (congrFun h p).symm⟩, fun h => by rw [h.1, h.2]⟩
    by_cases eq : v = w
    · rw [ite_eq_left eq, Matrix.one_apply]
      exact if_congr (by rw [this]; simp [eq]) rfl rfl
    · rw [ite_eq_right eq, ite_eq_right fun h => eq (this.1 h).1]
      rfl
  · rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a, a'), same⟩
      (fun c _ ne => Finset.sum_eq_zero fun y _ => ite_eq_right fun h => ne (Subtype.ext (Prod.ext h.1.1 h.2.1))) (by simp)]
    simp only [true_and]
    rw [sum_fits pick v w a a' x x', if_congr eq_comm rfl rfl, ZModModule.add_self]
    split_ifs
    exacts [(one_apply_ne fun h => same (congrArg Sigma.fst h)).symm, rfl]

/-- A product through a small inner dimension, cut into square blocks. -/
theorem exists_blocks {J R I : Type} [Fintype I] {n k : ℕ} (e : Fin n ≃ R) (thin : Fintype.card I ≤ k * n)
    (B : J → Matrix R I F2) (A : J → Matrix I R F2) :
    ∃ B' A' : J → Fin k → Mat n n, ∀ v w, ∑ ζ, B' v ζ * A' w ζ = (B v * A w).submatrix e e := by
  classical
  obtain ⟨P, Q, one⟩ := (rank_le_card_iff_exists_mul (ι := Fin k × Fin n) (A := (1 : Matrix I I F2))).1 (by simpa using thin)
  refine ⟨fun v ζ => (B v * P).submatrix e (ζ, ·), fun w ζ => (Q * A w).submatrix (ζ, ·) e, fun v w => ?_⟩
  rw [show B v * A w = B v * P * (Q * A w) by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, ← one, Matrix.one_mul]]
  ext x y
  rw [Matrix.sum_apply, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- **Lemma 20.3,** in square blocks. The paper's `ω` is `d * m`. -/
theorem exists_square_relation {q : ℕ} (pos : 0 < q) (le : q ≤ d) (large : 64 * d ≤ m * q) :
    ∃ B A A' B' : Str d → Fin (2 ^ q) → Mat (2 ^ (d * m)) (2 ^ (d * m)),
      ∀ v w, ∑ ζ, (B v ζ * A w ζ + A' w ζ * B' v ζ) = if v = w then 1 else 0 := by
  obtain ⟨pick, design⟩ := exists_design pos le large
  obtain ⟨B, A', B', relation⟩ := exists_relation pick
  let e := (Fintype.equivFinOfCardEq (card_row pick)).symm
  obtain ⟨B₁, A₁, first⟩ := exists_blocks (k := 2 ^ q) e (le_trans (by simp) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q))) B
    fun w => (B w)ᵀ
  obtain ⟨A₂, B₂, second⟩ := exists_blocks (k := 2 ^ q) e (Nat.le_of_mul_le_mul_right
    ((card_inner pick).trans_le ((Nat.mul_le_mul_right _ design).trans_eq (by ring))) (by positivity)) A' B'
  refine ⟨B₁, A₁, A₂, B₂, fun v w => ?_⟩
  rw [Finset.sum_add_distrib, first, second]
  refine (congrArg (·.submatrix e e) (relation v w)).trans ?_
  split_ifs
  exacts [submatrix_one_equiv e, rfl]

end PlainMinRank.Anticommutation
