import GoldreichFromLpn.Background.Samples
import GoldreichFromLpn.Reduction.Errors

/-!
# The samples of a trial, and their positions (Section 5.2)

The new samples of a coordinate begin at the positions of the sample that it reuses. These positions cancel, and the
ones that remain give no sign of the reuse: if they are distinct, they are uniform.

Every coordinate draws both kinds of samples here. So the chance of a repeated position is the same for all reuse maps,
and the trial can do without the paper's Step 5, which evens out this chance.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Finset Function

variable {α : Type} {b n s t : ℕ}

/-- The entries that do not cancel: all of an own sample's, and all but the first of a new sample's. -/
abbrev Place (t s : ℕ) : Type := Own t s × Fin (s + 1) ⊕ New t s × Fin s

/-- The positions at these entries. -/
def positions (I : Drawn t s → Fin (s + 1) → Fin n) : Place t s → Fin n :=
  Sum.elim (fun p => I (.inl p.1) p.2) fun p => I (.inr p.1) p.2.succ

/-- The paper's map `π`, which takes the parities of consecutive groups of bits. -/
def parities (z : Str (t * b)) : Str t := fun v => ∑ j, z (finProdFinEquiv (v, j))

/-- The probability that a trial draws any given distinct positions. -/
def tupleMass (n t s : ℕ) : ℝ :=
  (1 / n.descFactorial (s + 1)) ^ Fintype.card (Own t s) * (n / n.descFactorial (s + 1)) ^ Fintype.card (New t s)

/-- The probability that no position is repeated. -/
def noRepeat (n t s : ℕ) : ℝ := n.descFactorial (Fintype.card (Place t s)) * tupleMass n t s

/-- The reduction works for keys of at least this length. -/
def minLength (t s : ℕ) : ℕ := 2 * Fintype.card (Place t s) ^ 2 + (s + 1)

theorem terms_le (long : minLength t s ≤ n) : s + 1 ≤ n := (Nat.le_add_left ..).trans long

theorem card_place_le (long : minLength t s ≤ n) : Fintype.card (Place t s) ≤ n := by
  have := Nat.le_self_pow two_ne_zero (Fintype.card (Place t s))
  rw [minLength] at long
  omega

theorem half_le_noRepeat [NeZero n] (long : minLength t s ≤ n) : 1 / 2 ≤ noRepeat n t s := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have tuples : (0 : ℝ) < n.descFactorial (s + 1) := Nat.cast_pos.2 (Nat.descFactorial_pos.2 (terms_le long))
  have fewer : (n.descFactorial (s + 1) : ℝ) ≤ n ^ (s + 1) := by exact_mod_cast Nat.descFactorial_le_pow ..
  have likelier : 1 / (n : ℝ) ^ Fintype.card (Place t s) ≤ tupleMass n t s :=
    calc _ = (1 / n ^ (s + 1) : ℝ) ^ Fintype.card (Own t s) * (n / n ^ (s + 1)) ^ Fintype.card (New t s) := by
          rw [show (n / n ^ (s + 1) : ℝ) = 1 / n ^ s by rw [pow_succ]; field_simp, Fintype.card_sum,
            Fintype.card_prod (Own t s), Fintype.card_prod (New t s), Fintype.card_fin, Fintype.card_fin]
          simp only [one_div, inv_pow, ← pow_mul', ← mul_inv, ← pow_add]
      _ ≤ _ := by unfold tupleMass; gcongr
  have birthday := pr_not_injective (ι := Place t s) (α := Fin n)
  rw [Law.pr_not, pr_unif_injective, Fintype.card_fin, div_eq_mul_one_div] at birthday
  have rare : (Fintype.card (Place t s) : ℝ) ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ pos two_pos, one_mul, mul_comm]
    exact_mod_cast (Nat.le_add_right ..).trans long
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left likelier (Nat.cast_nonneg _))

namespace ReuseMap
variable (φ : ReuseMap t s)

/-- The `k (k - 1)` entries that make up the group of the coordinate `v`. -/
def group (v : Fin t) (p : Fin (s + 1) × Fin s) : Place t s :=
  if φ.reuses v = none then .inl ((v, p.2), p.1) else .inr ((v, p.1), p.2)

/-- The entries that make up the output tuple, group after group. -/
def arrange (i : Fin (t * ((s + 1) * s))) : Place t s :=
  φ.group (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm (finProdFinEquiv.symm i).2)

theorem arrange_injective : Injective φ.arrange := fun i i' same => by
  have groups {v v' p p'} (h : φ.group v p = φ.group v' p') : v = v' ∧ p = p' := by
    unfold group at h
    split_ifs at h <;> simp_all [Prod.ext_iff]
  exact finProdFinEquiv.symm.injective (Prod.ext (groups same).1 (finProdFinEquiv.symm.injective (groups same).2))

variable [NeZero s]

/-- **The reused positions cancel.** Without noise, the readings would be the parities of the groups of the output
tuple. -/
theorem read_parity (x : Str n) {I : Drawn t s → Fin (s + 1) → Fin n}
    (heads : ∀ v l, I (.inr (v, l)) 0 = I (.inl (φ.source v)) l) :
    (φ.read fun i => ∑ j, x (I i j)) = parities fun i => x (positions I (φ.arrange i)) := by
  ext v
  rw [parities, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [read, arrange, Equiv.symm_apply_apply, group]
  split_ifs
  · exact sum_comm
  · rw [sum_congr rfl fun l _ => Fin.sum_univ_succ fun j => x (I (.inr (v, l)) j)]
    simp only [sum_add_distrib, heads, add_add_cancel_left]
    rfl

/-- **Steps 2 and 3** draw the own samples from `L`, and then the new samples, each with a prescribed first position. -/
def draw (L : Law α) (tuple : α → Fin (s + 1) → Fin n) : Law (Drawn t s → α) :=
  (L.iid (Own t s)).bind fun own =>
    (Law.pi fun q : New t s => L.cond (tuple · 0 = tuple (own (φ.source q.1)) q.2)).map (Sum.elim own)

theorem mass_draw (L : Law α) (tuple : α → Fin (s + 1) → Fin n) (I : Drawn t s → α) : (φ.draw L tuple).mass I =
    (∏ u, L.mass (I (.inl u))) * ∏ q, (L.cond (tuple · 0 = tuple (I (.inl (φ.source q.1))) q.2)).mass (I (.inr q)) := by
  classical
  have second (own : Own t s → α) (ν : (Own t s → α) → Law (New t s → α)) :
      ((ν own).map (Sum.elim own)).mass I = if own = I ∘ .inl then (ν (I ∘ .inl)).mass (I ∘ .inr) else 0 := by
    split_ifs with h
    · exact h ▸ Law.pr_congr (ν own) fun new => by simp [h, funext_iff]
    · exact Law.pr_eq_zero (ν own) fun new eq => h (eq ▸ rfl)
  rw [draw, Law.mass_bind, Law.ex_congr _ fun own => second own
    fun own => Law.pi fun q : New t s => L.cond (tuple · 0 = tuple (own (φ.source q.1)) q.2), Law.ex_ite, mul_zero,
      add_zero, ← Law.mass_def, Law.mass_pi, Law.mass_pi]
  rfl

variable [NeZero n]

/-- The tuples of these samples. -/
def drawTuples (n : ℕ) [NeZero n] : Law (Drawn t s → Fin (s + 1) → Fin n) :=
  φ.draw (distinct (Fin (s + 1)) n) fun I => I

/-- The noise bits of the samples are independent of their tuples. -/
theorem draw_lpnSample (le : s + 1 ≤ n) (θ : ℝ) (x : Str n) : φ.draw (lpnSample (s + 1) θ x) Prod.fst =
    (φ.drawTuples n).bind fun I => (bernoulliBits (Drawn t s) θ).map fun e i => (I i, ∑ j, x (I i j) + e i) := by
  simp only [drawTuples, draw, lpnSample_cond le]
  simp only [lpnSample, bernoulliBits, Law.iid, Law.pi_bind, Law.pi_map, Law.pi_sumElim]
  refine Law.ext' fun ψ => ?_
  simp only [Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun own => (Law.ex_comm ..).trans (Law.ex_congr _ fun new => Law.ex_congr _ fun e =>
    Law.ex_congr _ fun e' => congrArg ψ (funext ?_))
  rintro (_ | _) <;> rfl

theorem heads_of_mem_support (le : s + 1 ≤ n) {I : Drawn t s → Fin (s + 1) → Fin n} (mem : I ∈ (φ.drawTuples n).support)
    (v : Fin t) (l : Fin (s + 1)) : I (.inr (v, l)) 0 = I (.inl (φ.source v)) l := by
  have possible := pr_distinct_apply_pos (ι := Fin (s + 1)) (n := n) (by simpa using le) 0
  simp only [drawTuples, draw, Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi,
    Law.mem_support_cond (possible _)] at mem
  obtain ⟨own, -, new, begins, rfl⟩ := mem
  exact (begins (v, l)).2

/-- Distinct positions arise from exactly one choice of the tuples, and all these choices are equally likely. -/
theorem pr_positions (le : s + 1 ≤ n) {p : Place t s → Fin n} (inj : Injective p) :
    (φ.drawTuples n).pr (positions · = p) = tupleMass n t s := by
  have le' : Fintype.card (Fin (s + 1)) ≤ n := by simpa using le
  let own (u : Own t s) (l : Fin (s + 1)) : Fin n := p (.inl (u, l))
  let new (q : New t s) : Fin (s + 1) → Fin n := Fin.cons (own (φ.source q.1) q.2) fun j => p (.inr (q, j))
  have unique : (φ.drawTuples n).pr (positions · = p) = (φ.drawTuples n).mass (Sum.elim own new) := by
    refine Law.pr_congr_support _ fun I mem => ⟨fun eq => ?_, fun eq => ?_⟩
    · refine funext (Sum.rec (fun u => ?_) fun q => funext (Fin.cases ?_ fun j => ?_)) <;>
        simp [own, new, ← eq, positions, ← φ.heads_of_mem_support le mem]
    · exact funext (Sum.rec (by simp [eq, positions, own]) (by simp [eq, positions, new]))
  have first (u : Own t s) : (distinct _ n).mass (own u) = 1 / n.descFactorial (s + 1) := by
    rw [mass_distinct le' fun l l' h => by simpa using inj h, Fintype.card_fin]
  have second (q : New t s) :
      ((distinct _ n).cond (· 0 = own (φ.source q.1) q.2)).mass (new q) = n / n.descFactorial (s + 1) := by
    have : Injective (new q) := fun l l' h => by
      cases l using Fin.cases <;> cases l' using Fin.cases <;> simp_all [new, own, inj.eq_iff]
    rw [Law.mass_cond (pr_distinct_apply_pos le' _ _), ite_eq_left (by simp [new]), mass_distinct le' this,
      pr_distinct_apply le', Fintype.card_fin, div_div_eq_mul_div, div_one, one_div, inv_mul_eq_div]
  rw [unique, drawTuples, mass_draw]
  simp only [Sum.elim_inl, Sum.elim_inr, first, second, prod_const, card_univ, tupleMass]

/-- **Unless a position repeats, the output tuple is uniform,** whatever the reuse map is. -/
theorem ex_drawTuples (long : minLength t s ≤ n) (ψ : (Fin (t * ((s + 1) * s)) → Fin n) → ℝ) :
    ((φ.drawTuples n).ex fun I => if Injective (positions I) then ψ fun i => positions I (φ.arrange i) else 0) =
      noRepeat n t s * (distinct _ n).ex ψ := by
  have le := card_place_le long
  have pos : (0 : ℝ) < n.descFactorial (Fintype.card (Place t s)) := Nat.cast_pos.2 (Nat.descFactorial_pos.2 le)
  rw [← distinct_map_comp le φ.arrange_injective, Law.ex_map,
    ← Law.ex_map _ positions fun p => if Injective p then ψ fun i => p (φ.arrange i) else 0, Law.ex_eq_sum_mass,
    Law.ex_eq_sum_mass, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with inj
  · rw [Law.mass_map, φ.pr_positions (terms_le long) inj, mass_distinct le inj, noRepeat]
    field_simp
  · rw [Law.mass_eq_zero (mt (mem_support_distinct le).1 inj)]
    ring

end ReuseMap
end GoldreichFromLpn
