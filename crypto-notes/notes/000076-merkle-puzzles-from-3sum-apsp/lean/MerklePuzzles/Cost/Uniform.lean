import MerklePuzzles.Cost.Samples
import Shared.Probability.Coupling

/-!
# Drawing uniform elements

A number of `log² n` random bits is negligibly far from uniform modulo any number of `O(log n)` bits.
-/

noncomputable section
namespace MerklePuzzles

/-- A uniform number below `R` is almost uniform modulo a much smaller `m`. -/
theorem close_unif_mod (m R : ℕ) [NeZero m] [NeZero R] :
    Close (m / R) (law fun v : Fin R => (v.val : ZMod m)) (unif (ZMod m)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  have hR : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_neZero R
  refine (close_of_mass_ratio (ε := m / R) (bad := fun _ => False) (by positivity) fun z _ _ => ?_).mono (by simp)
  have lt (i : Fin (R / m)) : m * i + z.val < R := by
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt i.2)
    have := Nat.mul_div_le R m
    have := ZMod.val_lt z
    rw [Nat.mul_succ] at *
    omega
  have many : R / m ≤ Nat.card {v : Fin R // (v.val : ZMod m) = z} := by
    simpa using Nat.card_le_card_of_injective
      (fun i : Fin (R / m) => (⟨⟨_, lt i⟩, by simp⟩ : {v : Fin R // (v.val : ZMod m) = z}))
      fun i j eq => Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero m)
        (Nat.add_right_cancel (congrArg (·.val.val) eq)))
  have : (R : ℝ) ≤ m * (Nat.card {v : Fin R // (v.val : ZMod m) = z} + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ R (Nat.pos_of_neZero m)).le.trans
      (Nat.mul_le_mul_left m (Nat.succ_le_succ many))
  rw [mass_unif, ZMod.card, Law.mass, law, Law.pr_map, pr_unif',
    show Nat.card (Fin R) = R by simp, le_div_iff₀ hR,
    show (1 - m / R : ℝ) * (1 / m) * R = (R - m) / m by field_simp, div_le_iff₀ hm]
  linarith

variable [Scale] [Model] {I J X Y Ω Ξ : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {a b s t : ℝ}

@[locality] theorem Local.zmod_pow {q k : ℕ → ℕ} [param : Param q] [∀ N, NeZero (q N)] [Param k] [Small k]
    {z : ∀ N, X N → ZMod (q N)} {i : ∀ N, X N → Fin (k N)} (hz : Local z) (hi : Local i) :
    Local fun N x => z N x ^ (i N x).val := by
  obtain ⟨_, _⟩ := param.poly
  have loop := Fast.loop (a := 0) (X := fun N => ZMod (q N) × ℕ) k (fun _ p t => p.1 ^ min t p.2)
    (next := fun _ p => if p.2.1 < p.1.2 then p.2.2 * p.1.1 else p.2.2)
    ((Fast.of_local (f := fun _ _ => 1)).of_eq fun _ _ => by simp) .of_local fun N p t _ => by
      dsimp only
      split_ifs
      · rw [← pow_succ]; congr 1; omega
      · congr 1; omega
  exact (loop.toLocal.comp (hz.pair hi.fin_val)).of_eq fun N x => by dsimp only; rw [min_eq_right (i N x).2.le]

/-- A uniform element is drawn at the cost `n ^ (a + o(1))`. -/
class Drawable (Ω : ℕ → Type) [∀ N, Stored (Ω N)] [∀ N, Finite (Ω N)] [∀ N, Nonempty (Ω N)]
    (a : outParam ℝ) : Prop where
  samples : Samples a fun N (_ : Unit) => unif (Ω N)

private theorem samples_residue (m : ℕ → ℕ) [param : Param m] [∀ N, NeZero (m N)] :
    Samples 0 fun N (_ : Unit) => unif (ZMod (m N)) := by
  refine ⟨⟨repetitions, fun N p => ∑ i, ((p.2 i).toNat : ZMod (m N)) * ((2 : ℕ) : ZMod (m N)) ^ i.val, _, inferInstance,
    inferInstance, .of_local, (Negligible.pow_repetitions (p := 2⁻¹) (by norm_num) (by norm_num)).mul param.poly,
    fun N _ => ?_⟩, inferInstance⟩
  convert (close_unif_mod (m N) (2 ^ repetitions N)).symm using 1
  · rw [inv_pow, div_eq_mul_inv]; push_cast; rfl
  refine Law.ext' fun φ => Eq.trans ?_ (ex_unif_equiv (Ω := Fin (2 ^ repetitions N))
    (number (J := Fin (repetitions N) → Bool)) fun v => φ v.val)
  refine Law.ex_congr _ fun coins => congrArg φ (Eq.trans ?_ (congrArg Nat.cast (number_table coins).symm))
  have digit (b : Bool) : (number b).val = b.toNat := by cases b <;> rfl
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, digit]
  rfl

variable [∀ N, Stored (Ω N)] [∀ N, Finite (Ω N)] [∀ N, Nonempty (Ω N)]
  [∀ N, Stored (Ξ N)] [∀ N, Finite (Ξ N)] [∀ N, Nonempty (Ξ N)]

protected theorem Samples.unif [h : Drawable Ω t] [hX : Sized X s] (le : max s t ≤ a := by exponents) :
    Samples a fun N (_ : X N) => unif (Ω N) :=
  have := hX.nonneg
  (h.samples.mono (b := a)).comp (u := fun _ _ => ()) .of_local

/-- Draw a uniform element, and go on. -/
theorem Samples.draw {k : ∀ N, X N → Ω N → Law (Y N)} [Drawable Ω t] [Sized X s]
    (h : Samples a fun N (p : X N × Ω N) => k N p.1 p.2) (le : max s t ≤ a := by exponents) :
    Samples a fun N x => (unif (Ω N)).bind (k N x) := (Samples.unif le).bind h

instance (priority := low) [∀ N, Numbered (Ω N)] [Index Ω] [h : Sized Ω t] : Drawable Ω t := by
  have (N : ℕ) : NeZero (count (Ω N)) := ⟨(number (Classical.arbitrary (Ω N))).pos.ne'⟩
  exact ⟨(((samples_residue fun N => count (Ω N)).mono h.nonneg).step
    fun N _ z => (number.symm ⟨(number z).val, (number z).2⟩ : Ω N)).of_eq
    fun N _ => law_bijective ((number (J := ZMod (count (Ω N)))).trans (number (J := Ω N)).symm).bijective⟩

instance [h : Drawable Ω a] [h' : Drawable Ξ b] : Drawable (fun N => Ω N × Ξ N) (max a b) := by
  have := h.samples.output
  have := h'.samples.output
  have := h.samples.nonneg
  have second : Samples (max a b) fun N (_ : Unit × Ω N) => unif (Ξ N) := .unif
  exact ⟨(Samples.draw (k := fun N _ ω => (unif (Ξ N)).map fun ξ => (ω, ξ)) (second.step fun _ p ξ => (p.2, ξ))).of_eq
    fun _ _ => unif_prod.symm⟩

variable [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [∀ N, Finite (J N)]

instance [Count J a] [h : Drawable Ω b] : Drawable (fun N => J N → Ω N) (a + b) :=
  have := h.samples.nonneg
  have := Count.nonneg J
  ⟨(Samples.each (a := a + b) (u := fun N (_ : Unit) (_ : J N) => ()) .of_local h.samples).of_eq
    fun _ _ => (unif_pi _).symm⟩

end MerklePuzzles
