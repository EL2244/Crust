import Vrf.Lattice.Proof.Unpred.Draws
import Vrf.Math.Leftover.Main
/-! # From the clashes to the forms of the page -/
noncomputable section
namespace Vrf.Lattice.Unpred
open Classical Common Vrf.Core Vrf.Math.Negacyclic Vrf.Leftover Finset
open scoped ENNReal
variable {P : Params} {e : ℕ} {S : Secrets P} {c : Fin P.T → ℤ}

theorem real_le {x : ℝ≥0∞} (h : x ≤ 2⁻¹ ^ e) : x.toReal ≤ 2⁻¹ ^ e := by
  simpa using ENNReal.toReal_mono (by simp) h
theorem twice_le {E : Head P → Binding P → State P → State P → Prop} (h : mean (sharedLaw P) (fun A => mean (bindingLaw P)
    fun A7 => clash (withC P c) 1 (E (.make A S) (.make A7 S))) ≤ 2⁻¹ ^ e) : twice P S c E ≤ 2⁻¹ ^ e := by
  refine real_le ?_
  rw [← mean_ind]
  simpa only [mean_bind', mean_pure', clash_one] using h
theorem twice_le_pairs {E : Head P → State P → State P → Prop} (h : pairs P S c E ≤ 2⁻¹ ^ e) :
    twice P S c (fun K _ => E K) ≤ 2⁻¹ ^ e := twice_le (by simp only [mean_const]; exact h)
theorem stuck_of_eq (hq : 1 < P.q) {n : ℕ} {z z' : Vec n} (h : z = z') : Stuck P z z' := fun o => by
  have := Fact.mk hq
  obtain ⟨a, ha⟩ := o 0 1
  simpa [h, red, Digest.Poly.one_apply] using ha 0 (by simp)
theorem pairs_mono {E E' : Head P → State P → State P → Prop} (h : ∀ K y y', E K y y' → E' K y y') :
    pairs P S c E ≤ pairs P S c E' := mean_mono _ fun _ _ => clash_mono fun _ _ _ _ => h _ _ _

/-- The square of a mass is at most the chance of a collision. -/
theorem sq_le_clash {Y T : Type} (p : PMF Y) (f : Y → T) (t : T) :
    mean p (fun y => ind (f y = t)) ^ 2 ≤ clash p 1 fun y y' => f y = f y' := by
  rw [clash_one, sq, ← mean_mul_const]
  refine mean_mono _ fun y _ => ?_
  rw [← mean_mul]
  exact mean_mono _ fun y' _ => (ind_and ..).ge.trans (ind_mono fun h => h.1.trans h.2.symm)
theorem heaviest_sq (K : Head P) (K7 : Binding P) : heaviest K K7 ^ 2 ≤ mean (Draw.exact P) fun x =>
    clash (withC P x.1) 1 fun y y' => bindCells K7 x.1 (y.expand K) = bindCells K7 x.1 (y'.expand K) := by
  rw [heaviest, ENNReal.iSup_pow_of_ne_zero two_ne_zero]
  refine iSup_le fun t => ?_
  rw [← mean_ind_eq, mean_map, mean_exact]
  refine (Proof.sq_mean_le ..).trans (mean_mono _ fun x _ => (sq_le_clash ..).trans (clash_mono fun y hy y' hy' h => ?_))
  rwa [withC_fst hy, withC_fst hy'] at h

theorem page : Page := fun P e hq h => by
  refine ⟨fun S c => ⟨twice_le_pairs (mean_le _ fun _ _ => h.one c), twice_le_pairs (h.two S c),
    twice_le_pairs ((pairs_mono fun _ _ _ => stuck_of_eq hq).trans (h.three S c)),
    fun j hj => twice_le_pairs ((pairs_mono fun _ _ _ => stuck_of_eq hq).trans (h.four S c j hj)),
    fun j hj => twice_le_pairs ((pairs_mono fun _ _ _ => stuck_of_eq hq).trans (h.five S c j hj)),
    fun j hj => twice_le_pairs ((pairs_mono fun _ _ _ => stuck_of_eq hq).trans (h.six S c j hj)),
    fun j hj => twice_le_pairs (h.dot S c j hj), twice_le (h.cells S c)⟩, fun he S => ?_⟩
  intro keys
  have sq : mean keys (fun k => heaviest k.1 k.2 ^ 2) ≤ 2⁻¹ ^ e := by
    refine (mean_mono _ fun k _ => heaviest_sq k.1 k.2).trans ?_
    rw [mean_comm]
    refine mean_le _ fun x _ => ?_
    simpa only [keys, mean_bind', mean_pure'] using h.cells S x.1
  have F := forms _ keys (fun k => heaviest k.1 k.2) _ sq
  refine ⟨F.2.2 _ (pow_le_pow_right_of_le_one' (by simp) (by omega)), real_le ?_⟩
  have := F.2.1 (2⁻¹ ^ ((e - 170) / 2))
  refine (ENNReal.mul_le_mul_iff_right (a := (2⁻¹ ^ ((e - 170) / 2)) ^ 2) (by simp) (by simp)).1 ?_
  refine le_trans (mul_le_mul_right (keys.toOuterMeasure.mono fun k hk => ?_) _) (this.trans ?_)
  · exact le_of_lt (α := ℝ≥0∞) hk
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right_of_le_one' (by simp) (by omega)
end Vrf.Lattice.Unpred
