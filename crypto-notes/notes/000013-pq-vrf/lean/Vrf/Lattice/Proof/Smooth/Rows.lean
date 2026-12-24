import Vrf.Lattice.Proof.Smooth.Core
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Math.Cosets.Main
import Vrf.Math.Negacyclic.Main
/-! # What A·x reaches, and the parts of the draws that may be drawn anew -/
noncomputable section
namespace Vrf.Lattice.Smoothing
open Classical Common Vrf.Leftover Vrf.Lattice.Unpred Vrf.Streams Vrf.Lattice.Streams Vrf.Math Vrf.Math.Negacyclic
open scoped ENNReal
variable {q r n n' : ℕ}

/-- a·x modulo q. -/
def row (a : Fin n' → Digest.Poly 256 (ZMod q)) (x : Vec n') : Digest.Poly 256 (ZMod q) := ∑ l, a l * red q x l
theorem row_add (a b : Fin n' → Digest.Poly 256 (ZMod q)) (x : Vec n') : row (a + b) x = row a x + row b x := by
  simp [row, add_mul, Finset.sum_add_distrib]
theorem cast_row [NeZero q] (a : Fin n' → Digest.Poly 256 (ZMod q)) (z z' : Vec n') (k : Fin 256) :
    (((∑ l, liftVec a l * z l : R) k : ℤ) : ZMod q) - ((∑ l, liftVec a l * z' l : R) k : ℤ) = row a (z - z') k := by
  have e (l) : Ring.cast (ZMod q) (liftVec a l) = a l := Digest.Poly.ext fun u => by simp [liftVec]
  rw [← Ring.cast_apply, ← Ring.cast_apply, ← Digest.Poly.sub_apply]
  simp only [map_sum, map_mul, e, row, red, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem cast_phase [NeZero q] (t : Blocks r n) (D : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) (c : R) (z z' : Vec n') (a i k) :
    ((Layer.phase ⟨t, liftMat D⟩ c z a i k : ℤ) : ZMod q) - (Layer.phase ⟨t, liftMat D⟩ c z' a i k : ℤ) = row (D a i) (z - z') k := by
  rw [← cast_row]; simp [Layer.phase, Mat.app, liftMat]
theorem nonzero {z z' : Vec n} (h : ¬ Agree4 z z') : Cosets.Nonzero (2 ^ 2) (z - z') := by
  simp only [Agree4, not_forall] at h
  obtain ⟨l, u, h⟩ := h
  exact ⟨l, u, fun d => h ((Int.modEq_iff_dvd.2 (by simpa using d)).symm)⟩
theorem reach_places [Pow2 q] {z z' : Vec n'} (h : ¬ Agree4 z z') {π : Fin 2 → Fin n × Fin 256} (hπ : π.Injective) :
    ∀ k ∈ multiples 4 (Fin 2 → Fin r → ZMod q), ∃ D : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q),
      (fun t d => row (D d (π t).1) (z - z') (π t).2) = k := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨g, hg⟩ := Cosets.contains (q := q) 2 _ (nonzero h)
  let y (d : Fin r) (i : Fin n) : Digest.Poly 256 (ZMod q) := .of fun u => Function.extend π (w · d) 0 (i, u)
  refine ⟨fun d i l => y d i * g l, funext fun t => funext fun d => ?_⟩
  have : row (fun l => y d (π t).1 * g l) (z - z') = ((4 : ℕ) : Digest.Poly 256 (ZMod q)) * y d (π t).1 := by
    simp only [row, red, mul_assoc, ← Finset.mul_sum, hg]; rw [mul_comm]; norm_num
  rw [this, Digest.Poly.natCast_mul_apply]
  simp [y, hπ.extend_apply]
theorem reach_one {x : Vec n'} (h : Onto 64 (red q x)) (a : Fin r) (i : Fin n) (k : Fin 256) (g : ZMod q) :
    ∃ D : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q), row (D a i) x k = g := by
  obtain ⟨b, hb⟩ := h k (.of fun _ => g)
  exact ⟨fun _ _ => b, hb k (by simp)⟩
theorem reach_scalar {e : ℕ} {z z' : Vec n'} (h : ¬ Agree4 z z') (k : Fin 256) : ∀ g ∈ multiples 2 (ZMod (2 ^ e)),
    ∃ a : Fin n' → Digest.Poly 256 (ZMod (2 ^ e)), row a (z - z') k = g := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨l, u, h⟩ := nonzero h
  obtain ⟨a, ha⟩ := (Main.oneScalar 256 e 1 _ (z - z') k 0 w fun o => h (Ring.cast_zmod_eq_zero.1 (congrFun o l) u)).1
  exact ⟨a, ha.trans (by simp)⟩

/-! ## Draws -/
theorem near_mat (L q r n n' : ℕ) [NeZero q] : excess (matLaw L q r n n')
    ((unif (Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q))).map liftMat) ≤ runOut L 0 q (256 * n' * n * r) :=
  (excess_le_ofReal (Streams.Main.plant L q r n n').2.2.2).trans ENNReal.ofReal_toReal_le
theorem near_vec (L b n : ℕ) (h : 256 * n ≤ room L 0 (2 ^ b)) : excess ((unif (Stream L)).map fun s => Vec.of n (uniform s 0 (2 ^ b)))
    ((unif (Fin n → Digest.Poly 256 (ZMod (2 ^ b)))).map liftVec) ≤ 0 := by
  refine (excess_le_ofReal (Streams.Main.plant L (2 ^ b) 0 n 0).1.2.2).trans (ENNReal.ofReal_toReal_le.trans ?_)
  simp [runOut, Streams.Main.rare.2 L 0 b _ h]
variable {P : Params}
theorem mean_drawn (g : Lattice.Drawn P → ℝ≥0∞) : mean (drawnLaw P) g =
    mean (sharedLaw P) fun A => mean (bindingLaw P) fun B => mean (inputLaw P) fun b => g (A, B, b) := by simp [drawnLaw]
theorem anew_shared {β : Type} {μ : PMF β} {put : Shared P → β → Shared P} (h : Anew (sharedLaw P) μ put) :
    Anew (drawnLaw P) μ fun u b => (put u.1 b, u.2) := fun g => by
  rw [mean_drawn, mean_drawn, h]
  refine mean_congr _ fun A _ => ?_
  rw [mean_comm]; exact mean_congr _ fun _ _ => mean_comm ..
theorem anew_binding : Anew (drawnLaw P) (bindingLaw P) fun u B => (u.1, B, u.2.2) := fun g => by
  simp only [mean_drawn, mean_const]; exact mean_congr _ fun _ _ => mean_comm ..
theorem anew_input : Anew (drawnLaw P) (inputLaw P) fun u b => (u.1, u.2.1, b) := fun g => by simp only [mean_drawn, mean_const]
theorem mean_pairs (S : Secrets P) (c) (E : Head P → State P → State P → Prop) :
    mean (drawnLaw P) (fun u => clash (withC P c) 1 (E (.make u.1 S))) = pairs P S c E := by simp only [mean_drawn, mean_const, pairs]
theorem anew_none {Y : Type} (p : PMF Y) : Anew p (PMF.pure ()) fun y _ => y := fun g => by simp
theorem anew_masks (c) : ∃ ω, Anew (withC P c) ω fun y w => (y.1, y.2.1, w) :=
  ⟨(withC P c).map (·.2.2), fun g => by simp [withC, Draw.exact, Draw.parts, both]⟩
theorem anew_mask (c) : ∃ ω, Anew (withC P c) ω fun y w => (y.1, y.2.1, y.2.2.1, w) :=
  ⟨(withC P c).map (·.2.2.2), fun g => by simp [withC, Draw.exact, Draw.parts, both]⟩
end Vrf.Lattice.Smoothing
