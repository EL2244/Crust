import ThreeXors.KinderWorld.Statements
import ThreeXors.KinderWorld.Garbling
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces

/-! # Choosing the sizes

The noise must have inner dimension below N/4, and pads of two sizes are needed for that. The input pads are chosen first, small
enough that each input can have one. Their keys fix the labels, which fix the size of the circuit. The gate pads are chosen next,
small enough that each gate can have one. Their keys are much longer, but the circuit never handles them. Then come J and N. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Filter Complexity Cryptography BeyondAlekhnovich Shared

/-! ## A sum of products is a product -/

section Products
variable {M N r r' u v u' v' h k t : ℕ}

theorem product_bilinear : IsBilinear (product : Left N r × Right M N r → _) where
  add_left P P' Q := funext fun j => by
    simp only [product, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel
  add_right P Q Q' := funext fun j => by
    simp only [product, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel

theorem isBorderNoise_product (f : Left N r × Right M N r) : IsBorderNoise r r (product f) :=
  ⟨f.1.1, f.1.2, fun j => ⟨(f.2 j).1, (f.2 j).2, rfl⟩⟩

theorem mul_side_by_side (A : Matrix (Fin N) (Fin r) F2) (A' : Matrix (Fin N) (Fin r') F2) (B : Matrix (Fin r) (Fin N) F2)
    (B' : Matrix (Fin r') (Fin N) F2) :
    A * B + A' * B' = Matrix.of (fun i => Fin.append (A i) (A' i)) * Matrix.of fun l j => Fin.append (B · j) (B' · j) l := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add]

theorem isBorderNoise_add {E E' : Fin M → Mat N} (hE : IsBorderNoise u v E) (hE' : IsBorderNoise u' v' E') :
    IsBorderNoise (u + u') (v + v') (E + E') := by
  obtain ⟨P₁, P₂, hE⟩ := hE
  obtain ⟨P₁', P₂', hE'⟩ := hE'
  refine ⟨.of fun i => Fin.append (P₁ i) (P₁' i), .of fun l j => Fin.append (P₂ · j) (P₂' · j) l, fun j => ?_⟩
  obtain ⟨Q₁, Q₂, e⟩ := hE j
  obtain ⟨Q₁', Q₂', e'⟩ := hE' j
  rw [Pi.add_apply, e, e', add_add_add_comm, mul_side_by_side P₁, mul_side_by_side Q₂]
  exact ⟨_, _, rfl⟩

theorem isBorderNoise_sum {E : Fin t → Fin M → Mat N} (each : ∀ g, IsBorderNoise r r (E g)) :
    IsBorderNoise (t * r) (t * r) (∑ g, E g) := by
  induction t with
  | zero => exact ⟨0, 0, fun _ => ⟨0, 0, by simp⟩⟩
  | succ t ih =>
    rw [Fin.sum_univ_castSucc, add_one_mul]
    exact isBorderNoise_add (ih fun _ => each _) (each _)

theorem isBorderNoise_leftBehind {pad : Law (Pad k (Fin M → Mat N) (Left N r × Right M N r))} {E : Fin M → Mat N}
    (drawn : E ∈ (leftBehind (Fin h) t (pad.map fun p => product p.factors) (product (r := r'))).support) :
    IsBorderNoise (h * r + t * r') (h * r + t * r') E := by
  simp only [leftBehind, Law.mem_support_bind, Law.mem_support_pi, Law.mem_support_map, mem_support_law] at drawn
  obtain ⟨inputs, from_pads, gates, rfl⟩ := drawn
  refine isBorderNoise_add (isBorderNoise_sum fun v => ?_) (isBorderNoise_sum fun g => isBorderNoise_product _)
  obtain ⟨p, -, e⟩ := from_pads v
  exact e ▸ isBorderNoise_product _

/-! ## Anyone can draw the noise -/

theorem samplable_leftBehind {σ d m e c : ℕ} {padProduct : ∀ n, Law (Fin (n ^ d + 1) → Mat (n ^ m))}
    (of_pad : Samplable padProduct) :
    Samplable fun n => leftBehind (Fin (n ^ σ + 1)) (n ^ e) (padProduct n) (product (r := n ^ c)) := by
  obtain ⟨uniformProduct, of_gate, same⟩ : ∃ D : ∀ n, Law (Fin (n ^ d + 1) → Mat (n ^ m)),
      Samplable D ∧ ∀ n, D n = law (product (r := n ^ c)) :=
    ⟨fun n => law (product (r := n ^ c)), by unfold product; efficient, fun _ => rfl⟩
  have as_sum (n : ℕ) : leftBehind (Fin (n ^ σ + 1)) (n ^ e) (padProduct n) (product (r := n ^ c)) =
      (((padProduct n).iid (Fin (n ^ σ + 1))).prod ((uniformProduct n).iid (Fin (n ^ e)))).map
        fun E => ∑ v, E.1 v + ∑ j, E.2 j := by
    simp only [same, Law.iid, ← law_pi_eq_pi]
    rfl
  simp only [as_sum]
  efficient [of_pad.call, of_gate.call]

end Products

/-! ## Three inequalities between powers of n -/

section Powers
variable {n σ a b e m : ℕ}

theorem enough_gates (large : 9 ≤ n) : n ^ b + 4 * (n ^ σ + 1) * n ^ a ≤ n ^ (σ + a + b + 1) := by
  have le {i : ℕ} (h : i ≤ σ + a + b) := Nat.pow_le_pow_right (by omega : 0 < n) h
  calc _ = n ^ b + 4 * n ^ (σ + a) + 4 * n ^ a := by ring
    _ ≤ n ^ (σ + a + b) * 9 := by linarith [@le b (by omega), @le (σ + a) (by omega), @le a (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ large

theorem enough_entries (large : 4 ≤ n) (more_gates : σ ≤ e) : n ^ σ + 1 + n ^ e * (n ^ a + 1) ≤ n ^ (e + a + 1) := by
  have le {i : ℕ} (h : i ≤ e + a) := Nat.pow_le_pow_right (by omega : 0 < n) h
  calc _ = n ^ σ + 1 + n ^ (e + a) + n ^ e := by ring
    _ ≤ n ^ (e + a) * 4 := by linarith [@le σ (by omega), Nat.one_le_pow (e + a) n (by omega), @le e (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ large

theorem thin_enough (large : 25 ≤ n) (hσ : σ < m) (he : e < m) :
    8 * ((n ^ σ + 1) * n ^ (m - (σ + 1)) + n ^ e * n ^ (m - (e + 1))) < n ^ m := by
  have all {i : ℕ} (h : i < m) : n ^ i * n ^ (m - (i + 1)) = n ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have one : n ^ (m - (σ + 1)) ≤ n ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have room : n ^ (m - 1) * 25 ≤ n ^ m := (Nat.mul_le_mul_left _ large).trans_eq (by rw [← pow_succ]; congr 1; omega)
  have pos : 0 < n ^ (m - 1) := Nat.pow_pos (by omega)
  rw [add_one_mul, all hσ, all he]
  omega

end Powers

/-! ## The theorem -/

theorem choose_sizes (pads : LowRankPadsExist) (labels : HardHintProblemsExist) : ∃ d m D, IsGoodNoise d m D := by
  -- There are n^σ + 1 inputs, and their pads have keys of n^a bits.
  obtain ⟨σ, labels⟩ := labels
  obtain ⟨a, for_inputs⟩ := pads (σ + 1)
  -- With labels of that length the circuit has n^e gates, and their pads have keys of n^a' bits.
  obtain ⟨H, b, small, hard⟩ := labels a
  let e := σ + a + b + 1
  obtain ⟨a', for_gates⟩ := pads (e + 1)
  -- T has J = n^d entries, and N = n^m is large enough for both kinds of pad.
  let d := e + a' + 1
  obtain ⟨m, ⟨inputPad, samplable, input_pads⟩, ⟨gatePad, -, gate_pads⟩, large⟩ :=
    ((for_inputs d).and ((for_gates d).and (eventually_gt_atTop e))).exists
  refine ⟨d, m, fun n => leftBehind (Fin (n ^ σ + 1)) (n ^ e) ((inputPad n).map fun p => product p.factors)
    (product (r := n ^ (m - (e + 1)))), ?sample, ?low_rank, ?hides⟩
  case sample => exact samplable_leftBehind samplable
  case low_rank =>
    filter_upwards [eventually_ge_atTop 25] with n hn E drawn
    have thin := thin_enough hn (by omega : σ < m) large
    exact ⟨_, _, isBorderNoise_leftBehind drawn, by linarith⟩
  case hides =>
    let B (n : ℕ) := n ^ e + (n ^ d + 1 + (n ^ σ + 1) * (n ^ a + 1)) * ((n ^ d + 1) * (n ^ m * n ^ m)) + 1
    refine (hard.and (input_pads.and gate_pads)).of_reduces
      (.linear (a := fun _ => 1) (t := fun n => 2 * B n ^ 2 + 2) (m := fun n => 2 * (n ^ σ + n ^ e + 3))
        (fun _ _ _ _ _ h hS hε => ⟨h.1.mono hS (by linarith), h.2.1.mono hS hε, h.2.2.mono hS hε⟩)
        (fun _ _ _ _ _ => Indist.mono) (by fun_prop) (by unfold B; fun_prop) (by fun_prop) ?_)
    filter_upwards [small, eventually_ge_atTop 9] with n small hn S ε _ assumed
    rw [one_mul, ← add_assoc] at assumed
    have := garbling (B := B n) (J := n ^ d) product_bilinear small (enough_gates hn) (enough_entries (by omega) (by omega))
      (by simp [B, e]) assumed.1 assumed.2.1 assumed.2.2
    exact Indist.mono this le_rfl (by push_cast; rfl)

end ThreeXors.KinderWorld
