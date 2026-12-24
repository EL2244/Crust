import ShannonKEM.GeneralForm.Channel
import ShannonKEM.Background.NoiseBits
import ShannonKEM.Background.TermOfSum
import ShannonKEM.Specification.Sampler.FirstPassingDraw
/-! This file proves that the draws in one group of the sampler for secret vectors are the
mixed-radix digits of a single number (`pick_run`), and that this number is nearly uniform if the
group reads enough uniform bits (`near`). If the number is exactly uniform, a group of `i` draws
turns a uniform vector of weight `j` into a uniform vector of weight `j + i` (`many`). -/
noncomputable section
namespace ShannonKEM.Slots.Groups
open Classical Counting Sum Basic Scheme
variable {a b t l n j m w s W P : ℕ} {α β : Type} {σ x ε : ℚ}
/-- The fraction left after `i` products is that of one product with the falling factorial. -/
theorem left_eq {v : ℕ} (h : v < 2 ^ w) : ∀ i, left w m v i = v * Nat.descFactorial m i % 2 ^ w
  | 0 => by rw [left, Nat.descFactorial_zero, Nat.mul_one, Nat.mod_eq_of_lt h]
  | i + 1 => by rw [left, left_eq h i, Nat.descFactorial_succ, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (m - i)]
/-- `run m f i R` sets `i` more positions of the vector `f`, which are chosen by the mixed-radix
digits of `R`. -/
def run (m : ℕ) (f : Fin a ⊕ Fin b → Bit) : ℕ → ℕ → Fin a ⊕ Fin b → Bit
  | 0, _ => f
  | i + 1, R => Scheme.add (run m f i (R / (m - i))) (R % (m - i))
/-- The ranks of a group are the mixed-radix digits of the integer part of that product. -/
theorem pick_run {v : ℕ} {d : ℕ → ℕ} (h : v < 2 ^ w) : ∀ i, j + i ≤ a + b → (∀ c, c < i → d (j + c) = left w (a + b - j) v c * (a + b - (j + c)) / 2 ^ w) →
    (Scheme.vectorOfRanks d (j + i) : Fin a ⊕ Fin b → Bit) = run (a + b - j) (Scheme.vectorOfRanks d j) i (v * Nat.descFactorial (a + b - j) i / 2 ^ w)
  | 0, _, _ => rfl
  | i + 1, q, e => by
    show Scheme.add (Scheme.vectorOfRanks d (j + i)) (d (j + i) % (a + b - (j + i))) = _
    rw [run, Nat.descFactorial_succ, Nat.mul_comm (a + b - j - i), pick_run h i (by omega) fun c o => e c (by omega), e i (by omega), left_eq h, Nat.sub_sub, ← Nat.mul_assoc, Nat.div_div_eq_div_mul,
      Nat.mul_div_mul_right _ _ (show 0 < a + b - (j + i) by omega), ← Nat.mul_mod_mul_right, Nat.mod_mul_right_div_self, Nat.mod_mod]
theorem idx_spec {l : List α} {x : α} (h : x ∈ l) : Scheme.idx l x < l.length ∧ l[Scheme.idx l x]? = some x :=
  ⟨List.idxOf_lt_length_of_mem h, (List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)).trans (congrArg some (List.getElem_idxOf _))⟩
/-- Every number below `2 ^ n` is written by some `n` bits. -/
theorem nums : ∀ n v : ℕ, v < 2 ^ n → ∃ x : ℕ → Bit, toNumber x n = v
  | 0, v, h => ⟨fun _ => 0, by rw [toNumber_zero]; omega⟩
  | n + 1, v, h => let ⟨x, e⟩ := nums n (v / 2) (by rw [Nat.pow_succ] at h; omega)
    ⟨fun | 0 => (v : Bit) | i + 1 => x i, by
      rw [toNumber_succ]
      show (v : Bit).val + 2 * toNumber x n = v
      rw [ZMod.val_natCast]; omega⟩
attribute [local irreducible] avg
/-- Setting a uniformly chosen zero position of a uniform vector of weight `j` to one gives a
uniform vector of weight `j + 1`. -/
theorem one (q : j < a + b) {c : ℕ} (hc : c = a + b - j) (Φ : (Fin a ⊕ Fin b → Bit) → ℚ) :
    (avg fun f : OfWeight (Fin a ⊕ Fin b) (j + 1) => Φ f.1) = avg fun f : OfWeight (Fin a ⊕ Fin b) j => avg fun r : Fin c => Φ (Scheme.add f.1 r) := by
  subst hc
  have sz : Nat.card (Fin a ⊕ Fin b) = a + b := by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have : Nonempty (Fin (a + b - j)) := ⟨⟨0, by omega⟩⟩
  have st (Φ : (Fin a ⊕ Fin b → Bit) → ℚ) := Basic.step (Φ := Φ) (Ψ := fun f => avg fun r : Fin (a + b - j) => Φ (Scheme.add f r)) (j := j) (by omega) fun f => le_of_eq (by
    obtain ⟨-, mm, nn⟩ := free_spec f.1
    rw [show (cn fun x => f.1 x = 1) = j from f.2] at nn
    obtain ⟨e, he⟩ := axiomOfChoice fun r : Fin (a + b - j) => add_eq f.1 f.2 q r
    simp only [Nat.mod_eq_of_lt (Fin.isLt _)] at he
    have mean := sum_avg fun r : Fin (a + b - j) => Φ (Scheme.add f.1 r)
    rw [Nat.card_fin, Nat.cast_sub q.le] at mean
    rw [sz, ← mean]
    refine (Fintype.sum_of_injective e (fun r r' u => Fin.ext (by rw [(he r).2.1, (he r').2.1, u])) _ _
      (fun x u => ?_) fun r => ?_).symm
    · rw [ind_neg fun z => ?_, Rat.zero_mul]
      have p := idx_spec ((mm _).2 z)
      have p' := he ⟨_, nn ▸ p.1⟩
      have p2 := (idx_spec ((mm _).2 p'.1)).2
      rw [← p'.2.1] at p2
      exact u ⟨_, Option.some.inj (p2.symm.trans p.2)⟩
    · rw [ind_pos (he r).1, Rat.one_mul, (he r).2.2])
  have s1 := st Φ
  have s2 := st fun f => -1 * Φ f
  simp only [avg_mul] at s2
  generalize (avg fun f : OfWeight (Fin a ⊕ Fin b) (j + 1) => Φ f.1) = u at *
  generalize (avg fun f : OfWeight (Fin a ⊕ Fin b) j => avg fun r : Fin (a + b - j) => Φ (Scheme.add f.1 r)) = v at *
  keep s1 s2; lin
/-- The quotient and the remainder of a uniform number are uniform and independent. -/
theorem avg_div_mod {N : ℕ} (h : N = n * m) (G : ℕ → ℕ → ℚ) :
    (avg fun R : Fin N => G (R / m) (R % m)) = avg fun i : Fin n => avg fun c : Fin m => G i c := by
  subst h
  exact (avg_inv Basic.rp Basic.pr pr_rp rp_pr fun p : Fin n × Fin m => G p.1 p.2).trans (avg_prod _)
/-- The digits of a uniform number take a uniform vector of weight `j` to one of weight `j + i`. -/
theorem many : ∀ i, j + i ≤ a + b → ∀ Φ : (Fin a ⊕ Fin b → Bit) → ℚ,
    (avg fun f : OfWeight (Fin a ⊕ Fin b) (j + i) => Φ f.1) = avg fun f : OfWeight (Fin a ⊕ Fin b) j => avg fun R : Fin (Nat.descFactorial (a + b - j) i) => Φ (run (a + b - j) f.1 i R)
  | 0, _, Φ => avg_congr fun f => (avg_const (α := Fin 1) _).symm
  | i + 1, q, Φ => (one (j := j + i) q (Nat.sub_sub ..) Φ).trans ((many i (by omega) fun f => avg fun r : Fin (a + b - j - i) => Φ (Scheme.add f r)).trans (avg_congr fun f =>
      (avg_div_mod ((Nat.descFactorial_succ (a + b - j) i).trans (Nat.mul_comm ..))
        fun R r => Φ (Scheme.add (run (a + b - j) f.1 i R) r)).symm))
/-- The number of `v < W` with `v * P / W = R` is `W / P` or `W / P + 1`, where the divisions round
down. -/
theorem count (W0 : 0 < W) (R : Fin P) : W / P ≤ Nat.card {v : Fin W // v * P / W = R} ∧ Nat.card {v : Fin W // v * P / W = R} ≤ W / P + 1 := by
  have P0 := Nat.zero_lt_of_lt R.2
  obtain ⟨c, c1, c2⟩ : ∃ c, R * W ≤ c * P ∧ c * P < R * W + P := ⟨(R * W + (P - 1)) / P, by
    have := Nat.div_add_mod' (R * W + (P - 1)) P; have := Nat.mod_lt (R * W + (P - 1)) P0; omega⟩
  have d1 := Nat.div_add_mod' W P
  have d2 := Nat.mod_lt W P0
  have d3 := Nat.mul_le_mul_right W (Nat.succ_le_of_lt R.2)
  rw [Nat.succ_mul, Nat.mul_comm P] at d3
  have iff (v : ℕ) : v * P / W = R ↔ R * W ≤ v * P ∧ v * P < R * W + W := by rw [Nat.div_eq_iff W0]; omega
  have lo (i : Fin (W / P)) : R * W ≤ (c + i) * P ∧ (c + i) * P < R * W + W := by
    have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt i.2); rw [Nat.succ_mul] at this; rw [Nat.add_mul]; omega
  have hi (v : {v : Fin W // v * P / W = R}) : c < v.1 + 1 ∧ v.1 < c + (W / P + 1) := by
    have := (iff _).1 v.2
    constructor <;> refine Nat.lt_of_mul_lt_mul_right (a := P) ?_ <;> simp only [Nat.add_mul, Nat.one_mul] <;> omega
  have x := cast_card_le (β := {v : Fin W // v * P / W = R}) (fun i : Fin (W / P) => ⟨⟨c + i, Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (lo i).2 d3)⟩, (iff _).2 (lo i)⟩)
    fun i i' q => Fin.ext (Nat.add_left_cancel (congrArg (·.1.1) q))
  have y := cast_card_le (fun v : {v : Fin W // v * P / W = R} => (⟨v.1 - c, by have := hi v; omega⟩ : Fin (W / P + 1))) fun v v' q => Subtype.ext (Fin.ext (by
    have := hi v; have := hi v'; have : v.1.1 - c = v'.1.1 - c := congrArg Fin.val q; omega))
  rw [Nat.card_fin] at x y
  exact ⟨Rat.natCast_le_natCast.1 x, Rat.natCast_le_natCast.1 y⟩
/-- Scaling a uniform number below `W` down to one below `P ≤ ε W` is uniform up to the factors
`1 - ε` and `1 + ε`. -/
theorem near (W0 : 0 < W) (P0 : 0 < P) (h : P ≤ ε * W) (G : ℕ → ℚ) (q : ∀ R, 0 ≤ G R) :
    (1 - ε) * (avg fun R : Fin P => G R) ≤ (avg fun v : Fin W => G (v * P / W)) ∧ (avg fun v : Fin W => G (v * P / W)) ≤ (1 + ε) * avg fun R : Fin P => G R := by
  have e : (∑ v : Fin W, G (v * P / W)) = ∑ R : Fin P, G R * Nat.card {v : Fin W // v * P / W = R} := by
    simp only [cast_card_subtype (κ := Fin W), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun v => ?_
    rw [Fintype.sum_eq_single (⟨v * P / W, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_le v.2 (Nat.le_refl _) P0)⟩ : Fin P) fun R u => by rw [ind_neg fun z => u (Fin.ext z.symm), Rat.mul_zero], ind_pos rfl, Rat.mul_one]
  have lo : (∑ R : Fin P, G R) * (W / P : ℕ) ≤ ∑ v : Fin W, G (v * P / W) := by
    rw [e, Finset.sum_mul]; exact Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (count W0 R).1) (q _)
  have hi : (∑ v : Fin W, G (v * P / W)) ≤ (∑ R : Fin P, G R) * (W / P + 1 : ℕ) := by
    rw [e, Finset.sum_mul]; exact Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (count W0 R).2) (q _)
  have : Nonempty (Fin P) := ⟨⟨0, P0⟩⟩
  have : Nonempty (Fin W) := ⟨⟨0, W0⟩⟩
  have z : 0 ≤ avg fun R : Fin P => G R := avg_nonneg fun _ => q _
  have y1 := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.mul_div_le W P)) z
  have y2 := mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.le_of_lt (Nat.lt_mul_div_succ W P0))) z
  have y3 := mul_le_mul_of_nonneg_left h z
  rw [sum_avg, sum_avg, Nat.card_fin, Nat.card_fin] at lo hi
  rw [Rat.natCast_mul] at y1 y2
  rw [Nat.cast_succ] at hi y2
  have p : (0 : ℚ) < W := Rat.natCast_pos.2 W0
  generalize (avg fun R : Fin P => G R) = u at *; generalize (avg fun v : Fin W => G (v * P / W)) = v at *; generalize ((W / P : ℕ) : ℚ) = c at *
  exact ⟨Rat.le_of_mul_le_mul_left (by keep lo y2 y3; lin) p, Rat.le_of_mul_le_mul_left (by keep hi y1 y3; lin) p⟩
open ReedSolomon (val)
/-- Uniform bits write a uniform number. -/
theorem bits (G : ℕ → ℚ) : (avg fun y : Fin w → Bit => G (val y)) = avg fun v : Fin (2 ^ w) => G v :=
  avg_bij (fun y : Fin w → Bit => (⟨val y, num_lt w _⟩ : Fin (2 ^ w))) (fun y z q => funext fun k => by simpa only [bitAt, dite_eq_left k.2] using (num_inj w _ _).1 (congrArg Fin.val q) k k.2)
    (fun v => let ⟨x, e⟩ := nums w v v.2; ⟨fun i => x i, Fin.ext (((num_inj w (bitAt fun i : Fin w => x i) x).2 fun i o => dite_eq_left o).trans e)⟩) fun v => G v
/-- On a uniform input, `φ` takes each value at least `σ` times as often as the uniform distribution
does. -/
def Low (σ : ℚ) (φ : α → β) : Prop := ∀ f : β → ℚ, (∀ b, 0 ≤ f b) → σ * avg f ≤ avg fun a => f (φ a)
/-- For independent copies the factors multiply. -/
theorem Low.pi [Finite α] [Finite β] {φ : α → β} (h : Low σ φ) (σ0 : 0 ≤ σ) : ∀ l, Low (σ ^ l) fun (G : Fin l → α) i => φ (G i)
  | 0 => fun f _ => by rw [avg_nil f fun i => φ i.elim0, avg_nil _ Fin.elim0, pow_zero, one_mul]
  | l + 1 => fun f q => by
    rw [avg_cons f, avg_cons, pow_succ, Rat.mul_assoc, ← avg_mul σ]
    refine Rat.le_trans (h.pi σ0 l (fun G => σ * avg fun y => f (Matrix.vecCons y G)) fun G => Rat.mul_nonneg σ0 (avg_nonneg fun _ => q _)) (avg_le fun G => ?_)
    simp only [cons_map]
    exact h (fun y => f (Matrix.vecCons y fun i => φ (G i))) fun _ => q _
/-- Bernoulli's inequality. -/
theorem shrink (h : x ≤ 1) : ∀ k : ℕ, 1 - k * x ≤ (1 - x) ^ k := fun k => by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) k
end ShannonKEM.Slots.Groups
