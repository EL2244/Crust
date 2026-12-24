import Vrf.Ring.Quantum.Proof.Hide.Middle
import Vrf.Ring.Quantum.Proof.Hide.Bridge
import Vrf.Ring.Quantum.Statement.Hide
/-! # Zero knowledge on the code's calls, against quantum queries -/
noncomputable section
namespace Vrf.Ring
open Classical Common Common.Subgaussian Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Setup Hide Fintype
namespace Hide
theorem noDraw_of_reads {Q β : Type} {A : Q → Type} {a o : Q → Bool} {p : Prog Q A β} {k} (h : Reads a o p k) : NoDraw p := by
  induction p generalizing k with
  | ret _ => trivial
  | draw => exact h.elim
  | ask c f ih => exact fun r => ih r (h.2.2 r)
theorem plays_of {G Z St P α : Type} {RG : G → Type} {V : Z → Type} {p : Asker RG V St Unit P α} {j q d h}
    (c : Counted oracles Late.hashes j q d h p) : Late.Plays j q d h p := by
  unfold Late.Plays
  convert c using 2 with x x <;> cases x <;> rfl
end Hide
theorem calledHides : CalledHides := by
  intro S ℓ X M _ W₀ u hS hβ hb G RG E B q d h n hE hB
  have := @Fintype.ofFinite _ (finite_spot (ℓ := ℓ) (X := X) (M := M))
  refine at_side _ hE _ fun side => Hide.split u fun far x => ?_
  let ask := askCall (R₁ := fun _ : Empty => Unit) u far x
  have e (T) : codeOf u (blockOf far T) x = codeAt ask (fun _ => ()) T := funext fun y => (val_askCall T u far x _ y).symm
  have hn (y) : NoDraw ((S.blocks ℓ X M u).run y) := noDraw_map _ (noDraw_each fun _ => noDraw_call _)
  have hr (T y) : val (codeAt ask (fun _ => ()) T) ((S.blocks ℓ X M u).run y) = (hashedModel far).tab T y := e T ▸ val_run u _ x y
  have ne (g) : Nonempty (RG g) := ⟨side (.inr g)⟩
  obtain ⟨c, cn⟩ := player_counted (W₀ := W₀) (run := (S.blocks ℓ X M u).run) (side := side) (ask := ask) (B := B) (m := Late.hashes)
    (fun _ => rfl) (askCall_reads u far x _) hB
  rw [one_mul] at c
  have a (T) := real_desk (W₀ := W₀) (side := side) (askCall_reads u far x Late.hashes) hn (hr T) hS hβ B
  have b (T) := sim_desk (W₀ := W₀) (side := side) (askCall_reads u far x Late.hashes) hn (hr T) (query := Book.query u) (fun l z => by
    rw [← e, ← e, ← val_query, ← fixed_eq_val _ (noDraw_of_reads (query_reads u (o := Sum.isRight) (.inl fun _ => rfl) _ z))]
    exact Math.fixed_via _ _ _ (fun c => by cases c <;> rfl) _) B
  have k₁ := real_ends hb (hashedModel far) (fun _ => ()) (plays_of c) cn
  have k₂ := middle hb hS hβ far (fun _ => ()) (plays_of c) cn
  have k₃ := sim_ends hb (hashedModel far) (fun _ => ()) (plays_of c) cn
  simp only [Math.fixed_fill, e]
  refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (congrArg _ ((congrArg _ (funext a)).trans (mean_bind ..).symm))
    (congrArg _ ((congrArg _ (funext b)).trans (mean_bind ..).symm)))) ?_
  rw [Nat.cast_one, one_mul, abs_le] at k₁ k₂ k₃
  have : S.hiding' X M (Core.work q d h) n = √(Core.work q d h * (1 / card S.Seed)) + n * (S.whole X M).faker.stuck +
      2 * ends S (Core.work q d h) n := by rw [mul_one_div]; rfl
  rw [this]
  exact abs_le.2 ⟨by linarith! [k₁.1, k₂.1, k₃.2], by linarith! [k₁.2, k₂.2, k₃.1]⟩
theorem calledHidesAt : CalledHidesAt := fun S ℓ X M _ W₀ u h G RG E B q d k n hE hB =>
  (calledHides S ℓ X M W₀ u h.exact h.basis h.loose G RG E B q d k n hE hB).trans_eq (by
    simp only [hiding', renewing, h.seed, h.salt, h.digest]; push_cast; norm_num; ring)
theorem prefixFigures : PrefixFigures := fun W n hW hn => by
  have s (a b : ℝ) (c : ℝ) (hc : 0 ≤ c) (h : a ≤ c ^ 2 * b) : √a ≤ c * √b := by
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt h
  have two : 2 * prefixes (2 ^ 128) W n + 8 * prefixes (2 ^ 256) W n ≤ 3 * √(W * n / 2 ^ 128) + 2 * n ^ 2 / 2 ^ 128 := by
    have a := s (W * (n / 2 ^ 256)) (W * n / 2 ^ 128) (1 / 8) (by norm_num) (by have := mul_nonneg hW hn; linarith)
    have := sq_nonneg n
    simp only [prefixes, ← mul_div_assoc] at a ⊢; linarith
  refine ⟨fun l => ?_, two, fun l l' => two.trans ?_⟩
  · have m := mul_le_mul_of_nonneg_left l hW
    have a : √(W * (n / 2 ^ 192)) ≤ √(W / 2 ^ 128) := Real.sqrt_le_sqrt (by linarith)
    have b := s (W * (n / 2 ^ 256)) W (1 / 2 ^ 96) (by norm_num) (by linarith)
    have c : n ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ hn l 2
    simp only [prefixes]; linarith
  · have a := s (W * n / 2 ^ 128) 1 (1 / 2 ^ 16) (by norm_num) (by have := mul_le_mul l' l hn (by norm_num); linarith)
    have c : n ^ 2 ≤ (2 ^ 32) ^ 2 := pow_le_pow_left₀ hn l 2
    rw [Real.sqrt_one] at a; linarith
end Vrf.Ring
