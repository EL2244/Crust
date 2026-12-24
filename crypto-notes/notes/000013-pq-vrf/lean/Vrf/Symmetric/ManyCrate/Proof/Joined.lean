import Vrf.Symmetric.ManyCrate.Proof.IdealLands
import Vrf.Symmetric.ManyCrate.Proof.Top
import Vrf.Symmetric.Crate.Proof.Joined
import Vrf.Symmetric.ManyPredict.Main
/-! # The figure for an ideal permutation -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Common Vrf.Core Vole Vole.Cipher Fintype
set_option exponentiation.threshold 400

theorem works (m q d h n v H : ℕ) (eh : H = h + 1280 * m + n * (2 * v) + 1) (v1 : 1 ≤ v) (v2 : v ≤ 2 ^ 24) : let W := Core.work q (max d (n + 2 : ℕ)) H
    Core.work (((2 ^ (2 + 1) - 2 : ℕ) : ℝ) * (3 * q : ℕ)) (max ((3 * d : ℕ) : ℝ) (n + 2)) (((2 ^ (2 + 1) - 2) * (2 * h + n * (2 * v)) : ℕ) + (q + 1 : ℕ)) ≤ 60 * W ∧
    Core.work (3 * q : ℕ) (3 * d : ℕ) (2 * (2 * h + 2 * n + 3 * m) + (q + 1) + m + 2 : ℕ) ≤ 60 * W ∧
    √(Core.work q d (h + 1280 * m + n * (2 ^ 36 + 16 * v) : ℕ)) ≤ √W + 1.002 * 2 ^ 18 * √n ∧ n * (2 * v : ℝ) ≤ W := by
  intro W
  have q0 : (0 : ℝ) ≤ q := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have n0 : (0 : ℝ) ≤ n := by positivity
  have m0 : (0 : ℝ) ≤ m := by positivity
  have h0 : (0 : ℝ) ≤ h := by positivity
  have v0 : (0 : ℝ) ≤ n * v := by positivity
  have e : (H : ℝ) = h + 1280 * m + 2 * (n * v) + 1 := by rw [eh]; push_cast; ring
  have v3 : (n : ℝ) ≤ n * v := le_mul_of_one_le_right n0 (by exact_mod_cast v1)
  have v4 : (n : ℝ) * v ≤ n * 2 ^ 24 := mul_le_mul_of_nonneg_left (by exact_mod_cast v2) n0
  have D₁ : (d : ℝ) ≤ max (d : ℝ) (n + 2 : ℕ) := le_max_left ..
  have D₂ : (n : ℝ) + 2 ≤ max (d : ℝ) (n + 2 : ℕ) := by exact_mod_cast le_max_right (d : ℝ) (n + 2 : ℕ)
  have D₃ : max ((3 * d : ℕ) : ℝ) (n + 2) ≤ 3 * max (d : ℝ) (n + 2 : ℕ) := max_le (by push_cast at D₁ ⊢; linarith) (by linarith)
  simp only [W]
  generalize max (d : ℝ) (n + 2 : ℕ) = D at *
  generalize max ((3 * d : ℕ) : ℝ) (n + 2) = D' at *
  have a := mul_le_mul_of_nonneg_left D₃ q0; have b := mul_le_mul_of_nonneg_left D₁ q0; have c := mul_nonneg q0 d0
  refine ⟨work_sixty q0 (by linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith),
    work_sixty q0 (by linarith) (by positivity) (by push_cast; linarith) (by push_cast; linarith), ?_, ?_⟩
  · unfold Core.work
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have x : √((h + 1280 * m + n * (2 ^ 36 + 16 * v) : ℕ) : ℝ) ≤ √H + 1.002 * 2 ^ 18 * √n := Real.sqrt_le_iff.2 ⟨by positivity, by
      push_cast; nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) H), Real.sq_sqrt n0,
        mul_nonneg (Real.sqrt_nonneg (H : ℝ)) (Real.sqrt_nonneg (n : ℝ))]⟩
    linarith [Real.sqrt_le_sqrt b]
  · have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) H)
    unfold Core.work; nlinarith [Real.sqrt_nonneg (H : ℝ), Real.sqrt_nonneg ((q : ℝ) * D)]
theorem ideal_sum {W p e i n z : ℝ} (hz : 1.6 * n / 2 ^ 99 + 101 / 2 ^ 61 ≤ z) (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 122)
    (hp : p ≤ (√(8.2 * (60 * W) / 2 ^ 128) + √((60 * W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61)) ^ 2 + i)
    (he : e ≤ 1.51 * W / 2 ^ 128 + 1.6 * n / 2 ^ 99) : p + e ≤ 499 * W / 2 ^ 128 + (z + i) := by
  have f : (60 * W / 2 ^ 138) ^ 4 ≤ 60 * W / 2 ^ 138 / 2 ^ 30 := by
    have : 60 * W / 2 ^ 138 ≤ 1 / 2 ^ 10 := by linarith
    calc _ = 60 * W / 2 ^ 138 * (60 * W / 2 ^ 138) ^ 3 := by ring
      _ ≤ 60 * W / 2 ^ 138 * (1 / 2 ^ 10) ^ 3 := by gcongr
      _ = _ := by ring
  have ea := Real.sq_sqrt (show 0 ≤ 8.2 * (60 * W) / 2 ^ 128 by positivity)
  have eb := Real.sq_sqrt (show 0 ≤ (60 * W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61 by positivity)
  generalize √(8.2 * (60 * W) / 2 ^ 128) = a at hp ea
  generalize √((60 * W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61) = b at hp eb
  have : (a + b) ^ 2 ≤ 101 / 100 * a ^ 2 + 101 * b ^ 2 := by nlinarith [sq_nonneg (a / 10 - 10 * b)]
  rw [show (8.2 : ℝ) = 41 / 5 by norm_num] at ea
  generalize (60 * W / 2 ^ 138) ^ 4 = y at f eb
  generalize (a + b) ^ 2 = c at hp this
  rw [ea, eb] at this
  linarith
theorem share_coord {K A : Type} [Fintype K] [Nonempty K] [Fintype A] [Nonempty A] {m : ℕ} (i : Fin m) (φ : K × A → Prop) :
    Core.mass (unif ((Fin m → K) × A)) {s | φ (s.1 i, s.2)} = Core.mass (unif (K × A)) {s | φ s} := by
  rw [Select.mass_eq, Select.mass_eq, mean_unif_prod, mean_unif_prod]
  exact congrArg _ (Symmetric.Ideal.Many.mean_coord i fun k => mean (unif A) fun a => ind (φ (k, a)))
theorem padded_share {In Gp : Type} [Fintype In] [Fintype Gp] {m : ℕ} (p) :
    Core.mass (unif ((Fin m → Keys.Key) × (Fin m × In → Gp → Math.Bits 128))) {s | padded (some s) p ≠ padded none p} ≤ 1 / 2 ^ 128 := by
  have a := share_coord (K := Keys.Key) (A := Fin m × In → Gp → Math.Bits 128) (m := m) (p.elim (·.1.1) (·.1.1))
    fun s => AsconVrf.padded (some s) p ≠ AsconVrf.padded none p
  have b := paddedShare (Fin m × In) Gp p
  simp only [padded, Option.map_some, Option.map_none]
  rw [a]
  exact (congrArg (fun i => Core.mass (@unif _ i _) _) (Subsingleton.elim _ _)).trans_le b
theorem crateLands : CrateLands := fun _ _ _ _ _ _ _ _ _ _ _ _ hν hA hn =>
  ⟨⟨⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩, fun k => calls_solve _ (hn k)⟩, chance_on hA, lands hν hA hn⟩
attribute [local irreducible] NoDraw nvHide in
theorem crateJoined : CrateJoined := fun In _ u _ _ m A q d h n cr wi hA hn hm => by
  intro S W p γ e δ s hs hs' hW z
  have c := lands (ν := 2) two_pos hA hn
  obtain ⟨k₁, k₃, k₂⟩ := crate_sizes In u cr
  have sizes : 2 ≤ card (params In u).G.Chal ∧ (params In u).thr ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, ch, -, hi, -⟩ := sets In u cr wi
    refine ⟨ch ▸ Nat.le_self_pow (fun e => ?_) 2, hi⟩
    rw [show (params In u).thr = 2 ^ (u.b - 64) / 9 from rfl, e] at k₂; exact absurd k₂ (by decide)
  obtain ⟨w₁, w₂, w₃, w₄⟩ := works m q d h n (nvHide (params In u)) _ rfl (le_trans (by norm_num) k₃) (crate_calls In u cr)
  have hp := ManyPredict.Main.predicting128 _ _ _ _ expand In (shared (params In u)) (ideal _) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim))
    plain_stream plain_stream whole_ideal m _ _ _ padded (predictorOn A 2) _ _ _ _ _ _ _ n (q + 1) (60 * W)
    (fun p => by convert padded_share (In := In) (Gp := Padded.Group (params In u)) p)
    c.1 (Many.at_each c.2.1) c.2.2 hm w₁ w₂ (by linarith) ((thin In).2 _)
  have n' : (n : ℝ) ≤ 2 ^ s.1 := by exact_mod_cast hs'
  have one : p + e ≤ 499 * W / 2 ^ 128 + z := by
    refine ideal_sum ?_ (sq_nonneg _) hW hp (err_le (params In u) k₁ sizes.1 k₂ sizes.2 (by omega) w₃ w₄)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> dsimp only at n' ⊢ <;> linarith
  have a := (crateQuantum In u m 2 A.real q d h n cr wi two_pos ⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩ fun k => calls_solve _ (hn k)).2
  rw [root, chance_on hA, show _ + quantumErr _ _ _ _ = γ + (p + e) by simp only [γ, e]; ring] at a
  have D : (0 : ℝ) ≤ 4 * d + 1 := by positivity
  refine ⟨one, a.trans (add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) D)) _), fun x y =>
    a.trans (add_le_add_left (root_split D (by norm_num) (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)) _)⟩
  nlinarith [mul_le_mul_of_nonneg_left one D]
theorem real_answering {In : Type} {u : Setting} {m : ℕ} (A : TesterOn In u m) (b) : (A.answering b).real = answering A.real b :=
  congrArg (Quantum.Attacker.mk _ _) (funext fun _ => solve_serve _ _ _ _ _)
theorem testerJoined : TesterJoined := fun In _ u _ _ m A q d h n cr wi hA hn hm => by
  intro S W B γ s hs hs' hW rt
  have fit (b) : (A.answering b).Caps (Sum.elim Sum.isLeft Qrom.all) 1 q d h ∧
      ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((A.answering b).tree k).skel n :=
    ⟨⟨hA.1, fun k => caps_onward _ b (hA.2 k) _⟩, fun k => calls_onward _ b (hn k) _⟩
  have a := (crateTester In u m 2 A.real q d h n cr wi two_pos ⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩ fun k => calls_solve _ (hn k)).2
  have one (b) : root 2 (answering A.real b) q d h n ≤ rt b := by
    have f := (crateJoined In u m (A.answering b) q d h n cr wi (fit b).1 (fit b).2 hm s hs hs' hW).1
    rw [← real_answering, root, chance_on (fit b).1]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [γ, B, S, W]; linarith
  exact a.trans (add_le_add_left (add_le_add (one true) (one false)) _)
end Vrf.Symmetric.AsconVrf.Owners
