import Vrf.Hash.Audit.Proof.Random
/-! The audited key in the random oracle model. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {X Salt Msg : Type} {k : Kind}
theorem spread_unif (A : Type) [Fintype A] [Nonempty A] {μ : ℝ} (h : (Fintype.card A : ℝ)⁻¹ ≤ μ) : Spread (unif A) μ := fun a => by
  rw [unif_apply, ENNReal.toReal_inv]; exact h
theorem map_cut (a b : ℕ) : (unif (Str (a + b))).map (cut a · (Nat.le_add_right a b)) = unif (Str a) := ext_mean fun φ => by
  rw [Common.mean_map, ← mean_unif_congr (Fin.appendEquiv a b), mean_unif_prod]
  refine congrArg _ (funext fun u => (mean_congr _ fun v _ => congrArg φ (funext fun i => ?_)).trans (Common.mean_const ..))
  exact Fin.append_left u v i
theorem spread_cut (a b : ℕ) : Spread ((unif (Str (a + b))).map (cut a · (Nat.le_add_right a b))) (1 / 2 ^ (8 * a)) := by
  rw [map_cut]; exact spread_unif _ (by rw [card_str, one_div])
def narrowAt (e : Pt k Salt Msg ↪ X) : Salt × Addr × Node ↪ X :=
  ⟨fun u => e (.narrow u.1 u.2.1 u.2.2), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases e.injective h; rfl⟩
theorem cubic_mono (q d : ℕ) {c c' : ℕ} (h : c ≤ c') : cubic q d c ≤ cubic q d c' := by
  have h' : (c : ℝ) ≤ c' := by exact_mod_cast h
  have t : (c : ℝ) * (c - 1) ≤ c' * (c' - 1) := by
    rcases Nat.eq_zero_or_pos c with rfl | p
    · rcases c' with _ | c' <;> simp; positivity
    · have : (1 : ℝ) ≤ c := by exact_mod_cast p
      nlinarith
  unfold cubic Hybrid.factor
  dsimp only
  gcongr
theorem registrar : Registrar := fun X Msg k e => by
  have hL : 2 * k.L + 2 ≤ 2 * (k.L + k.h + 1) + 1 := by omega
  have ro := randomOracle X Node Half Addr Node Half (narrowAt e) (cut 16 ·) (1 / 2 ^ 128)
    (spread_unif _ (by rw [card_str, one_div])) (spread_cut 16 16)
  have ra := rare_of e (c := toCollision e) (fun _ => le_rfl) (adds_collision e)
  have key (A : Attacker ..) (q d c : ℕ) (hA : A.Caps Sum.isLeft 1 q d c) : forks (oracle e) (rom X) A.shadow ≤
      work q d (c + (2 * (k.L + k.h + 1) + 1)) / 2 ^ 128 + cubic q d (c + (2 * (k.L + k.h + 1) + 1)) := by
    obtain ⟨u, same⟩ := (adds_target e).2 A q d c hA
    refine (forks_le e _ _ (tabled_rom X)).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))
    · refine le_trans (le_of_eq ?_) ((ro.2 _ q d _ u).trans_eq (by push_cast; ring_nf))
      exact Prog.Same.pr (Prog.Same.right _ fun y => Prog.Same.left (Prog.Same.serve same _ _) _) _
    · refine (ra.2 A q d c hA).trans ?_
      exact_mod_cast cubic_mono q d (c := c + (2 * k.L + 2)) (c' := c + (2 * (k.L + k.h + 1) + 1)) (by omega)
  refine ⟨fun A q hA => ?_, fun A q d c hA h => ⟨key A q d c hA, (key A q d c hA).trans (add_le_add ?_ ?_)⟩⟩
  · obtain ⟨B, c, rfl⟩ := Hop.Witness.embeds _ _ _ _ _ A q fun _ => hA
    refine (key B 0 0 q c).trans (add_le_add (by rw [work_zero _ (by positivity)]) ?_)
    exact_mod_cast (belowSearch 0 0 (q + (2 * (k.L + k.h + 1) + 1)) le_rfl).2.1
  · have hd : (d : ℝ) ≤ q := by exact_mod_cast h
    generalize hn : (2 * (k.L + k.h + 1) + 1 : ℝ) = n
    have n1 : 1 ≤ c + n := by rw [← hn]; have : (0 : ℝ) ≤ c + 2 * (k.L + k.h + 1) := by positivity
                              linarith
    have a : √(c + n) ≤ c + n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have b : √(q * d) ≤ q := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [q.cast_nonneg (α := ℝ)]⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [work, show 4 * (q + c + n : ℝ) ^ 2 = (2 * (q + c + n)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · exact (cubic_le (q := q) (d := d) (c + (2 * (k.L + k.h + 1) + 1)) (by positivity) (by exact_mod_cast h)
      (by positivity)).trans_eq (by ring)
end Vrf.Hash.Audit
