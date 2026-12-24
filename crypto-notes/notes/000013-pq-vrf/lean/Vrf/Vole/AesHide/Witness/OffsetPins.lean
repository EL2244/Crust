import Vrf.Vole.AesHide.Statement.OffsetPins
import Vrf.Vole.AesHide.Witness.QuantumPins
import Vrf.Vole.AesHide.Proof.Quantum.Offset
/-! # Witnesses for the claims on offsets, and pins of the marks -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk

theorem markPins : MarkPins := fun P G RG g z s δ f j =>
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ν h => by rw [answer_nil] at h; exact absurd h.2.1 (Nat.not_succ_le_self 0)⟩
theorem leaves_after {Q α β : Type} {R : Q → Type} (p : Prog Q R α) {f : α → Prog Q R β} {g : β → Prog Q R Prop}
    (h : ∀ a, Leaves id ((f a).bind g)) : Leaves id ((p.bind f).bind g) := by
  induction p with
  | ret => exact h _
  | draw l k ih => exact ih
  | ask c k ih => exact ih
theorem offsetsWon : OffsetsWon := fun P _ U _ A s ok tr => by
  refine ⟨Vrf.Nizk.pr_one _ fun δ T => ?_, Vrf.Nizk.pr_one _ fun δ => ?_, pr_zero _ fun δ h => h rfl⟩
  · exact leaves_after (proving (RG := fun _ : Empty => Unit) (A.at' δ) (ops P).prove (.prove s ())) fun _ => rfl
  · have e : P.S.cut (A.wit s (δ (A.owner s))) = (δ (A.owner s)).1 := (ok s _ tr).2
    show Option.bind (if A.true' s then _ else none) _ = _
    rw [if_pos tr]; exact if_pos e
theorem work_small {c : ℝ} (h : c ≤ 2 ^ 101) : Core.work (((1 : ℕ) : ℝ) * (2 ^ 50 : ℕ)) (2 ^ 50 : ℕ) c ≤ 2 ^ 104 := by
  have a : √c ≤ 2 ^ 51 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rw [Core.work, Nat.cast_one, one_mul, Real.sqrt_mul_self (by positivity)]
  push_cast
  exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) ^ 52 by linarith) 2).trans (by norm_num)
attribute [local irreducible] nvHide in
theorem offsetsMet : OffsetsMet := fun x hx => by
  obtain ⟨P, h1, h2, -, -, -, -, th, f1, f2, f3, ok, ex, gr, hk, hv, hc, s, hs, -⟩ := premises x hx
  have := finite_pt P
  have t : 2 ^ 41 ≤ P.thr ∧ P.thr ≤ 2 ^ 64 := by
    rw [th]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide
  let _ := Fintype.ofFinite (Pt P); let _ := Fintype.ofFinite P.St
  let A : Users P Unit := ⟨fun _ => (), (· = s), fun _ δ => (hs δ).choose⟩
  have a : A.Ok := fun s' δ e => by cases e; exact (hs δ).choose_spec
  have v : (nvHide P : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hv
  refine ⟨P, inferInstance, inferInstance, A, s, h1, h2, a, rfl, ⟨?_, ⟨by norm_num, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, fun p hp => ⟨?_, fun win => ?_⟩⟩
  · have c := Qrom.counting.2.1 _ _ _ (naive (P := P) s)
    refine ((c _ _).2 0 0 0 1 ((c _ _).1 1 ?_)).1 _ _ _ _ zero_le_one (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
    exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · refine (offsetFigure P Empty Unit _ Env.closed A 2 (Math.steady_fixed _) a two_pos ok ex gr hk hv hc t.1 t.2 p _ _ _ _ hp).trans ?_
    have w := work_small (c := (2 ^ 90 + 2 ^ 64 * npHide P : ℕ)) (by rw [npHide]; push_cast; linarith)
    generalize Core.work _ _ _ = W at w
    have r : √(W / 2 ^ 169) ≤ 1 / 2 ^ 32 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    linarith
  · refine (blind P Empty Unit _ Env.closed A 2 (Math.steady_fixed _) a two_pos _ p win _ _ _ _ _ hp).trans ?_
    have w : Core.work (((1 : ℕ) : ℝ) * (2 ^ 50 : ℕ)) (2 ^ 50 : ℕ) (2 ^ 90 + 2 ^ 64 * (2 * nvHide P) : ℕ) ≤ 2 ^ 103 := by
      have a : √((2 ^ 90 + 2 ^ 64 * (2 * nvHide P) : ℕ) : ℝ) ≤ 2 ^ 46 := Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; linarith⟩
      rw [Core.work, Nat.cast_one, one_mul, Real.sqrt_mul_self (by positivity)]
      exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) ^ 46 + 2 ^ 51 by push_cast at a ⊢; linarith) 2).trans (by norm_num)
    generalize Core.work _ _ _ = W at w
    exact Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; linarith⟩
end Vrf.Vole.Cipher
