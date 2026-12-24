import Vrf.Symmetric.AesSum.Proof.Listing
/-! # Theorem 4 at 128 bits, and the distinguisher's calls -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function
namespace Setting
variable {C : Setting}

theorem ratio_le {m M : ℕ} (hm : m ≤ M) (hM : M < Fintype.card C.X) : C.ratio m ≤ Real.exp (m ^ 2 / (2 * (C.N - M))) := by
  have NM : (0 : ℝ) < C.N - M := sub_pos.2 (by exact_mod_cast hM)
  induction m with
  | zero => simp [ratio]
  | succ m ih =>
    have mM : (m : ℝ) ≤ M := by exact_mod_cast (by omega : m ≤ M)
    have e : C.ratio (m + 1) = C.ratio m * (m / (C.N - m) + 1) := by
      have : C.N - m ≠ 0 := by linarith
      rw [ratio, ratio, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
      field_simp
      ring
    have r0 : 0 ≤ (m : ℝ) / (C.N - m) + 1 := add_nonneg (div_nonneg (by positivity) (by linarith)) zero_le_one
    rw [e]
    refine (mul_le_mul (ih (by omega)) (Real.add_one_le_exp _) r0 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (m : ℝ) / (C.N - m) ≤ m / (C.N - M) := div_le_div_of_nonneg_left (by positivity) NM (by linarith)
    have e2 : ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * (C.N - M)) = m ^ 2 / (2 * (C.N - M)) + m / (C.N - M) + 1 / (2 * (C.N - M)) := by
      push_cast; field_simp; ring
    have : 0 < 1 / (2 * (C.N - M)) := by positivity
    linarith
theorem ratio_128 (hN : Fintype.card C.X = 2 ^ 128) {m : ℕ} (hm : m ≤ 2 ^ 65 + 4) : C.ratio m ≤ 7.4 := by
  refine (ratio_le hm (by rw [hN]; norm_num)).trans ?_
  have m' : (m : ℝ) ≤ 2 ^ 65 + 4 := by exact_mod_cast hm
  have a : (m : ℝ) ^ 2 / (2 * (C.N - (2 ^ 65 + 4 : ℕ))) ≤ 1 + 1 + 0.001 := by
    rw [N, hN, div_le_iff₀ (by norm_num)]
    exact (pow_le_pow_left₀ (by positivity) m' 2).trans (by norm_num)
  refine (Real.exp_le_exp.2 a).trans ?_
  have b := Real.exp_bound_div_one_sub_of_interval (x := 0.001) (by norm_num) (by norm_num)
  have c := Real.exp_one_lt_d9.le
  rw [Real.exp_add, Real.exp_add]
  calc _ ≤ 2.7182818286 * 2.7182818286 * (1 / (1 - 0.001)) := by gcongr
    _ ≤ (7.4 : ℝ) := by norm_num
theorem cycles_le {m b : ℝ} (m0 : 0 ≤ m) (hb : 2 * m * (C.N + 2) / C.N ^ 2 ≤ b) (b1 : b < 1) :
    C.cycles m ≤ m * ((C.N + 2) / C.N ^ 2 / (1 - b)) := by
  have : 0 ≤ C.N := Nat.cast_nonneg _
  rw [cycles, ← div_div, ← mul_div_assoc, show 2 * m * (C.N + 2) / C.N ^ 2 / 2 = m * ((C.N + 2) / C.N ^ 2) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
end Setting
open Setting

theorem listing128 : Listing128 := by
  intro C A h n g g' q B hN hK hn hq hg hq'
  have N : C.N = 2 ^ 128 := by rw [Setting.N, hN]; norm_num
  have m1 : (h + n + 1 : ℝ) ≤ q := by exact_mod_cast hq
  have q1 : (q : ℝ) ≤ 2 ^ 126 := by exact_mod_cast hq'
  have g1 : (g + g' : ℝ) ≤ q := by exact_mod_cast hg
  have := listing C A h n g g' B (by rw [hN]; omega) (by rw [N]; linarith)
  have r : C.ratio (2 * n + 4) * (g + g') ≤ 7.4 * q :=
    mul_le_mul (ratio_128 hN (by omega)) g1 (by positivity) (by norm_num)
  have c : C.cycles (h + n + 1) ≤ (2.6 * q - 1.1) / 2 ^ 128 := by
    rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | q2
    · refine (cycles_le (b := 0.1) (by positivity) (by rw [N, div_le_iff₀ (by norm_num)]; push_cast at m1; linarith)
        (by norm_num)).trans ?_
      rw [N]; push_cast at m1 ⊢; norm_num; linarith
    · have q2 : (2 : ℝ) ≤ q := by exact_mod_cast q2
      refine (cycles_le (b := 0.501) (by positivity) (by rw [N, div_le_iff₀ (by norm_num)]; linarith) (by norm_num)).trans ?_
      rw [N]; norm_num; linarith
  have k : (Fintype.card C.K : ℝ) / (C.N * (C.N - 1)) ≤ 1.1 / 2 ^ 128 := by rw [hK, N]; norm_num
  have := div_le_div_of_nonneg_right r (c := 2 ^ 128) (by norm_num)
  rw [N] at *
  linarith

theorem calls_anyOf {Q α : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R Prop} {k : ℕ} (h : ∀ a, Law.Calls o (f a) k)
    (l : List α) : Law.Calls o (anyOf l f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact Hop.calls_le (h a) (fun _ => calls_map ih _) (by simp [add_mul, add_comm])
theorem calls_any {Q α : Type} {R : Q → Type} {o : Q → Bool} (p : Prog Q R α) (h : ∀ x, o x = false) : Law.Calls o p 0 := by
  rw [funext h]; exact (Prog.Calls.none p 0).law
/-- A routine on the cipher's oracles, below a reduction. -/
theorem calls_low {C : Setting} {α : Type} {p : Prog C.Q C.R α} {j : ℕ} (h : Law.Calls (fun _ => true) p j) :
    Law.Calls Sum.isRight ((left p).via C.up) 0 ∧ Law.Calls (onBelow Sum.isRight) ((left p).via C.up) 0 ∧
      Law.Calls (onBelow Sum.isLeft) ((left p).via C.up) j ∧ Law.Calls Sum.isLeft ((left p).via C.up) j := by
  induction p generalizing j with
  | ret a => exact ⟨trivial, trivial, trivial, trivial⟩
  | draw d k ih => exact ⟨fun b m => (ih b (h b m)).1, fun b m => (ih b (h b m)).2.1, fun b m => (ih b (h b m)).2.2.1,
      fun b m => (ih b (h b m)).2.2.2⟩
  | ask x k ih => exact ⟨⟨le_rfl, fun r => (ih r (h.2 r)).1⟩, ⟨le_rfl, fun r => (ih r (h.2 r)).2.1⟩,
      ⟨h.1, fun r => (ih r (h.2 r)).2.2.1⟩, ⟨h.1, fun r => (ih r (h.2 r)).2.2.2⟩⟩
theorem calls_pair {C : Setting} {o : C.Call ⊕ C.X → Bool} {P : C.X → C.Below C.X} {s a b}
    (h : Law.Calls o ((left (C.base s)).via C.up) a) (hP : ∀ x, Law.Calls o (P x) b) : Law.Calls o (C.pair C.up P s) (a + 2 * b) :=
  Hop.calls_le h (fun _ => Hop.calls_add (hP _) fun _ => calls_map (hP _) _) (by omega)

theorem listerCalls : ListerCalls := by
  intro C A h n u m j hh hn hu hm he hb
  have all (o : C.Call ⊕ C.X → Bool) (a b c d e k₁ k₂ m₁ m₂ : ℕ) (o₁ o₂) (h₁ : ∀ pk, Law.Calls o₁ (A pk) m₁)
      (h₂ : ∀ pk, Law.Calls o₂ (A pk) m₂) (ha : ∀ s, Law.Calls o ((left (C.base s)).via C.up) a)
      (hb : ∀ x, Law.Calls o (C.box x) b) (hc : ∀ k x, Law.Calls o ((C.aes k x).via C.up) c)
      (hd : ∀ pk x, Law.Calls o (C.value C.up C.box pk x) d)
      (hk : ∀ x s, Law.Calls o (C.lister.host x s) (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat))
      (l : a + 2 * b + (k₁ * m₁ + k₂ * m₂ + (d + m * (a + 2 * c))) ≤ e) : Law.Calls o (C.lister.run A ()) e :=
    Hop.calls_le (n := a + 2 * b) (fun s _ => calls_map (calls_pair (ha s) hb) _) (fun y => calls_bind_leaves
      (calls_serve hk (h₁ _) (h₂ _) y.2) (leaves_serve (hm _) _) fun r hr => Hop.calls_add (hd _ _) fun _ => calls_map
        (calls_mono (calls_anyOf (fun k => calls_map (calls_pair (ha _) (hc k)) _) _) (Nat.mul_le_mul_right _ hr)) _) l
  refine ⟨all _ 0 1 0 2 _ 0 2 h n _ _ hh hn (fun s => (calls_low (hb s)).1) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun k x => (calls_low (he k x)).1) (fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
      ?_ (by omega),
    all _ 0 0 0 1 _ 1 1 h n _ _ hh hn (fun s => (calls_low (hb s)).2.1) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun k x => (calls_low (he k x)).2.1) (fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
      ?_ (by omega),
    all _ j 0 j 0 _ 1 0 u n _ _ hu hn (fun s => (calls_low (hb s)).2.2.1) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun k x => (calls_low (he k x)).2.2.1) (fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
      ?_ (le_of_eq (by ring))⟩
  all_goals rintro ((x | x) | x | (a | g) | p) s
  all_goals first
    | exact Empty.elim ‹Empty› | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    | exact ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
end Vrf.Symmetric.AesSum
