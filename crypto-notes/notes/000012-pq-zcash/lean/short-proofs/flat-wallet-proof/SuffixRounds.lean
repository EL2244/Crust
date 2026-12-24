import TerminalRounds

/-! Suffix rounds: a claim on a multilinear extension moves to points (p, p², p⁴, ..). -/
open Polynomial Finset
namespace SampledLists.TerminalLayers
open Pt MaskedFront
open UniformProbability (Pr Pr_mono)
variable {K : Type} [Field K] [Fintype K]
lemma tfold_succ {l} (w) (x : Fin (l + 1) → K) (T : Cube (l + 1) → K) : tfold w x T =
    w (x 0) false * tfold w (Fin.tail x) (fun c => T (Fin.cons false c)) + w (x 0) true * tfold w (Fin.tail x) fun c => T (Fin.cons true c) := by
  conv_lhs => rw [← Fin.cons_self_tail x, tfold_cons]
  simp only [tfold, fold1, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
/-- coefficients of a table of values -/
lemma coef : ∀ l (T : Cube l → K), ∃ T' : Cube l → K, ∀ x : Fin l → K, tfold tw x T' = tfold eqw x T
  | 0, T => ⟨T, fun x => by simp [tfold_zero]⟩
  | l + 1, T => by
    obtain ⟨a, ha⟩ := coef l fun c => T (Fin.cons false c)
    obtain ⟨b, hb⟩ := coef l fun c => T (Fin.cons true c)
    refine ⟨fun c => if c 0 then b (Fin.tail c) - a (Fin.tail c) else a (Fin.tail c), fun x => ?_⟩
    rw [tfold_succ, tfold_succ, ← ha, ← hb]
    simp [tw, eqw, tfold, mul_sub, sub_mul]; ring
lemma pw_poly {w : K → Bool → K} (hw : w = eqw ∨ w = tw) : ∀ l (T : Cube l → K), ∃ g : K[X], g.natDegree ≤ 2 ^ l - 1 ∧ (g = 0 → T = 0) ∧
    ∀ p, tfold w (fun b => p ^ 2 ^ (b : ℕ)) T = g.eval p
  | 0, T => ⟨C (T default), by simp, fun h => funext fun c => by rw [Subsingleton.elim c default]; simpa using h,
      fun p => by rw [tfold_zero, eval_C]; exact congrArg T (Subsingleton.elim _ _)⟩
  | l + 1, T => by
    obtain ⟨a, a1, a2, a3⟩ := pw_poly hw l fun c => T (Fin.cons false c)
    obtain ⟨b, b1, b2, b3⟩ := pw_poly hw l fun c => T (Fin.cons true c)
    obtain ⟨d, d1, d2, d3⟩ : ∃ d : K[X], d.natDegree ≤ 2 ^ l - 1 ∧ (a = 0 → d = 0 → b = 0) ∧
        ∀ p y, w p false * a.eval y + w p true * b.eval y = a.eval y + p * d.eval y := by
      rcases hw with rfl | rfl
      · exact ⟨b - a, (natDegree_sub_le _ _).trans (max_le b1 a1), fun h k => by simpa [h] using k, fun p y => by simp [eqw]; ring⟩
      · exact ⟨b, b1, fun _ => id, fun p y => by simp [tw]⟩
    have := Nat.two_pow_pos l
    refine ⟨expand K 2 a + X * expand K 2 d, (natDegree_add_le _ _).trans (max_le (by rw [natDegree_expand]; omega)
      (natDegree_mul_le.trans (by rw [natDegree_expand, natDegree_X]; omega))), fun h => ?_, fun p => ?_⟩
    · have z : d = 0 := Polynomial.ext fun n => by simpa [coeff_X_mul, coeff_expand] using congrArg (coeff · (2 * n + 1)) h
      have y : a = 0 := (expand_eq_zero two_pos).1 (by simpa [z] using h)
      funext c
      rw [← Fin.cons_self_tail c]
      cases c 0
      exacts [congrFun (a2 y) _, congrFun (b2 (d2 y z)) _]
    · have e : Fin.tail (fun b : Fin (l + 1) => p ^ 2 ^ (b : ℕ)) = fun b : Fin l => (p ^ 2) ^ 2 ^ (b : ℕ) :=
        funext fun b => by simp [Fin.tail, pow_succ', pow_mul]
      rw [tfold_succ, e, a3, b3, d3]; simp
lemma Pr_pw {w : K → Bool → K} (hw : w = eqw ∨ w = tw) {Z : Type} [Fintype Z] {f : Z → K} (hf : f.Injective) {l} {t t' : Cube l → K}
    (h : t ≠ t') : Pr (fun z => tfold w (fun b => f z ^ 2 ^ (b : ℕ)) t = tfold w (fun b => f z ^ 2 ^ (b : ℕ)) t') ≤
      (2 ^ l - 1 : ℕ) / (Fintype.card Z : ℚ) := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := pw_poly hw l (t - t')
  unfold Pr
  gcongr
  refine (card_le_card_of_injOn f (t := g.roots.toFinset) (fun z e => ?_) hf.injOn).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans g1))
  have e := UniformProbability.mf (mem_coe.1 e)
  simp only [mem_coe, Multiset.mem_toFinset, mem_roots fun y => h (sub_eq_zero.1 (g2 y)), IsRoot, ← g3]
  simpa [tfold, mul_sub, sub_eq_zero] using e

/-- groups of variables -/
def Cub : List ℕ → Type
  | [] => Unit
  | k :: l => Cube k × Cub l
/-- the multilinear extension at x (group g, variable b) -/
def mle : (l : List ℕ) → (ℕ → ℕ → K) → (Cub l → K) → K
  | [], _, T => T ()
  | _ :: l, x, T => mle l (fun g => x (g + 1)) fun c => tfold eqw (fun b => x 0 b) fun u => T (u, c)
lemma mle_lin {k} (y : Fin k → K) : ∀ l x (T : Cube k → Cub l → K),
    mle l x (fun c => tfold eqw y (T · c)) = tfold eqw y fun u => mle l x (T u)
  | [], _, _ => rfl
  | _ :: l, x, T => by
    simp only [mle, ← mle_lin y l]
    congr 1; funext c
    simp only [tfold, smul_eq_mul, mul_sum]
    rw [sum_comm]; simp only [mul_left_comm]
variable (w : K → Bool → K) (Z : ℕ → Type) [∀ k, Fintype (Z k)] (f : ∀ k, Z k → K)
open Classical in
/-- t is sent whole and tested (ck; none = refused), or its constant term is left out: v += t(p, p², ..) - t(a) -/
noncomputable def suffix (ck : Bool) : List ℕ → (ℕ → ℕ → K) → K → Pt (Option ((ℕ → ℕ → K) × K))
  | [], a, v => ret (some (a, v))
  | k :: l, a, v => round ((2 ^ k - 1 : ℕ) / Fintype.card (Z k)) (Cube k → K) (Z k) inferInstance fun t z =>
      if ck ∧ tfold w (fun b => a 0 b) t ≠ v then ret none else
      (suffix ck l (fun g => a (g + 1)) (v + tfold w (fun b => f k z ^ 2 ^ (b : ℕ)) t - tfold w (fun b => a 0 b) t)).bind fun o =>
        ret (o.map fun o => (fun g => g.casesOn (fun b => f k z ^ 2 ^ b) o.1, o.2))
variable {w Z f}
/-- error (2^k - 1)/|coins| a group, in values (w = eqw) or coefficients (w = tw) -/
theorem suffix_rd (hw : w = eqw ∨ w = tw) (hf : ∀ k, (f k).Injective) (ck) : ∀ l a v (T : Cub l → K),
    Red (suffix w Z f ck l a v) (v = mle l a T) (∀ s ∈ ·, s.2 ≠ mle l s.1 T) (∃ s ∈ ·, s.2 = mle l s.1 T)
  | [], _, _, _ => ⟨fun h => .ret (by simpa using h), fun h => .ret (by simpa using h)⟩
  | k :: l, a, v, T => by
    obtain ⟨t0, h0⟩ : ∃ t0 : Cube k → K, ∀ y, tfold w y t0 = mle l (fun g => a (g + 1)) fun c => tfold eqw y fun u => T (u, c) := by
      simp only [mle_lin _ l _ fun u c => T (u, c)]
      rcases hw with rfl | rfl
      exacts [⟨_, fun _ => rfl⟩, coef _ _]
    obtain ⟨o, ho⟩ : ∃ o : Cube k → K, ∀ y, tfold w y o = 1 := by
      have : ∀ y : Fin k → K, tfold eqw y (fun _ => (1 : K)) = 1 := fun y => by simpa [tfold, ten] using sum_eq y
      rcases hw with rfl | rfl
      exacts [⟨_, this⟩, (coef k fun _ => 1).imp fun _ e y => (e y).trans (this y)]
    have ad : ∀ y t (c : K), tfold w y (t + c • o) = tfold w y t + c := fun y t c => by
      have := ho y
      simp only [tfold, smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_add, sum_add_distrib, mul_left_comm _ c, ← mul_sum] at this ⊢
      rw [this, mul_one]
    have ih := fun v z => suffix_rd hw hf ck l (fun g => a (g + 1)) v fun c => tfold eqw (fun b : Fin k => f k z ^ 2 ^ (b : ℕ)) fun u => T (u, c)
    simp only [← h0] at ih
    rw [mle, ← h0]
    refine ⟨fun n => .round _ (fun t => Pr_pw hw (hf k) (t := t + (v - tfold w (fun b => a 0 b) t) • o) (t' := t0)
      fun e => n (by rw [← e, ad]; ring)) fun t z y => ?_, fun e => .round t0 fun z => ?_⟩
    · split_ifs
      · exact .ret (by simp)
      · exact ((ih _ z).1 fun e => y (by rw [ad, ← e]; ring)).bind fun | none, _ => .ret (by simp) | some s, e => .ret (by simpa [mle] using e)
    · rw [ite_eq_right (by simp [e])]
      exact ((ih _ z).2 (by rw [e]; ring)).bind fun | none, e => by simp at e | some s, e => .ret (by simpa [mle] using e)
/-- in coefficients the point (p, p², ..) weighs c with p^(number of c) -/
lemma tw_pow {k} (p : K) (c : Cube k) : ∏ b : Fin k, tw (p ^ 2 ^ (b : ℕ)) (c b) = p ^ ∑ b : Fin k, if c b then 2 ^ (b : ℕ) else 0 := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun b _ => by cases c b <;> simp [tw]
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.suffix_rd
