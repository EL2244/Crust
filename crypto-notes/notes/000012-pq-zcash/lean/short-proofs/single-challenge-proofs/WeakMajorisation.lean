import Mathlib
import GridCountingCore
open Finset Polynomial
namespace GridLocatorCount
variable {K : Type*} [Field K]

/-- Weak majorisation step of recursion_bound.  f sorted failures, prefix sums of f ≥ those of g, φ(t) = Vc(a - t) convex and
decreasing, given through subgradients s.  g need not be sorted. -/
theorem weakmaj (φ s : ℝ → ℝ) (sub : ∀ t u, φ t + s t * (u - t) ≤ φ u) (s0 : ∀ t, s t ≤ 0) (f g : ℕ → ℝ)
    (hf : Monotone f) (n : ℕ) (h : ∀ m ≤ n, ∑ i ∈ range m, g i ≤ ∑ i ∈ range m, f i) :
    ∑ i ∈ range n, φ (f i) ≤ ∑ i ∈ range n, φ (g i) := by
  have sm : Monotone s := fun t u tu => by
    rcases tu.eq_or_lt with rfl | l
    · rfl
    · by_contra c; nlinarith [sub t u, sub u t, not_le.1 c]
  have key : ∀ m ≤ n, ∑ i ∈ range m, φ (f i) + s (f m) * (∑ i ∈ range m, g i - ∑ i ∈ range m, f i) ≤
      ∑ i ∈ range m, φ (g i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have := h (m+1) hm
      have := sm (hf (Nat.le_succ m))
      simp only [sum_range_succ] at *
      nlinarith [ih (by omega), sub (f m) (g m)]
  nlinarith [key n le_rfl, h n le_rfl, s0 (f n)]

open Classical in
/-- Probability over i more columns, then tr rows (all i.i.d. uniform), that every crossing passes and X fails on each
intermediate row set; N = rows still passing. -/
noncomputable def pr {R : Type*} [Fintype R] {n : ℕ} (fail : R → Fin n → Prop) (X : Finset R → Prop) (tr : ℕ) :
    ℕ → Finset R → ℝ
  | 0, N => ((N.card : ℝ) / Fintype.card R) ^ tr
  | i+1, N => if X N then (∑ c, pr fail X tr i (N.filter fun r => ¬ fail r c)) / n else 0

open Classical in
/-- **Recursion.**  X N = "extraction fails on N"; hG is the contrapositive of the grid lemma (g a = any sequence whose prefix sums
are ≤ Gam(a,.)+1, e.g. slopes of the convex minorant); Vc i convex increasing with subgradients s i. -/
theorem recursion_bound {R : Type*} [Fintype R] {n : ℕ} (fail : R → Fin n → Prop) (X : Finset R → Prop) (tr : ℕ)
    (g : ℕ → ℕ → ℝ) (hG : ∀ N, X N → ∀ T : Finset (Fin n),
      ∑ i ∈ range T.card, g N.card i ≤ ∑ c ∈ T, ((N.filter fun r => fail r c).card : ℝ))
    (V : ℕ → ℕ → ℝ) (Vc s : ℕ → ℝ → ℝ) (V0 : ∀ a ≤ Fintype.card R, ((a : ℝ) / Fintype.card R) ^ tr ≤ V 0 a) (Vn : ∀ i a, 0 ≤ V i a)
    (maj : ∀ i, ∀ a ≤ Fintype.card R, V i a ≤ Vc i a) (sub : ∀ i t u, Vc i t + s i t * (u - t) ≤ Vc i u) (s0 : ∀ i t, 0 ≤ s i t)
    (rec : ∀ i, ∀ a ≤ Fintype.card R, (∑ b ∈ range n, Vc i (a - g a b)) / n ≤ V (i+1) a) (i : ℕ) :
    ∀ N, pr fail X tr i N ≤ V i N.card := by
  induction i with
  | zero => exact fun N => V0 _ (card_le_univ _)
  | succ i ih =>
    intro N
    rw [pr]
    split_ifs with hX
    swap
    · exact Vn _ _
    refine le_trans ?_ (rec i _ (card_le_univ _))
    gcongr
    set f : Fin n → ℝ := fun c => ((N.filter fun r => fail r c).card : ℝ) with hf
    set σ := Tuple.sort f
    have fl : ∀ c, f c ≤ N.card := fun c => by simp only [hf]; exact_mod_cast card_filter_le _ _
    set f' : ℕ → ℝ := fun j => if h : j < n then f (σ ⟨j, h⟩) else N.card with hf'
    have mono : Monotone f' := fun a b ab => by
      simp only [hf']
      split_ifs with h1 h2 h2
      · exact Tuple.monotone_sort f (show (⟨a, h1⟩ : Fin n) ≤ ⟨b, h2⟩ from ab)
      · exact fl _
      · omega
      · rfl
    refine le_trans ?_ (weakmaj (fun t => Vc i (N.card - t)) (fun t => - s i (N.card - t))
      (fun t u => by have := sub i (N.card - t) (N.card - u); linarith) (fun t => neg_nonpos.2 (s0 _ _)) f' (g N.card) mono n
      fun m hm => ?_)
    · rw [← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun j => Vc i (N.card - f' j))]
      refine sum_le_sum fun c _ => (ih _).trans ((maj _ _ (card_le_univ _)).trans (le_of_eq ?_))
      congr 1
      have := card_filter_add_card_filter_not (s := N) fun r => fail r (σ c)
      simp only [hf', hf, c.isLt, dif_pos, ← this]
      push_cast; ring
    · have := hG N hX (univ.map ((Fin.castLEEmb hm).trans σ.toEmbedding))
      rw [card_map, card_univ, Fintype.card_fin, sum_map] at this
      refine this.trans (le_of_eq ?_)
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by simp only [hf', dif_pos (lt_of_lt_of_le j.isLt hm)]; rfl

/-- Ties: any b ≥ k columns can be exchanged for b columns containing the k least failing columns L, at no more failures.
So the hypothesis hG of recursion_bound needs the grid lemma only on sub-grids N × T with L ⊆ T. -/
theorem exchange {A : Type*} [DecidableEq A] (f : A → ℕ) (L : Finset A) (least : ∀ c ∈ L, ∀ c' ∉ L, f c ≤ f c') (n : ℕ) :
    ∀ T : Finset A, (L \ T).card = n → L.card ≤ T.card → ∃ T', L ⊆ T' ∧ T'.card = T.card ∧ ∑ c ∈ T', f c ≤ ∑ c ∈ T, f c := by
  induction n with
  | zero => exact fun T h _ => ⟨T, sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h), rfl, le_rfl⟩
  | succ n ih =>
    intro T h hT
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (L \ T).card by omega)
    obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (T \ L).card by
      have := card_sdiff_add_card_inter L T; have := card_sdiff_add_card_inter T L; rw [inter_comm] at this; omega)
    rw [mem_sdiff] at ha hb
    have na : a ∉ T.erase b := fun e => ha.2 (mem_of_mem_erase e)
    have c1 : (insert a (T.erase b)).card = T.card := by rw [card_insert_of_notMem na, card_erase_add_one hb.1]
    have c2 : L \ insert a (T.erase b) = (L \ T).erase a := by
      ext z; simp only [mem_sdiff, mem_insert, mem_erase]
      have : z ∈ L → z ≠ b := fun h e => hb.2 (e ▸ h)
      tauto
    obtain ⟨T', h1, h2, h3⟩ := ih _ (by rw [c2, card_erase_of_mem (mem_sdiff.2 ha), h]; rfl) (c1 ▸ hT)
    refine ⟨T', h1, h2.trans c1, h3.trans ?_⟩
    rw [sum_insert na, ← add_sum_erase T f hb.1]
    exact Nat.add_le_add_right (least a ha.1 b hb.2) _

/-- "Bits" step. σ_j = the s Frobenius maps, be a basis over k0 = F_2; the check holds in every component on k columns,
U interpolated with coefficients Σ_u bit be_u.  Then the row's wires are Σ_r bit λ_r. -/
theorem bits {k0 U Rr Cl : Type*} [Field k0] [Algebra k0 K] [Fintype U] [DecidableEq U] [Fintype Rr] [Fintype Cl]
    (be : Module.Basis U k0 K) (σ : U → K →ₐ[k0] K) (hσ : Function.Injective σ) (k : ℕ) (x : Cl → K)
    (hx : Function.Injective x) (L : Finset Cl) (hL : k ≤ L.card) (W : Fin k → U → K) (lam : Rr → K)
    (Uc : Rr → Cl → K) (bit : Rr → Fin k → U → k0)
    (hU : ∀ r, ∀ c ∈ L, Uc r c = ∑ p, (∑ u, bit r p u • be u) * x c ^ p.val)
    (C1 : ∀ j, ∀ c ∈ L, ∑ p, ∑ u, σ j (x c ^ p.val * be u) * W p u = ∑ r, σ j (Uc r c) * lam r) (p : Fin k) (u : U) :
    W p u = ∑ r, bit r p u • lam r := by
  set Δ := fun p u => W p u - ∑ r, bit r p u • lam r with hΔ
  have h1 : ∀ j, ∑ u, σ j (be u) * Δ p u = 0 := fun j => by
    have z : (∑ p : Fin k, C (∑ u, σ j (be u) * Δ p u) * X ^ p.val : K[X]) = 0 := by
      by_contra ne
      have := agree (fun c => σ j (x c)) ((σ j).injective.comp hx) _ 0 k (degree_sum_fin_lt _) (by simp) ne L fun c hc => by
        have e := C1 j c hc
        simp only [hU _ c hc, map_sum, map_mul, map_pow, map_smul] at e
        simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_zero, hΔ, mul_sub, sum_sub_distrib, sub_mul,
          sum_mul, mul_sum] at e ⊢
        rw [sub_eq_zero]
        rw [sum_comm (s := (univ : Finset Rr))] at e
        convert e using 2
        · exact sum_congr rfl fun _ _ => by ring
        · rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [Algebra.smul_def]; ring
      omega
    have := congrArg (coeff · p.val) z
    simpa only [finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj, sum_ite_eq, mem_univ, if_true, coeff_zero] using this
  have det : (Matrix.of fun j u => σ j (be u)).det ≠ 0 := fun d => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
    refine v0 (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_toLinearMap k0 K K).comp σ hσ) v
      (be.ext fun u => ?_)))
    simpa [Matrix.vecMul, dotProduct] using congrFun hv u
  exact sub_eq_zero.1 (congrFun (Matrix.eq_zero_of_mulVec_eq_zero det (v := Δ p) (funext h1)) u)

/-- The cubic adder: gates on bits < n give o + 2^n ci_n = s + j + ci_0, ci_0 the carry in. -/
theorem adder (o s j : ℕ → Bool) (n : ℕ)
    (gate : ∀ i < n, (((o i ^^ j i) && (o i ^^ s i)) ^^ (o i ^^ s i ^^ j i)) = (o (i+1) ^^ s (i+1) ^^ j (i+1))) :
    ∑ i ∈ range n, (o i).toNat * 2^i + (o n ^^ s n ^^ j n).toNat * 2^n =
      ∑ i ∈ range n, ((s i).toNat + (j i).toNat) * 2^i + (o 0 ^^ s 0 ^^ j 0).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun i hi => gate i (by omega)
    rw [sum_range_succ, sum_range_succ, ← gate n (by omega), pow_succ]
    revert this
    cases o n <;> cases s n <;> cases j n <;> simp <;> omega
def val (f : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, (f i).toNat * 2^i
def maj (a b c : Bool) : Bool := (a && b) ^^ (a && c) ^^ (b && c)
lemma val_lt (f : ℕ → Bool) (n : ℕ) : val f n < 2^n := by
  induction n with
  | zero => simp [val]
  | succ n ih => rw [val, sum_range_succ, pow_succ, ← val]; cases f n <;> simp <;> omega
lemma val_inj (f g : ℕ → Bool) (n : ℕ) (h : val f n = val g n) : ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [val, val, sum_range_succ, sum_range_succ, ← val, ← val] at h
    have := val_lt f n; have := val_lt g n
    have e : f n = g n := by revert h; cases f n <;> cases g n <;> simp <;> omega
    rw [e] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    exacts [ih (by omega) i l, e]
/-- **Lemma E5**, for words of n + 1 bits. -/
theorem adder3 (a a' a'' o s j : ℕ → Bool) (n : ℕ) (hs : ∀ i, s i = (a i ^^ a' i ^^ a'' i)) (h0 : j 0 = false)
    (hj : ∀ i, j (i+1) = maj (a i) (a' i) (a'' i)) :
    val o (n+1) = (val a (n+1) + val a' (n+1) + val a'' (n+1)) % 2^(n+1) ↔ (o 0 ^^ s 0 ^^ j 0) = false ∧
      ∀ i < n, (((o i ^^ j i) && (o i ^^ s i)) ^^ (o i ^^ s i ^^ j i)) = (o (i+1) ^^ s (i+1) ^^ j (i+1)) := by
  have A : ∀ m, val a m + val a' m + val a'' m = val s m + val j m + (j m).toNat * 2^m := fun m => by
    induction m with
    | zero => simp [val, h0]
    | succ m ih =>
      simp only [val, sum_range_succ, pow_succ, hj, hs m] at ih ⊢
      revert ih; cases a m <;> cases a' m <;> cases a'' m <;> simp [maj] <;> omega
  have B : ∀ o : ℕ → Bool, (o 0 ^^ s 0 ^^ j 0) = false →
      (∀ i < n, (((o i ^^ j i) && (o i ^^ s i)) ^^ (o i ^^ s i ^^ j i)) = (o (i+1) ^^ s (i+1) ^^ j (i+1))) →
      val o (n+1) = (val a (n+1) + val a' (n+1) + val a'' (n+1)) % 2^(n+1) := fun o z g => by
    have := adder o s j n g
    obtain ⟨c, hc⟩ : ∃ c, val s (n+1) + val j (n+1) = val o (n+1) + c * 2^(n+1) := by
      simp only [z, add_mul, sum_add_distrib, val, sum_range_succ, pow_succ] at this ⊢
      refine ⟨(maj (s n) (j n) (o n ^^ s n ^^ j n)).toNat, ?_⟩
      revert this; cases o n <;> cases s n <;> cases j n <;> simp [maj] <;> omega
    rw [A, Nat.add_mul_mod_self_right, hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (val_lt _ _)]
  refine ⟨fun h => ?_, fun h => B o h.1 h.2⟩
  let c : ℕ → Bool := fun i => Nat.rec false (fun i c => maj (s i) (j i) c) i
  have g : ∀ i, (((s i ^^ j i ^^ c i ^^ j i) && (s i ^^ j i ^^ c i ^^ s i)) ^^ (s i ^^ j i ^^ c i ^^ s i ^^ j i)) =
      (s (i+1) ^^ j (i+1) ^^ c (i+1) ^^ s (i+1) ^^ j (i+1)) := fun i => by
    rw [show c (i+1) = maj (s i) (j i) (c i) from rfl]
    cases s i <;> cases j i <;> cases c i <;> cases s (i+1) <;> cases j (i+1) <;> rfl
  have z : (s 0 ^^ j 0 ^^ c 0 ^^ s 0 ^^ j 0) = false := by rw [show c 0 = false from rfl]; cases s 0 <;> cases j 0 <;> rfl
  have e := val_inj _ _ _ (h.trans (B (fun i => s i ^^ j i ^^ c i) z fun i _ => g i).symm)
  exact ⟨by rw [e 0 (by omega)]; exact z, fun i hi => by rw [e i (by omega), e (i+1) (by omega)]; exact g i⟩
end GridLocatorCount
#print axioms GridLocatorCount.weakmaj
#print axioms GridLocatorCount.recursion_bound
#print axioms GridLocatorCount.exchange
#print axioms GridLocatorCount.bits
#print axioms GridLocatorCount.adder3
