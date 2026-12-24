import NoAdvice.Method.Fair
import ThreeXors.Background.Library

/-! # Sums of blind products, with computed factors

A table hides products if it is a short sum of products whose j-th factor is blind to the j-th window. Linear algebra
cannot find such a sum, so the factors have to be carried along through the construction. This file has the rules for
doing so. Wherever the unknown tables enter linearly, `exists_tables` finds them by Gaussian elimination. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Finset

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X X' κ : α → Type} [∀ a, Coded (X a)]
  [∀ a, Finite (X a)] [∀ a, Coded (X' a)] [∀ a, Finite (X' a)] [∀ a, Coded (κ a)]

/-- If T is a combination, with known weights w, of tables that do not tell related points apart, then such tables can
be computed. -/
theorem exists_tables [∀ a, Fintype (κ a)] {T : ∀ a, X a → F2} (w : ∀ a, κ a → X a → F2)
    (R : ∀ a, κ a → X a → X a → Prop) (hT : PTime e T) (hw : PTime e w)
    (hR : PDec (ext e fun a => κ a × X a × X a) fun p => R p.1 p.2.1 p.2.2.1 p.2.2.2)
    (ex : ∀ a, ∃ W : κ a → X a → F2, (∀ i x x', R a i x x' → W i x = W i x') ∧ ∀ x, T a x = ∑ i, w a i x * W i x) :
    ∃ W : ∀ a, κ a → X a → F2, PTime e W ∧ (∀ a i x x', R a i x x' → W a i x = W a i x') ∧
      ∀ a x, T a x = ∑ i, w a i x * W a i x := by
  classical
  have := fun a => Fintype.ofFinite (X a)
  have hX := hT.listed
  have hκ := hw.listed
  -- There is one equation for each point, and one for each pair of related points.
  let v (a) (u : κ a × X a) : X a ⊕ κ a × X a × X a → F2 :=
    Sum.elim (fun x => if u.2 = x then w a u.1 x else 0) fun q =>
      if R a q.1 q.2.1 q.2.2 then (if u = (q.1, q.2.1) then 1 else 0) + (if u = (q.1, q.2.2) then 1 else 0) else 0
  have system (a) (c : κ a × X a → F2) : Sum.elim (T a) (fun _ => 0) = ∑ u, c u • v a u ↔
      (∀ i x x', R a i x x' → c (i, x) = c (i, x')) ∧ ∀ x, T a x = ∑ i, w a i x * c (i, x) := by
    rw [funext_iff, Sum.forall, and_comm]
    simp only [Prod.forall, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Sum.elim_inl, Sum.elim_inr]
    refine and_congr (forall₃_congr fun i x x' => ?_) (forall_congr' fun x => ?_)
    · by_cases related : R a i x x'
      · simp only [related, ite_true, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
          true_imp_iff]
        generalize c (i, x) = p, c (i, x') = q
        revert p q
        decide
      · simp [related]
    · simp [Fintype.sum_prod_type, mul_comm]
  obtain ⟨c, hc, solves⟩ := PTime.exists_solution (e := e) (v := v) (b := fun a => Sum.elim (T a) fun _ => 0)
    (by unfold v; ptime) (by ptime) fun a => let ⟨W, h⟩ := ex a; ⟨fun u => W u.1 u.2, (system a _).2 h⟩
  exact ⟨fun a i x => c a (i, x), by ptime, fun a => ((system a _).1 (solves a)).1,
    fun a => ((system a _).1 (solves a)).2⟩

variable {J J' : Type} [Coded J] [Fintype J] [Coded J'] [Fintype J'] {R : ∀ a, J → X a → X a → Prop} {n n' : α → ℕ}
  {T T' : ∀ a, X a → F2}

/-- T is a sum of at most n products of computed tables. Factor j is blind to window j: it takes the same value at any
two points that `R a j` relates. -/
def BlindSum (e : α → Unif.Tree) (R : ∀ a, J → X a → X a → Prop) (n : α → ℕ) (T : ∀ a, X a → F2) : Prop :=
  ∃ (I : IndexSets α) (g : ∀ a, I.T a → J → X a → F2), Listed e X ∧ PTime e g ∧ (∀ a, Fintype.card (I.T a) ≤ n a) ∧
    (∀ a i j x x', R a j x x' → g a i j x = g a i j x') ∧ ∀ a x, T a x = ∑ i, ∏ j, g a i j x

namespace BlindSum

theorem ptime (h : BlindSum e R n T) : PTime e T := by
  obtain ⟨I, g, hX, hg, -, -, eq⟩ := h
  have := hg.listed
  rw [funext₂ eq]
  ptime

theorem mono (h : BlindSum e R n T) (le : ∀ a, n a ≤ n' a) : BlindSum e R n' T :=
  let ⟨I, g, hX, hg, few, rest⟩ := h
  ⟨I, g, hX, hg, fun a => (few a).trans (le a), rest⟩

theorem congr (h : BlindSum e R n T) (eq : ∀ a x, T' a x = T a x) : BlindSum e R n T' := (funext₂ eq : T' = T) ▸ h

theorem pull (h : BlindSum e R n T) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    BlindSum e' (fun a => R (φ a)) (fun a => n (φ a)) fun a => T (φ a) :=
  let ⟨I, g, hX, hg, few, blind, eq⟩ := h
  ⟨⟨fun a => I.T (φ a)⟩, fun a => g (φ a), hX.pull φ hφ, hg.pull φ hφ, fun _ => few _, fun _ => blind _, fun _ => eq _⟩

theorem zero (hX : Listed e X) : BlindSum e R n fun _ _ => 0 :=
  ⟨⟨fun _ => Fin 0⟩, fun _ _ _ _ => 0, hX, by dsimp only; ptime, by simp, fun _ _ _ _ _ _ => rfl, by simp⟩

theorem one (hX : Listed e X) : BlindSum e R (fun _ => 1) fun _ _ => 1 :=
  ⟨⟨fun _ => Unit⟩, fun _ _ _ _ => 1, hX, by dsimp only; ptime, by simp, fun _ _ _ _ _ _ => rfl, by simp⟩

/-- A table that is blind to one window is a single product. -/
theorem of_blind (j : J) (hT : PTime e T) (blind : ∀ a x x', R a j x x' → T a x = T a x') :
    BlindSum e R (fun _ => 1) T := by
  classical
  have hX := hT.listed
  exact ⟨⟨fun _ => Unit⟩, fun a _ j' x => if j' = j then T a x else 1, hX, by dsimp only; ptime, by simp,
    fun a _ j' x x' related => ite_congr rfl (fun same => blind a x x' (same ▸ related)) fun _ => rfl, by simp⟩

theorem add (h : BlindSum e R n T) (h' : BlindSum e R n' T') :
    BlindSum e R (fun a => n a + n' a) fun a x => T a x + T' a x := by
  obtain ⟨I, g, hX, hg, few, blind, eq⟩ := h
  obtain ⟨I', g', -, hg', few', blind', eq'⟩ := h'
  exact ⟨⟨fun a => I.T a ⊕ I'.T a⟩, fun a => Sum.elim (g a) (g' a), hX, hg.sumElimTable hg',
    fun a => by simpa using add_le_add (few a) (few' a), fun a => Sum.rec (blind a) (blind' a),
    fun a x => by simp [eq, eq', Fintype.sum_sum_type]⟩

theorem mul (h : BlindSum e R n T) (h' : BlindSum e R n' T') :
    BlindSum e R (fun a => n a * n' a) fun a x => T a x * T' a x := by
  obtain ⟨I, g, hX, hg, few, blind, eq⟩ := h
  obtain ⟨I', g', -, hg', few', blind', eq'⟩ := h'
  have := hg.listed
  have := hg'.listed
  exact ⟨⟨fun a => I.T a × I'.T a⟩, fun a i j x => g a i.1 j x * g' a i.2 j x, hX, by dsimp only; ptime,
    fun a => by simpa using Nat.mul_le_mul (few a) (few' a),
    fun a i j x x' related => congrArg₂ _ (blind a _ j x x' related) (blind' a _ j x x' related),
    fun a x => by simp only [eq, eq', Fintype.sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]⟩

theorem sum [∀ a, Fintype (κ a)] {T : ∀ a, κ a → X a → F2}
    (h : BlindSum (ext e κ) (fun p => R p.1) (fun p => n p.1) fun p => T p.1 p.2) (hκ : Listed e κ) (hX : Listed e X) :
    BlindSum e R (fun a => Fintype.card (κ a) * n a) fun a x => ∑ k, T a k x := by
  obtain ⟨I, g, -, hg, few, blind, eq⟩ := h
  refine ⟨⟨fun a => Σ k, I.T ⟨a, k⟩⟩, fun a i => g ⟨a, i.1⟩ i.2, hX, .lam (hκ.sigma hg.listed) ?_, fun a => ?_,
    fun a i => blind ⟨a, i.1⟩ i.2, fun a x => ?_⟩
  · exact PTime.app _ _
      (hg.pull (fun p : Σ a, Σ k, I.T ⟨a, k⟩ => ⟨p.1, p.2.1⟩) (ptree_ext.node PTime.var.sigmaFst)) PTree.self.snd.snd
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun k _ => few ⟨a, k⟩).trans (by simp)
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun k _ => eq ⟨a, k⟩ x

theorem sum_const {K : Type} (s : Finset K) {T : K → ∀ a, X a → F2} (hX : Listed e X) (h : ∀ k, BlindSum e R n (T k)) :
    BlindSum e R (fun a => #s * n a) fun a x => ∑ k ∈ s, T k a x := by
  induction s using Finset.cons_induction with
  | empty => exact (zero hX).congr fun _ _ => sum_empty
  | cons k s new ih =>
    exact (((h k).add ih).mono fun a => by rw [card_cons, add_mul, one_mul, add_comm]).congr fun _ _ => sum_cons new

theorem prod_const {K : Type} (s : Finset K) {T : K → ∀ a, X a → F2} (hX : Listed e X) (h : ∀ k, BlindSum e R n (T k)) :
    BlindSum e R (fun a => n a ^ #s) fun a x => ∏ k ∈ s, T k a x := by
  induction s using Finset.cons_induction with
  | empty => exact (one hX).congr fun _ _ => prod_empty
  | cons k s new ih => exact (((h k).mul ih).mono fun a => by rw [card_cons, pow_succ']).congr fun _ _ => prod_cons new

/-- Any function of a constant number of such sums is such a sum. -/
theorem comp {K : Type} [Fintype K] (Φ : (K → F2) → F2) {T : K → ∀ a, X a → F2} (hX : Listed e X) (pos : ∀ a, 0 < n a)
    (h : ∀ k, BlindSum e R n (T k)) :
    BlindSum e R (fun a => (2 * n a) ^ Fintype.card K) fun a x => Φ fun k => T k a x := by
  classical
  obtain ⟨c, -, eq⟩ := (DegLE.of_card_le le_rfl Φ).exists_coeff
  refine ((sum_const (n := fun a => n a ^ Fintype.card K) (T := fun (s : Finset K) a x => c s * ∏ k ∈ s, T k a x) univ
    hX fun s => ?_).mono fun a => by simp [mul_pow]).congr fun a x => eq _
  rcases F2.eq_zero_or_one (c s) with value | value <;> simp only [value, zero_mul, one_mul]
  exacts [zero hX, (prod_const s hX h).mono fun a => Nat.pow_le_pow_right (pos a) (card_le_univ s)]

/-- The table is read through a map that respects the windows. -/
theorem comap (h : BlindSum e R n T) {R' : ∀ a, J → X' a → X' a → Prop} (ψ : ∀ a, X' a → X a) (hψ : PTime e ψ)
    (keeps : ∀ a j x x', R' a j x x' → R a j (ψ a x) (ψ a x')) : BlindSum e R' n fun a x => T a (ψ a x) := by
  obtain ⟨I, g, -, hg, few, blind, eq⟩ := h
  have := hg.listed
  have hX := hψ.listed
  exact ⟨I, fun a i j x => g a i j (ψ a x), hX, by ptime, few, fun a i j x x' h => blind a i j _ _ (keeps a j x x' h),
    fun _ _ => eq ..⟩

/-- Each old window may contain a new one. -/
theorem relabel (h : BlindSum e R n T) {R' : ∀ a, J' → X a → X a → Prop} (window : J → J')
    (keeps : ∀ a j x x', R' a (window j) x x' → R a j x x') : BlindSum e R' n T := by
  classical
  obtain ⟨I, g, hX, hg, few, blind, eq⟩ := h
  have := hg.listed
  refine ⟨I, fun a i j' x => ∏ j, if window j = j' then g a i j x else 1, hX, by ptime, few,
    fun a i j' x x' related => prod_congr rfl fun j _ =>
      ite_congr rfl (fun same => blind a i j x x' (keeps a j x x' (same ▸ related))) fun _ => rfl,
    fun a x => (eq a x).trans (sum_congr rfl fun i _ => ?_)⟩
  rw [prod_comm]
  simp

/-- Substitution. The point x selects the sum `key x` and is read at `ψ x`, and the old windows are among the new
ones. -/
theorem subst {R : ∀ a, κ a → J → X a → X a → Prop} {T : ∀ a, κ a → X a → F2} [Nonempty J]
    (h : BlindSum (ext e κ) (fun p => R p.1 p.2) (fun p => n p.1) fun p => T p.1 p.2) (hn : PTime e n)
    {R' : ∀ a, J' → X' a → X' a → Prop} (window : J → J') (key : ∀ a, X' a → κ a) (ψ : ∀ a, X' a → X a)
    (hkey : PTime e key) (hψ : PTime e ψ)
    (keeps : ∀ a j x x', R' a (window j) x x' → key a x = key a x' ∧ R a (key a x) j (ψ a x) (ψ a x')) :
    BlindSum e R' n fun a x => T a (key a x) (ψ a x) := by
  classical
  obtain ⟨I, g, hX, hg, few, blind, eq⟩ := h
  have hI := hg.listed
  have hX' := hψ.listed
  -- The terms of all the sums are numbered in the same way.
  obtain ⟨number, hnumber⟩ := hI.exists_embedding (.fin (hn.weaken (ι := κ))) fun p => by simpa using few p
  obtain ⟨G, hG, blindG, eqG⟩ : ∃ G : ∀ a, κ a → Fin (n a) → J → X a → F2, PTime (ext e κ) (fun p => G p.1 p.2) ∧
      (∀ a k i j x x', R a k j x x' → G a k i j x = G a k i j x') ∧ ∀ a k x, T a k x = ∑ i, ∏ j, G a k i j x := by
    refine ⟨fun a k => Function.extend (number ⟨a, k⟩) (g ⟨a, k⟩) fun _ _ _ => 0, hnumber.extend
      (fun p => (number p).injective) hg (.lam (.fin hn.weaken) (.lam (.const J) (.lam hX.weaken.weaken (.const _)))),
      fun a k i j x x' related => ?_, fun a k x => ?_⟩
    · by_cases used : ∃ i', number ⟨a, k⟩ i' = i
      · obtain ⟨i, rfl⟩ := used
        simpa only [(number ⟨a, k⟩).injective.extend_apply] using blind ⟨a, k⟩ i j x x' related
      · simp only [Function.extend_apply' _ _ _ used]
    · refine (eq ⟨a, k⟩ x).trans
        (Fintype.sum_of_injective _ (number ⟨a, k⟩).injective _ _ (fun i unused => ?_) fun i => ?_)
      · simp [Function.extend_apply' _ _ _ unused]
      · simp only [(number ⟨a, k⟩).injective.extend_apply]
  refine relabel (R := fun a j => R' a (window j)) ⟨⟨fun a => Fin (n a)⟩, fun a i j x => G a (key a x) i j (ψ a x), hX',
    by dsimp only; ptime, by simp, fun a i j x x' related => ?_, fun _ _ => eqG ..⟩ window fun _ _ _ _ => id
  obtain ⟨keys, near⟩ := keeps a j x x' related
  exact (blindG _ _ _ _ _ _ near).trans (congrArg (G a · i j (ψ a x')) keys)

end BlindSum
end NoAdvice
