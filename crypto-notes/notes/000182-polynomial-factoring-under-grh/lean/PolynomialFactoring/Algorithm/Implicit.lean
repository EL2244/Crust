import PolynomialFactoring.Algorithm.Moments
import PolynomialFactoring.Algorithm.Recursion
import Shared.Algebra.Polynomial.Lagrange

/-!
# Computing with a set through its functions

The machine is never given the elements of a set `S`. They are named by distinct field elements, their keys, and the
machine has the polynomial whose roots are the keys. A function on `S` is then a polynomial modulo that one, and a
subset is its indicator. The rules below let us describe the algorithm by what it does to the elements.

Section 9.1 of the paper gives the algebra of functions by its structure constants instead. We can afford one generator,
the key, because a field too small to hold all the keys can be searched outright.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Lagrange Classical

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {K σ : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)]

/-- The polynomial whose roots are the keys of the elements of `S` is computed in polynomial time. -/
structure ImplicitSet (e : α → Tree) (S : ∀ a, Finset (σ a)) (key : ∀ a, σ a → K a) : Prop where
  field : Effective e K
  counts : ∀ a, CountsTo (K a) #(S a)
  injOn : ∀ a, Set.InjOn (key a) (S a)
  polynomial : PTime e fun a => nodal (S a) (key a)

/-- A polynomial that takes the key of each `u ∈ S` to `φ u` is computed in polynomial time. -/
structure ImplicitFun (e : α → Tree) (S : ∀ a, Finset (σ a)) (key φ : ∀ a, σ a → K a) : Prop where
  set : ImplicitSet e S key
  exists_polynomial : ∃ g : ∀ a, (K a)[X], PTime e g ∧ ∀ a, ∀ u ∈ S a, (g a).eval (key a u) = φ a u

/-- A property of the elements of `S` whose indicator is an implicit function. -/
structure ImplicitPred (e : α → Tree) (S : ∀ a, Finset (σ a)) (key : ∀ a, σ a → K a) (P : ∀ a, σ a → Prop) : Prop where
  indicator : ImplicitFun e S key fun a u => if P a u then 1 else 0

variable {S : ∀ a, Finset (σ a)} {key φ ψ : ∀ a, σ a → K a} {P Q : ∀ a, σ a → Prop} {n : α → ℕ}

namespace ImplicitSet

variable (h : ImplicitSet e S key)
include h

/-- The rules named `pull` pass to other parameters, from which the machine can compute what it was given before. -/
theorem pull (ρ : α' → α) (hρ : PTree e' fun a => e (ρ a)) : ImplicitSet e' (fun a => S (ρ a)) fun a => key (ρ a) :=
  ⟨h.field.pull ρ hρ, fun _ => h.counts _, fun _ => h.injOn _, h.polynomial.pull ρ hρ⟩

/-- The rules named `weaken` enter a loop, where the machine is also given a counter `p.2`. -/
theorem weaken : ImplicitSet (ext e fun _ => ℕ) (fun p => S p.1) fun p => key p.1 := h.pull Sigma.fst ptree_ext

theorem card : PTime e fun a => #(S a) := (PTime.natDegree h.polynomial).congr fun _ => natDegree_nodal.symm

theorem const {c : ∀ a, K a} (hc : PTime e c) : ImplicitFun e S key fun a _ => c a :=
  ⟨h, _, PTime.C h.field hc, by simp⟩

theorem natCast (hn : PTime e n) : ImplicitFun e S key fun a _ => (n a : K a) :=
  h.const (PTime.natCast h.field.add h.field.mul hn)

theorem zero : ImplicitFun e S key fun _ _ => 0 := h.const (PTime.zero h.field.add)

theorem one : ImplicitFun e S key fun _ _ => 1 := h.const (PTime.one h.field.mul)

theorem self : ImplicitFun e S key key := ⟨h, _, PTime.X h.field, by simp⟩

end ImplicitSet

theorem eval_modByMonic_nodal {K σ : Type} [Field K] {S : Finset σ} {key : σ → K} {u : σ} (hu : u ∈ S) (g : K[X]) :
    (g %ₘ nodal S key).eval (key u) = g.eval (key u) := eval₂_modByMonic_eq_self_of_root (eval_nodal_at_node hu)

namespace ImplicitFun

variable (h : ImplicitFun e S key φ)
include h

theorem congr (eq : ∀ a, ∀ u ∈ S a, φ a u = ψ a u) : ImplicitFun e S key ψ :=
  let ⟨hS, g, hg, value⟩ := h
  ⟨hS, g, hg, fun a u hu => (value a u hu).trans (eq a u hu)⟩

theorem pull (ρ : α' → α) (hρ : PTree e' fun a => e (ρ a)) :
    ImplicitFun e' (fun a => S (ρ a)) (fun a => key (ρ a)) fun a => φ (ρ a) :=
  let ⟨hS, _, hg, value⟩ := h
  ⟨hS.pull ρ hρ, _, hg.pull ρ hρ, fun _ => value _⟩

theorem weaken : ImplicitFun (ext e fun _ => ℕ) (fun p => S p.1) (fun p => key p.1) fun p => φ p.1 :=
  h.pull Sigma.fst ptree_ext

theorem add (h' : ImplicitFun e S key ψ) : ImplicitFun e S key fun a u => φ a u + ψ a u :=
  let ⟨hS, _, hg, value⟩ := h
  let ⟨_, _, hg', value'⟩ := h'
  ⟨hS, _, PTime.addPolynomial hS.field hg hg', fun a u hu => by rw [eval_add, value a u hu, value' a u hu]⟩

theorem sub (h' : ImplicitFun e S key ψ) : ImplicitFun e S key fun a u => φ a u - ψ a u :=
  let ⟨hS, _, hg, value⟩ := h
  let ⟨_, _, hg', value'⟩ := h'
  ⟨hS, _, PTime.subPolynomial hS.field hg hg', fun a u hu => by rw [eval_sub, value a u hu, value' a u hu]⟩

theorem mul (h' : ImplicitFun e S key ψ) : ImplicitFun e S key fun a u => φ a u * ψ a u :=
  let ⟨hS, _, hg, value⟩ := h
  let ⟨_, _, hg', value'⟩ := h'
  ⟨hS, _, PTime.mulPolynomial hS.field hg hg', fun a u hu => by rw [eval_mul, value a u hu, value' a u hu]⟩

theorem eval {f : ∀ a, (K a)[X]} (hf : PTime e f) : ImplicitFun e S key fun a u => (f a).eval (φ a u) :=
  let ⟨hS, _, hg, value⟩ := h
  ⟨hS, _, PTime.compPolynomial hS.field hf hg, fun a u hu => by rw [eval_comp, value a u hu]⟩

theorem pow (hn : PTime e n) : ImplicitFun e S key fun a u => φ a u ^ n a :=
  (h.eval (PTime.powPolynomial h.set.field (PTime.X h.set.field) hn)).congr (by simp)

/-- Inverses are powers, by Fermat's little theorem. -/
theorem inv : ImplicitFun e S key fun a u => (φ a u)⁻¹ := by
  obtain ⟨hS, g, hg, value⟩ := h
  have hK := hS.field
  have exponent : BTime e fun a => 2 * Nat.card (K a) - 3 := by effective
  refine ⟨hS, _, PTime.powMod hK hg exponent ⟨hS.polynomial, fun _ => nodal_monic⟩, fun a u hu => ?_⟩
  have := hK.finite a
  have := Fintype.ofFinite (K a)
  have two := Fintype.one_lt_card (α := K a)
  rw [eval_modByMonic_nodal hu, eval_pow, value a u hu, Nat.card_eq_fintype_card]
  by_cases zero : φ a u = 0
  · rw [zero, inv_zero, zero_pow (by omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 * Fintype.card (K a) - 3 + 1 = (Fintype.card (K a) - 1) * 2 by omega, pow_mul,
      FiniteField.pow_card_sub_one_eq_one _ zero, one_pow]

/-- The polynomial of least degree that gives the function. -/
theorem interpolate [∀ a, DecidableEq (σ a)] : PTime e fun a => interpolate (S a) (key a) (φ a) := by
  obtain ⟨hS, g, hg, value⟩ := h
  refine (PTime.modByMonic hS.field hg ⟨hS.polynomial, fun _ => nodal_monic⟩).congr fun a =>
    (eq_interpolate_of_eval_eq _ (hS.injOn a) ?_ fun u hu => (eval_modByMonic_nodal hu _).trans (value a u hu)).symm
  exact (degree_modByMonic_lt _ nodal_monic).trans_eq degree_nodal

omit h in
theorem sum_range {φ : ∀ p : Σ _ : α, ℕ, σ p.1 → K p.1} (hS : ImplicitSet e S key) (hn : PTime e n)
    (h : ImplicitFun (ext e fun _ => ℕ) (fun p => S p.1) (fun p => key p.1) φ) :
    ImplicitFun e S key fun a u => ∑ i ∈ range (n a), φ ⟨a, i⟩ u :=
  let ⟨_, g, hg, value⟩ := h
  ⟨hS, _, PTime.sumPolynomial (F := fun a i => g ⟨a, i⟩) hS.field hn.finsetRange hg, fun a u hu =>
    (eval_finsetSum ..).trans (sum_congr rfl fun i _ => value ⟨a, i⟩ u hu)⟩

/-- Level sets: the indicator of `x = 0` is `1 - x x⁻¹`. -/
theorem eq (h' : ImplicitFun e S key ψ) : ImplicitPred e S key fun a u => φ a u = ψ a u :=
  ⟨(h.set.one.sub ((h.sub h').mul (h.sub h').inv)).congr fun a u _ => by
    by_cases eq : φ a u = ψ a u
    · simp [eq]
    · simp [eq, mul_inv_cancel₀ (sub_ne_zero.2 eq)]⟩

end ImplicitFun

namespace ImplicitPred

variable (h : ImplicitPred e S key P)
include h

theorem set : ImplicitSet e S key := h.indicator.set

theorem congr (iff : ∀ a, ∀ u ∈ S a, (P a u ↔ Q a u)) : ImplicitPred e S key Q :=
  ⟨h.indicator.congr fun a u hu => by simp only [iff a u hu]⟩

theorem pull (ρ : α' → α) (hρ : PTree e' fun a => e (ρ a)) :
    ImplicitPred e' (fun a => S (ρ a)) (fun a => key (ρ a)) fun a => P (ρ a) := ⟨h.indicator.pull ρ hρ⟩

theorem weaken : ImplicitPred (ext e fun _ => ℕ) (fun p => S p.1) (fun p => key p.1) fun p => P p.1 :=
  h.pull Sigma.fst ptree_ext

theorem not : ImplicitPred e S key fun a u => ¬P a u :=
  ⟨(h.set.one.sub h.indicator).congr fun a u _ => by by_cases p : P a u <;> simp [p]⟩

theorem and (h' : ImplicitPred e S key Q) : ImplicitPred e S key fun a u => P a u ∧ Q a u :=
  ⟨(h.indicator.mul h'.indicator).congr fun a u _ => by by_cases p : P a u <;> simp [p]⟩

theorem or (h' : ImplicitPred e S key Q) : ImplicitPred e S key fun a u => P a u ∨ Q a u :=
  (h.not.and h'.not).not.congr fun _ _ _ => by tauto

theorem ite [∀ a, DecidablePred (P a)] (hφ : ImplicitFun e S key φ) (hψ : ImplicitFun e S key ψ) :
    ImplicitFun e S key fun a u => if P a u then φ a u else ψ a u :=
  ((h.indicator.mul hφ).add (h.not.indicator.mul hψ)).congr fun a u _ => by by_cases p : P a u <;> simp [p]

end ImplicitPred

/-- A test that does not look at the element. -/
theorem ImplicitSet.test {c : α → Prop} (h : ImplicitSet e S key) (hc : PDec e c) :
    ImplicitPred e S key fun a _ => c a :=
  ⟨h.const (PTime.ite hc (PTime.one h.field.mul) (PTime.zero h.field.add))⟩

/-! ## Loops -/

/-- A sequence of subsets, each of which is computed from the one before. -/
theorem ImplicitPred.induction (P : ∀ a, ℕ → σ a → Prop) (hn : PTime e n) (start : ImplicitPred e S key fun a => P a 0)
    (step : ∀ {α' : Type} {e' : α' → Tree} (ρ : α' → α) (i : α' → ℕ), (PTree e' fun a => e (ρ a)) →
      (ImplicitPred e' (fun a => S (ρ a)) (fun a => key (ρ a)) fun a => P (ρ a) (i a)) →
      ImplicitPred e' (fun a => S (ρ a)) (fun a => key (ρ a)) fun a => P (ρ a) (i a + 1)) :
    ImplicitPred e S key fun a => P a (n a) :=
  have hS := start.set
  have last := ptime_induction (fun a i => interpolate (S a) (key a) fun u => if P a i u then 1 else 0) hn
    (SmallIf.natDegree_le hS.field hS.card.pred.pbound) (fun _ _ => natDegree_interpolate_le _)
    start.indicator.interpolate
    fun ρ i hρ _ known => (step ρ i hρ
      ⟨hS.pull ρ hρ, _, known, fun _ _ => eval_interpolate_at_node _ (hS.injOn _)⟩).indicator.interpolate
  ⟨hS, _, last, fun _ _ => eval_interpolate_at_node _ (hS.injOn _)⟩

/-- A table of functions, in which the entry `(i + 1, j)` is computed from the entries `(i, k)` with `k ≤ j`. -/
theorem ImplicitFun.induction {m : α → ℕ} (φ : ∀ a, ℕ → ℕ → σ a → K a) (hS : ImplicitSet e S key) (hn : PTime e n)
    (hm : PTime e m) (start : ImplicitFun (ext e fun _ => ℕ) (fun p => S p.1) (fun p => key p.1) fun p => φ p.1 0 p.2)
    (step : ∀ {α' : Type} {e' : α' → Tree} (ρ : α' → α) (i j : α' → ℕ), (PTree e' fun a => e (ρ a)) → PTime e' i →
      PTime e' j → (ImplicitFun (ext e' fun _ => ℕ) (fun p => S (ρ p.1)) (fun p => key (ρ p.1))
        fun p => φ (ρ p.1) (i p.1) (min p.2 (j p.1))) →
      ImplicitFun e' (fun a => S (ρ a)) (fun a => key (ρ a)) fun a => φ (ρ a) (i a + 1) (j a)) :
    ImplicitFun e S key fun a => φ a (n a) (m a) := by
  -- The machine keeps one row of the table, as a list of polynomials.
  let row (a : α) (i : ℕ) :=
    (List.range (m a + 1)).map fun k => Lagrange.interpolate (S a) (key a) (φ a i (min k (m a)))
  have read {α' : Type} {e' : α' → Tree} (ρ : α' → α) (i j : α' → ℕ) (hρ : PTree e' fun a => e (ρ a)) (hj : PTime e' j)
      (le : ∀ a, j a ≤ m (ρ a)) (known : PTime e' fun a => row (ρ a) (i a)) :
      ImplicitFun e' (fun a => S (ρ a)) (fun a => key (ρ a)) fun a => φ (ρ a) (i a) (j a) :=
    ⟨hS.pull ρ hρ, _, known.getD hj (PTime.zeroPolynomial (hS.field.pull ρ hρ)), fun a u hu => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le (le a)),
        Option.map_some, Option.getD_some, eval_interpolate_at_node _ (hS.injOn _) hu, min_eq_left (le a)]⟩
  refine read id n m PTree.self hm (fun _ => le_rfl) (ptime_induction row hn
    (SmallIf.list hm.succ.pbound (SmallIf.natDegree_le hS.field hS.card.pred.pbound))
    (fun a i => ⟨by simp [row], List.forall_mem_map.2 fun _ _ => natDegree_interpolate_le _⟩) ?_
    fun {α' e'} ρ i hρ hi known => ?_)
  · exact hm.succ.range.map (start.pull (fun p : Σ _ : α, ℕ => ⟨p.1, min p.2 (m p.1)⟩)
      (ptree_ext.node (PTime.var.minNat hm.weaken))).interpolate
  · have hm := hm.pull ρ hρ
    have hρ : PTree (ext e' fun _ => ℕ) fun p => e (ρ p.1) := hρ.pull Sigma.fst ptree_ext
    have hj : PTime (ext e' fun _ => ℕ) fun p => min p.2 (m (ρ p.1)) := PTime.var.minNat hm.weaken
    have earlier := read (e' := ext (ext e' fun _ => ℕ) fun _ => ℕ) (fun p => ρ p.1.1) (fun p => i p.1.1)
      (fun p => min p.2 (min p.1.2 (m (ρ p.1.1)))) (hρ.pull Sigma.fst ptree_ext) (PTime.var.minNat hj.weaken)
      (fun _ => (min_le_right ..).trans (min_le_right ..)) known.weaken.weaken
    have entry := (step (fun p => ρ p.1) (fun p => i p.1) _ hρ hi.weaken hj earlier).interpolate
    exact hm.succ.range.map
      (f := fun a k => Lagrange.interpolate (S (ρ a)) (key (ρ a)) (φ (ρ a) (i a + 1) (min k (m (ρ a))))) entry

end PolynomialFactoring
