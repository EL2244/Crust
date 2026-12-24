import NoAdvice.Circuits.Hardness
import NoAdvice.Circuits.Shallow

/-! # Writing a quadratic circuit, level by level

The scheme fixes the width and the first level of its layered circuits. The reduction has to know the gates. We write
them in stages: each stage takes some values that sit on the last level so far, and puts quadratic polynomials in them
on wires of the next. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Pke.BiasedNoise

/-- A list of quadratic terms, collected into a matrix of coefficients. -/
theorem sum_terms {A K : Type} [Fintype A] [Fintype K] (c : K → F2) (l r : K → A) (y : A → F2) :
    ∑ i, ∑ j, spread (fun k => (l k, r k)) c (i, j) * (y i * y j) = ∑ k, c k * (y (l k) * y (r k)) := by
  rw [← Fintype.sum_prod_type']
  simp only [spread, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Finset.sum_eq_single (l k, r k) (fun _ _ ne => by rw [ite_eq_right ne.symm, zero_mul]) (by simp), ite_eq_left rfl]

/-- A level depends only on the gates below it. -/
theorem layered_val_congr {Q I N : Type} [Fintype N] (inp : N → I) {c c' : ℕ → N → Option N → Option N → Q ⊕ F2}
    (ρ : Q → F2) (x : I → F2) {d : ℕ} (h : ∀ j < d, c j = c' j) :
    (Layered.mk inp c).val ρ x d = (Layered.mk inp c').val ρ x d := by
  induction d with
  | zero => rfl
  | succ d ih => exact funext fun w => by simp only [Layered.val, ih fun j lt => h j (by omega), h d (by omega)]

/-- The gates that put the polynomials c in the wires pos on the wires σ. -/
def wired {A B N : Type} [Fintype A] [Fintype B] (pos : A → N) (σ : B → N) (c : B → Option A → Option A → F2) (n : N)
    (s t : Option N) : F2 :=
  spread σ (fun b => spread (fun k : Option A × Option A => (k.1.map pos, k.2.map pos)) (fun k => c b k.1 k.2) (s, t)) n

theorem val_wired {Q I A B N : Type} [Fintype A] [Fintype B] [Fintype N] {Γ : Layered Q I N} {pos : A → N} {σ : B → N}
    {c : B → Option A → Option A → F2} {d : ℕ} {ρ : Q → F2} {x : I → F2} {u : A → F2} (inj : Function.Injective σ)
    (gates : Γ.coef d = fun n s t => .inr (wired pos σ c n s t)) (below : ∀ i, Γ.val ρ x d (pos i) = u i) (b : B) :
    Γ.val ρ x (d + 1) (σ b) = ∑ i, ∑ j, c b i j * (i.elim 1 u * j.elim 1 u) := by
  have read (i : Option A) : (i.map pos).elim 1 (Γ.val ρ x d) = i.elim 1 u := by cases i; exacts [rfl, below _]
  simp only [Layered.val, gates, wired, spread_apply inj, Sum.elim_inr]
  refine (sum_terms (fun k : Option A × Option A => c b k.1 k.2) (·.1.map pos) (·.2.map pos)
    (·.elim 1 (Γ.val ρ x d))).trans ?_
  simp only [read, Fintype.sum_prod_type]

variable {α : Type} {e : α → Unif.Tree} {X A B K Q I N : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)]
  [∀ a, Coded (B a)] [∀ a, Fintype (B a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (Q a)] [∀ a, Coded (N a)]
  [∀ a, Fintype (N a)]

/-- Every entry of v is a quadratic polynomial, with computed coefficients, in the entries of u. -/
def QuadStep (e : α → Unif.Tree) (u : ∀ a, X a → A a → F2) (v : ∀ a, X a → B a → F2) : Prop :=
  ∃ c : ∀ a, B a → Option (A a) → Option (A a) → F2, PTime (ext e B) (fun b => c b.1 b.2) ∧
    ∀ a x b, v a x b = ∑ i, ∑ j, c a b i j * (i.elim 1 (u a x) * j.elim 1 (u a x))

namespace QuadStep
variable {u : ∀ a, X a → A a → F2} {v : ∀ a, X a → B a → F2}

/-- The polynomials may be given as lists of terms, each a coefficient and two factors. -/
theorem of_terms (term : ∀ a, B a → K a → F2 × Option (A a) × Option (A a)) (hA : Unif.Listed e A)
    (hK : Unif.Listed e K) (time : PTime (ext (ext e B) fun b => K b.1) fun k => term k.1.1 k.1.2 k.2)
    (eq : ∀ a x b, v a x b =
      ∑ k, (term a b k).1 * ((term a b k).2.1.elim 1 (u a x) * (term a b k).2.2.elim 1 (u a x))) : QuadStep e u v :=
  ⟨fun a b i j => spread (fun k => (term a b k).2) (fun k => (term a b k).1) (i, j), by unfold spread; ptime,
    fun a x b => (eq a x b).trans
      (sum_terms _ (fun k => (term a b k).2.1) (fun k => (term a b k).2.2) (·.elim 1 (u a x))).symm⟩

theorem of_affine {g : ∀ a, (A a → F2) → B a → F2} (h : UAffine e g) (hA : Unif.Listed e A) :
    QuadStep e u fun a x => g a (u a x) := by
  obtain ⟨c, hc, eq⟩ := h.exists_coeff
  refine .of_terms (fun a b (k : Option (A a)) => (c a (position b) (k.map position), k, none)) hA hA.option (by ptime)
    fun a x b => ((eq a _ (position b)).trans (affForm_bits ..)).trans ?_
  simp only [affForm, Option.elim_none, mul_one]

theorem refl (hA : Unif.Listed e A) : QuadStep e u u := .of_affine (g := fun _ z => z) (by ptime) hA

end QuadStep

/-- There are computed gates, on top of the first level inp, with which the wires pos of level d carry the values u. -/
def Reaches (e : α → Unif.Tree) (inp : ∀ a, N a → I a) (d : α → ℕ) (u : ∀ a, (Q a → F2) × (I a → F2) → A a → F2)
    (pos : ∀ a, A a → N a) : Prop :=
  PTime e pos ∧ ∃ c : ∀ a, ℕ → N a → Option (N a) → Option (N a) → Q a ⊕ F2,
    PTime (ext e fun _ => ℕ) (fun j => c j.1 j.2) ∧
    ∀ a x i, (Layered.mk (inp a) (c a)).val x.1 x.2 (d a) (pos a i) = u a x i

namespace Reaches
variable {inp : ∀ a, N a → I a} {d : α → ℕ} {u : ∀ a, (Q a → F2) × (I a → F2) → A a → F2} {pos : ∀ a, A a → N a}

/-- Level 1 collects some public bits, which enter as coefficients, and some wires of level 0. -/
theorem first (q : ∀ a, A a → Q a) (wire : ∀ a, B a → N a) (hq : PTime e q) (hwire : PTime e wire)
    (hN : Unif.Listed e N) (room : ∀ a, Fintype.card (A a) + Fintype.card (B a) ≤ Fintype.card (N a)) :
    ∃ pos, Reaches e inp (fun _ => 1)
      (fun a x => Sum.elim (fun i => x.1 (q a i)) fun i => x.2 (inp a (wire a i))) pos := by
  have both := hq.listed.sum hwire.listed
  obtain ⟨σ, hσ⟩ := both.exists_embedding hN fun a => by simpa using room a
  have := hσ.unlam
  -- The wire σ k has a single term: a public bit times 1, or 1 times a wire of level 0.
  refine ⟨fun a i => σ a i, hσ,
    fun a _ n i j => ((allOf (A a ⊕ B a)).find? fun k => decide (σ a k = n)).elim (.inr 0) fun k =>
      if i = k.elim (fun _ => none) (fun b => some (wire a b)) ∧ j = none
      then k.elim (fun k => .inl (q a k)) fun _ => .inr 1 else .inr 0,
    by ptime, fun a x k => ?_⟩
  have found : ((allOf (A a ⊕ B a)).find? fun k' => decide (σ a k' = σ a k)) = some k := by
    cases h : (allOf (A a ⊕ B a)).find? fun k' => decide (σ a k' = σ a k)
    · simpa using List.find?_eq_none.1 h k (by simp)
    · simpa using List.find?_some h
  rw [Layered.val, ← Fintype.sum_prod_type',
    Finset.sum_eq_single (k.elim (fun _ => none) fun b => some (wire a b), none)]
  · simp only [found]
    cases k <;> simp [Layered.val]
  · intro p _ ne
    simp only [found, Option.elim_some, ite_eq_right (mt Prod.ext_iff.2 ne)]
    simp
  · simp

/-- The values `v 0`, …, `v k` are put on the next k + 1 levels. -/
theorem steps (h : Reaches e inp d u pos) (v : ∀ a, ℕ → (Q a → F2) × (I a → F2) → B a → F2)
    (first : QuadStep e u fun a => v a 0)
    (next : QuadStep (ext e fun _ => ℕ) (fun j => v j.1 j.2) fun j => v j.1 (j.2 + 1))
    (σ : ∀ a, B a → N a) (inj : ∀ a, Function.Injective (σ a)) (hσ : PTime e σ) (hN : Unif.Listed e N) (hd : PTime e d)
    (k : α → ℕ) : Reaches e inp (fun a => d a + 1 + k a) (fun a => v a (k a)) σ := by
  obtain ⟨hpos, c, hc, eq⟩ := h
  obtain ⟨⟨c₀, h₀, eq₀⟩, c₁, h₁, eq₁⟩ := And.intro first next
  have := hpos.listed
  have := hσ.listed
  obtain ⟨c', hc', def'⟩ := exists_name (show PTime (ext e fun _ => ℕ) fun j => if j.2 < d j.1 then c j.1 j.2 else
    fun n s t => .inr (if j.2 = d j.1 then wired (pos j.1) (σ j.1) (c₀ j.1) n s t
      else wired (σ j.1) (σ j.1) (c₁ ⟨j.1, j.2 - (d j.1 + 1)⟩) n s t) by unfold wired spread; ptime)
  refine ⟨hσ, fun a j => c' ⟨a, j⟩, hc', fun a x => ?_⟩
  dsimp only
  induction k a with
  | zero =>
    exact fun b => (val_wired (inj a) (by simp [def']) (fun i =>
      (congrFun (layered_val_congr _ _ _ fun j lt => by simp [def', lt]) _).trans (eq a x i)) b).trans (eq₀ a x b).symm
  | succ j ih =>
    refine fun b => (val_wired (inj a) ?_ ih b).trans (eq₁ ⟨a, j⟩ x b).symm
    simp only [def', ite_eq_right (show ¬d a + 1 + j < d a by omega), ite_eq_right (show d a + 1 + j ≠ d a by omega)]
    rw [Nat.add_sub_cancel_left]

/-- One step, after which the values are copied through k further levels. -/
theorem step {v : ∀ a, (Q a → F2) × (I a → F2) → B a → F2} (h : Reaches e inp d u pos) (first : QuadStep e u v)
    (σ : ∀ a, B a → N a) (inj : ∀ a, Function.Injective (σ a)) (hσ : PTime e σ) (hN : Unif.Listed e N) (hd : PTime e d)
    (k : ℕ) : Reaches e inp (fun a => d a + 1 + k) v σ :=
  h.steps (fun a _ => v a) first (.refl (hσ.listed.pull _ ptree_ext)) σ inj hσ hN hd fun _ => k

end Reaches
end NoAdvice
