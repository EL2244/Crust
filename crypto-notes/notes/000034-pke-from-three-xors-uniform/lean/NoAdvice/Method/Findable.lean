import NoAdvice.Method.Coins

/-! # Advice that can be found

A proof for circuits may fix any value of a parameter and wire it in. An algorithm has only the values that it can
find. So the quantifier "for all parameters a" is replaced by

    ∀ᶠ a in findable e, P a,

which says that no algorithm finds the code `e a` of a parameter that violates P, except with negligible probability.
The algorithm starts from an *input*, such as the security parameter in unary. Polynomial and negligible refer to the
length of this input, so subexponential security is the case of a long input.

There is one rule, `rarely_drawn`: whatever can be drawn from a findable parameter is findable too. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Filter

/-- Every parameter belongs to an input, from which an algorithm would have to find it. -/
class HasInput (α : Type) where
  input : α → Unif.Tree
export HasInput (input)

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {P : α → Prop}

instance {ι : α → Type} : HasInput (Σ a, ι a) := ⟨fun p => input p.1⟩
instance {c : α → Prop} : HasInput {a // c a} := ⟨fun p => input p.1⟩

/-- What an algorithm knows once it has found a parameter. -/
def withInput (e : α → Unif.Tree) (a : α) : Unif.Tree := .node (input a) (e a)

theorem ptree_withInput : PTree (withInput e) e := PTree.self.snd

/-- The numbers f i are smaller than every inverse polynomial, for long inputs i. -/
def Vanishes (f : Unif.Tree → ℝ) : Prop := ∀ B : Unif.Tree → ℕ, PBound enc B → ∃ N, ∀ i, N ≤ i.size → B i * f i ≤ 1

theorem Vanishes.of_le_mul {f g : Unif.Tree → ℝ} (h : Vanishes g) {C : Unif.Tree → ℕ} (hC : PBound enc C)
    (le : ∀ i, f i ≤ C i * g i) : Vanishes f := fun B hB =>
  (h _ (hB.mul hC)).imp fun _ small i hi => by
    have := small i hi
    rw [Nat.cast_mul, mul_assoc] at this
    exact (mul_le_mul_of_nonneg_left (le i) (Nat.cast_nonneg _)).trans this

theorem Vanishes.mono {f g : Unif.Tree → ℝ} (h : Vanishes g) (le : ∀ i, f i ≤ g i) : Vanishes f :=
  h.of_le_mul (.const 1) (by simpa using le)

theorem Vanishes.add {f g : Unif.Tree → ℝ} (hf : Vanishes f) (hg : Vanishes g) : Vanishes fun i => f i + g i := by
  intro B hB
  obtain ⟨M, hM⟩ := hf _ (hB.add hB)
  obtain ⟨N, hN⟩ := hg _ (hB.add hB)
  refine ⟨M + N, fun i hi => ?_⟩
  have h₁ := hM i (by omega)
  have h₂ := hN i (by omega)
  rw [Nat.cast_add] at h₁ h₂
  linarith

/-- A probabilistic polynomial-time algorithm that looks for advice. -/
structure Finder : Type 1 where
  Ω : Unif.Tree → Type
  [coded : ∀ i, Coded (Ω i)]
  [finite : ∀ i, Finite (Ω i)]
  [nonempty : ∀ i, Nonempty (Ω i)]
  out : ∀ i, Ω i → Unif.Tree
  coins : Coins enc Ω
  time : PTime (ext enc Ω) fun p => out p.1 p.2
attribute [instance] Finder.coded Finder.finite Finder.nonempty

/-- The tree x is the code of a parameter that belongs to the input i and violates P. -/
def Violates (e : α → Unif.Tree) (P : α → Prop) (i x : Unif.Tree) : Prop := ∃ a, input a = i ∧ e a = x ∧ ¬P a

theorem pr_eq_zero {β : Type} (μ : Law β) {E : β → Prop} (h : ∀ x, ¬E x) : μ.pr E = 0 := by
  classical simp [Law.pr_eq, h]

/-- The properties that hold for all the parameters that an algorithm can find. -/
def findable (e : α → Unif.Tree) : Filter α where
  sets := {P | ∀ F : Finder, Vanishes fun i => (unif (F.Ω i)).pr fun ω => Violates e (· ∈ P) i (F.out i ω)}
  univ_sets F B _ := ⟨0, fun i _ => by
    dsimp only
    rw [pr_eq_zero _ fun _ ⟨_, _, _, h⟩ => h trivial]
    simp⟩
  sets_of_superset h sub F := (h F).mono fun _ => Law.pr_mono _ fun _ ⟨a, hi, he, bad⟩ => ⟨a, hi, he, mt (@sub a) bad⟩
  inter_sets {S T} h h' F := ((h F).add (h' F)).mono fun _ =>
    (Law.pr_mono _ fun _ ⟨a, hi, he, bad⟩ => (Classical.em (a ∈ S)).elim
      (fun hS => .inr ⟨a, hi, he, fun hT => bad ⟨hS, hT⟩⟩) fun hS => .inl ⟨a, hi, he, hS⟩).trans (Law.pr_or_le ..)

theorem eventually_findable : (∀ᶠ a in findable e, P a) ↔
    ∀ F : Finder, Vanishes fun i => (unif (F.Ω i)).pr fun ω => Violates e P i (F.out i ω) := Iff.rfl

attribute [irreducible] findable

/-- Short inputs do not matter. -/
theorem eventually_long_input (e : α → Unif.Tree) (N : ℕ) : ∀ᶠ a in findable e, N ≤ (input a).size :=
  eventually_findable.2 fun F B _ => ⟨N, fun i hi => by
    dsimp only
    rw [pr_eq_zero _ fun _ ⟨_, eq, _, h⟩ => h (hi.trans_eq (congrArg Tree.size eq.symm))]
    simp⟩

/-- A number that is polynomial in a found parameter is polynomial in the input. -/
theorem Finder.exists_bound (F : Finder) {N : α → ℕ} (hN : PBound (withInput e) N) :
    ∃ B : Unif.Tree → ℕ, Total B ∧ ∀ a ω, e a = F.out (input a) ω → N a ≤ B (input a) := by
  obtain ⟨c, hc⟩ := hN
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le F.time.size F.coins.bounded
  obtain ⟨B, hB, le'⟩ := ((((PBound.size (e := enc)).add hb).add (.const 2)).pow c).exists_ptime
  refine ⟨B, hB, fun a ω eq => (hc a).trans (le_trans (Nat.pow_le_pow_left ?_ c) (le' _))⟩
  have : (F.out (input a) ω).size ≤ b (input a) := le ⟨_, ω⟩
  show (input a).size + (e a).size + 1 + 1 ≤ (input a).size + b (input a) + 2
  rw [eq]
  omega

/-- **What is drawn from a findable parameter is findable.** If no algorithm finds a violation of P, then a
polynomial-time experiment g that starts from a findable parameter rarely ends in one. -/
theorem rarely_drawn (h : ∀ᶠ a in findable e, P a) {Ξ : α' → Type} [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)]
    [∀ a, Nonempty (Ξ a)] (hΞ : Coins (withInput e') Ξ) (g : ∀ a, Ξ a → Unif.Tree)
    (hg : PTime (ext (withInput e') Ξ) fun p => g p.1 p.2) {N : α' → ℕ} (hN : PBound (withInput e') N) :
    ∀ᶠ a in findable e', N a * ((unif (Ξ a)).pr fun ξ => Violates e P (input a) (g a ξ)) ≤ 1 := by
  classical
  obtain ⟨r, d, hr, hd, share⟩ := hΞ.exists_bits (.const 1)
  obtain ⟨G, hG, eq⟩ := exists_total (e := ext (withInput e') fun _ => List F2)
    (show PTime _ fun p => g p.1 (d p.1 fun j => p.2.getD j 0) by ptime)
  refine eventually_findable.2 fun F => ?_
  obtain ⟨B, hB, le⟩ := F.exists_bound (hN.add hr.pbound)
  -- The new algorithm runs F, and then the experiment.
  have := F.coins
  have := F.time
  let F' : Finder := ⟨fun i => F.Ω i × V (B i), fun i ω => G (enc ((i, F.out i ω.1), List.ofFn ω.2)), by ptime,
    hG.call (show PTime _ fun p : Σ i, F.Ω i × V (B i) => ((p.1, F.out p.1 p.2.1), List.ofFn p.2.2) by ptime)⟩
  refine (eventually_findable.1 h F').of_le_mul (hB.pbound.mul (.const 2)) fun i => ?_
  rw [show (unif (F'.Ω i)).pr _ = _ from pr_unif_prod _, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ω => ?_
  split_ifs with bad
  swap
  · exact mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg ..)
  obtain ⟨a, rfl, found, often⟩ := bad
  have small := le a ω found
  have long : r a ≤ B (input a) := by omega
  have half := share a (fun ξ => if Violates e P (input a) (g a ξ) then 1 else 0) fun _ => by split_ifs <;> norm_num
  rw [← Law.pr_eq, ← Law.pr_eq (E := fun y => Violates e P (input a) (g a (d a y))),
    ← law_restrict (Fin.castLE_injective long), pr_law] at half
  have same (y : V (B (input a))) : F'.out (input a) (ω, y) = g a (d a fun j => y (j.castLE long)) := by
    refine (congrArg (fun x => G (enc ((input a, x), List.ofFn y))) found.symm).trans ((eq ⟨a, List.ofFn y⟩).trans ?_)
    exact congrArg (fun y => g a (d a y)) (funext fun j => by simp [j.2.trans_le long, Fin.castLE])
  simp only [same]
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show N a ≤ B (input a) by omega))
    ((unif (Ξ a)).pr_nonneg fun ξ => Violates e P (input a) (g a ξ))
  have := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (B (input a)))
  norm_num at this ⊢
  linarith [not_le.1 often]

/-- Advice that is drawn with noticeable probability is findable. Nobody has to recognize it. -/
theorem eventually_of_often (h : ∀ᶠ a in findable e, P a) {Ξ : α' → Type} [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)]
    [∀ a, Nonempty (Ξ a)] (hΞ : Coins (withInput e') Ξ) (g : ∀ a, Ξ a → Unif.Tree)
    (hg : PTime (ext (withInput e') Ξ) fun p => g p.1 p.2) {N : α' → ℕ} (hN : PBound (withInput e') N) {Q : α' → Prop}
    (often : ∀ a, ¬Q a → 1 ≤ N a * (unif (Ξ a)).pr fun ξ => Violates e P (input a) (g a ξ)) :
    ∀ᶠ a in findable e', Q a :=
  (rarely_drawn h hΞ g hg (hN.add hN)).mono fun a le => by
    by_contra bad
    have := often a bad
    rw [Nat.cast_add] at le
    linarith

/-- Advice that is computed is findable. -/
theorem eventually_computed (h : ∀ᶠ a in findable e, P a) (φ : α' → α) (hφ : PTree (withInput e') fun a => e (φ a))
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : ∀ᶠ a in findable e', P (φ a) := by
  classical
  refine eventually_of_often h (.const Unit) (fun a _ => e (φ a)) (hφ.pull _ ptree_ext) (.const 1) fun a bad => ?_
  simp [Law.pr_eq, show Violates e P (input a) (e (φ a)) from ⟨_, same a, rfl, bad⟩]

theorem eventually_pull (h : ∀ᶠ a in findable e, P a) (φ : α' → α) (hφ : PTree e' fun a => e (φ a) := by ptree)
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : ∀ᶠ a in findable e', P (φ a) :=
  eventually_computed h φ (hφ.pull id ptree_withInput) same

/-- Advice from a list of polynomial length is findable, because it can be guessed. -/
theorem eventually_listed {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {P : (Σ a, ι a) → Prop}
    (h : ∀ᶠ p in findable (ext e ι), P p) (hι : Listed (withInput e) ι) : ∀ᶠ a in findable e, ∀ i, P ⟨a, i⟩ := by
  have code : PTime (withInput e) e := ptree_withInput
  refine eventually_of_often h (Ξ := fun a => Option (ι a)) (.of_listed hι.option)
    (fun a o => .node (e a) (enc o).fst) (ptime_node code.weaken (PTree.fst PTime.var)) hι.option.pbound_card
    fun a bad => ?_
  obtain ⟨i, bad⟩ := not_forall.1 bad
  have := Fintype.ofFinite (ι a)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Law.pr_mono _ (E := (· = some i)) fun o eq => ⟨⟨a, i⟩, rfl, eq ▸ rfl, bad⟩) (Nat.cast_nonneg _))
  rw [pr_unif_eq, Nat.card_eq_fintype_card, mul_one_div, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end NoAdvice
