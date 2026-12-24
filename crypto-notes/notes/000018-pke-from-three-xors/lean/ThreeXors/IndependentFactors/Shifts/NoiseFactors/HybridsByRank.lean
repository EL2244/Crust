import ThreeXors.Background.Probability.GroupedUniformSums
import ThreeXors.IndependentFactors.CopyAndOpen.AffineMapsAndPosts

/-! # Hybrids in the order of ranks

The general part of the proof of Theorem 25.18. Each key has a rank and a bundle of tables. If every bundle depends only
on its own key and on keys of larger rank, and looks uniform when those are fixed, then all bundles together look
uniform (`indist_unifIn_order`). Sums of their tables then look uniform in the sums of the spaces
(`indist_unifIn_sums`). Both lemmas allow for a string that is not uniform, which will hold the selected sides of the
sharing. -/

open scoped Classical

section
noncomputable section

namespace Pke.IndependentFactors.Shift

variable {B : Type} [Fintype B] [DecidableEq B] {Out J : B → Type} [∀ b, Bits (Out b)] [∀ b, Finite (J b)]
  [∀ b, Nonempty (J b)] {s : ℕ} {ε : ℝ}

/-- The hybrid argument by ranks. Suppose that each output depends only on its own key and on keys of larger rank, and
is indistinguishable from `I b` when the other keys are fixed. Then the outputs together are indistinguishable from
independent samples of the `I b`. -/
theorem indist_blocks {Key : B → Type} [∀ b, Finite (Key b)] [∀ b, Nonempty (Key b)] (rk : B → ℕ)
    (out : ∀ b, (∀ b, Key b) → Out b) (I : ∀ b, J b → Out b)
    (dep : ∀ b k k', k b = k' b → (∀ b', rk b < rk b' → k b' = k' b') → out b k = out b k')
    (hide : ∀ b k, (law fun a => out b (Function.update k b a)) ≈[s, ε] law (I b)) :
    (law fun k b => out b k) ≈[s, Fintype.card B * ε] law fun (j : ∀ b, J b) b => I b (j b) := by
  have bound (b) : rk b ≤ Finset.univ.sup rk := Finset.le_sup (Finset.mem_univ b)
  simpa using Indist.triangular (fun b => Finset.univ.sup rk - rk b) (P := fun k b => out b k) (e := fun _ => ε)
    (fun b k k' own later => dep b k k' own fun b' lt => later b' (by have := bound b'; omega)) hide

end Pke.IndependentFactors.Shift
end
end

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X K Ξ B : Type} [Fintype X] [Finite K] [Nonempty K] [Finite Ξ] [Nonempty Ξ] [Bits B] {s s' : ℕ} {ε : ℝ}

/-- The same for bundles `f k t` of tables that look uniform, one for each key `t`, and one further key in `Ω` of rank
`rk₀`. The bundle `g k` of that key looks like uniform tables together with an independent string `U ξ`. -/
theorem indist_unifIn_order {Ω L ι : Type} [Finite Ω] [Nonempty Ω] [Finite L] [Fintype ι] {C N : ι → Type}
    [∀ t, Finite (C t)] [∀ t, Nonempty (C t)] [∀ t, Finite (N t)] (e : K ≃ Ω × ∀ t, C t) (rk : ι → ℕ) (rk₀ : ℕ)
    {V : (Σ t, N t) ⊕ L → Keys.Sub X} {f : K → ∀ t, C t → N t → Table X} {g : K → Ω → (L → Table X) × B} {U : Ξ → B}
    (dep : ∀ t k k', (rk t < rk₀ → (e k).1 = (e k').1) → (∀ j, rk t < rk j → (e k).2 j = (e k').2 j) → f k t = f k' t)
    (dep₀ : ∀ k k', (∀ j, rk₀ < rk j → (e k).2 j = (e k').2 j) → g k = g k')
    (hf : ∀ k t, law (f k t) ≈[s, ε] unifIn fun i => V (.inl ⟨t, i⟩))
    (hg : ∀ k, law (g k) ≈[s, ε] law fun p : (∀ l, V (.inr l)) × Ξ => (fun l => (p.1 l : Table X), U p.2)) :
    (law fun k => ((g k (e k).1).2, Sum.elim (fun x : Σ t, N t => f k x.1 ((e k).2 x.1) x.2) (g k (e k).1).1))
      ≈[s, (Fintype.card ι + 1) * ε] law fun p : Ξ × ∀ x, V x => (U p.1, fun x => (p.2 x : Table X)) := by
  -- put all keys and bundles into one family, with the index `none` for the further key
  let Key (o : Option ι) : Type := o.elim Ω C
  let J (o : Option ι) : Type := o.elim ((∀ l, V (.inr l)) × Ξ) fun t => ∀ i, V (.inl ⟨t, i⟩)
  let Out (o : Option ι) : Type := o.elim ((L → Table X) × B) fun t => N t → Table X
  have : ∀ o, Finite (Key o) := Option.rec ‹_› ‹_›
  have : ∀ o, Nonempty (Key o) := Option.rec ‹_› ‹_›
  have : ∀ o, Finite (J o) := Option.rec (inferInstanceAs (Finite (_ × _))) fun _ => inferInstanceAs (Finite (∀ _, _))
  have : ∀ o, Nonempty (J o) :=
    Option.rec (inferInstanceAs (Nonempty (_ × _))) fun _ => inferInstanceAs (Nonempty (∀ _, _))
  let : ∀ o, Bits (Out o) :=
    Option.rec (inferInstance : Bits ((L → Table X) × B)) fun t => (inferInstance : Bits (N t → Table X))
  let key : (∀ o, Key o) ≃ K := Equiv.piOptionEquivProd.trans e.symm
  have coins (κ) : e (key κ) = (κ none, fun t => κ (some t)) := e.apply_symm_apply _
  let F (κ : ∀ o, Key o) : ∀ o, Key o → Out o := Option.rec (g (key κ)) (f (key κ))
  let I : ∀ o, J o → Out o :=
    Option.rec (fun p => (fun l => (p.1 l : Table X), U p.2)) fun _ u i => (u i : Table X)
  -- each bundle depends only on its own key and on later ones, so the hybrid argument applies
  have same (o κ κ') (h : ∀ o', o.elim rk₀ rk < o'.elim rk₀ rk → κ o' = κ' o') : F κ o = F κ' o := by
    cases o
    · exact dep₀ _ _ fun j => by rw [coins, coins]; exact h (some j)
    · exact dep _ _ _ (by rw [coins, coins]; exact h none) fun j => by rw [coins, coins]; exact h (some j)
  have main := Shift.indist_blocks (s := s) (ε := ε) (·.elim rk₀ rk) (fun o κ => F κ o (κ o)) I
    (fun o κ κ' own later => by rw [own, same o κ κ' later]) fun o κ => by
      have fixed (c) : F (Function.update κ o c) o = F κ o :=
        same o _ _ fun o' h => Function.update_of_ne (by rintro rfl; exact h.false) ..
      simp only [fixed, Function.update_self]
      cases o
      exacts [hg _, hf _ _]
  -- separate the string from the tables again, in the real and in the ideal experiment
  have split := main.map_proj (f := fun w => (((w none).2 : B),
      Sum.elim (fun x : Σ t, N t => (w (some x.1) x.2 : Table X)) (w none).1))
    (.prodMk (IsProj.apply (δ := Out) none).snd (.sumElim
      (.pi fun x => (IsProj.apply x.2).comp (.apply (δ := Out) (some x.1))) (IsProj.apply (δ := Out) none).fst))
  let ideal : (∀ o, J o) ≃ Ξ × ∀ x, V x :=
    { toFun j := ((j none).2, Sum.rec (fun x => j (some x.1) x.2) (j none).1)
      invFun p := Option.rec (fun l => p.2 (.inr l), p.1) fun t i => p.2 (.inl ⟨t, i⟩)
      left_inv j := funext (Option.rec rfl fun _ => rfl)
      right_inv p := Prod.ext rfl (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) }
  rw [Fintype.card_option, Nat.cast_succ] at split
  rw [← law_equiv key, ← law_equiv ideal]
  simp only [coins]
  refine (split.trans (.of_eq (law_congr fun j => ?_))).mono le_rfl (add_zero _).le
  exact Prod.ext rfl (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

/-- Suppose that the tables `f` look uniform and independent of the string `b`. Add to each a part of `b` that lies in
its space, and sum over each class, leaving out the tables that have no class. The sums look uniform in the sums of the
spaces. -/
theorem indist_unifIn_sums {A O : Type} [Fintype A] [Fintype O] [DecidableEq O] (cls : A → Option O)
    {V : A → Keys.Sub X} {S : O → Keys.Sub X} (hS : ∀ o, S o = ⨆ (a) (_ : cls a = some o), V a) {b : K → B}
    {f : K → A → Table X} {U : Ξ → B}
    (h : (law fun k => (b k, f k)) ≈[s, ε] law fun p : Ξ × ∀ a, V a => (U p.1, fun a => (p.2 a : Table X)))
    {part : B → A → Table X} (proj : IsProj part) (mem : ∀ ξ a, part (U ξ) a ∈ V a)
    (size : s' + 2 * Fintype.card A * 2 ^ Fintype.card X ≤ s) :
    (law fun k o => ∑ a with cls a = some o, (f k a + part (b k) a)) ≈[s', ε] unifIn S := by
  -- forming the sums costs two additions of tables for each summand
  have circ : HasCirc (fun (y : B × (A → Table X)) o => ∑ a with cls a = some o, (y.2 a + part y.1 a))
      (2 * Fintype.card A * 2 ^ Fintype.card X) := by
    refine (HasCirc.pi fun o => .sum _ fun a _ => .add (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop))
      (IsProj.hasCirc ((IsProj.apply a).comp (proj.comp IsProj.id.fst)))).mono ?_
    have fibers := Finset.card_eq_sum_card_fiberwise (f := cls) (s := .univ) fun _ _ => Finset.mem_univ _
    rw [Fintype.sum_option, Finset.card_univ] at fibers
    rw [← Finset.sum_mul, fibers]
    simp only [len_fun, len_F2, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.zero_le (Finset.card {a | cls a = none} * 2 ^ Fintype.card X)]
  -- in the ideal experiment fix the string: its parts only shift uniform tables within their spaces
  refine ((h.map circ size).trans (.of_eq (law_prod_const fun ξ => ?_))).mono le_rfl (add_zero _).le
  have := Shift.law_sums V cls hS (c := fun o => ∑ a with cls a = some o, part (U ξ) a) fun o =>
    hS o ▸ sum_mem fun a ha =>
      Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ha).2 (mem ξ a))
  simpa only [← Finset.sum_add_distrib] using this

end Pke.IndependentFactors
