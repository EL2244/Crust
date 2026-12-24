import PayingToy.SealCompleteness
import PayingToy.SealBoundedColumns
/-! The block prover as a program: lists whose constraints are met get a block proof that the verifier accepts, except with probability 2^-10, within a budget of 2^100 queries. -/
open Finset Module Classical
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger Seal BlockRowFolds PolyMultLevels
theorem GroupPlan.bits_le {K N It Ty : Type} [Field K] [Fintype K] [Algebra F2 K] [Fintype N] [Inhabited It] {pr : Ty → Prg K N It} {x}
    (O : GroupPlan.Ord pr x) : ∀ d, ∀ i ∈ GroupPlan.bits O d, i ≤ 7
  | 0 => nofun
  | d + 1 => by
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun i m => ?_, fun i m => ?_⟩, bits_le O d⟩
    · obtain ⟨u, -, m⟩ := List.mem_flatMap.1 m
      split_ifs at m; exacts [(List.eq_of_mem_replicate m).trans_le (by decide), nomatch m]
    · split_ifs at m
      · exact (List.mem_append.1 m).elim (fun m => (List.eq_of_mem_replicate m).le) fun m => (List.mem_singleton.1 m).trans_le (by decide)
      · exact nomatch m
/-- Programs without products add no round. -/
theorem GroupPlan.bits_nil {K N It Ty : Type} [Field K] [Fintype K] [Algebra F2 K] [Fintype N] [Inhabited It] {pr : Ty → Prg K N It} {x}
    (O : GroupPlan.Ord pr x) (h : ∀ τ, IsEmpty (pr τ).Cv) : ∀ d, GroupPlan.bits O d = []
  | 0 => rfl
  | d + 1 => by
    rw [GroupPlan.bits, bits_nil O h d, if_neg fun ⟨z⟩ => (h _).false z.2.1, List.flatMap_eq_nil_iff.2 fun u _ => if_neg fun ⟨z⟩ => (h _).false z.1]; rfl
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (G : Spec S) (n : ℕ)
noncomputable abbrev wide' := G.wide (Sq Θ.Sh (List (Θ.Wd d0)) Bk S.Link) n
theorem fmts' (x) : ∃ f : ((Θ.lists d0).on 0 x).Format (Option Θ.Sh × List (List (Θ.Wd d0))) (Θ.wide' d0 G n).A, Grinds (Θ.wide' d0 G n).μ _ f
    ((Θ.lists d0).bits x) ∧ ∀ b m : ℕ, (∀ i ∈ (Θ.lists d0).bits x, i ≤ b) → 2 ^ (b + 1) * m ≤ Fintype.card (Fin (n + 1)) →
      Fast m (Θ.wide' d0 G n).μ b _ f [] :=
  exists_fast (u := Prod.snd) (fun E => (Law.E_prod _ _ _).trans ((Law.E_const _ ((TapeTheorems.Law.uniform _).P E)).trans (by
    simp only [Law.P, Law.E, TapeTheorems.Law.uniform, Pr, ← mul_sum, sum_ind]; rw [one_div_mul_eq_div]))) _
    (((Function.Embedding.sigmaMk (β := fun x => Msgs ((Θ.lists d0).on 0 x)) x).trans .inr).trans .some) _ _
/-- Types.closer, with all messages of a round in one word. -/
noncomputable def closer' : Closer B K K' Yy J Z (Θ.wide' d0 G n) Bk :=
  { Θ with
    Lb := Θ.Sh, Wd := List (Θ.Wd d0), d0 := d0, tm := .c0, it := fun _ _ => Tm3.c0.inj, role := .inr
    fmt := (Prod.fst, fun x => (Θ.fmts' d0 G n x).choose), grinds := fun x => (Θ.fmts' d0 G n x).choose_spec.1 }
theorem bits_small (x : Θ.Sh) (few : (GroupPlan.bits (Θ.ord x.1.1) 5).length ≤ 2 ^ 20) :
    (∀ i ∈ (Θ.lists d0).bits x, i ≤ 32) ∧ ((Θ.lists d0).bits x).length ≤ 2 ^ 21 := by
  obtain ⟨-, a, b, c⟩ := ents_small _ (Θ.ent x).2
  have l : GroupPlan.lg (Θ.ent x).1.J ≤ 21 := (Nat.clog_le_iff_le_pow one_lt_two).2 (ents_hold _ (Θ.ent x).2).shape.1.2.2
  have d := GroupPlan.bits_le (Θ.ord x.1.1) 5
  have e : (Θ.lists d0).bits x = (Θ.ent x).1.lv0.gf :: ((10 :: (GroupPlan.bits (Θ.ord x.1.1) 5 ++ (List.replicate (GroupPlan.lg (Θ.ent x).1.J) 6 ++
    (List.replicate 8 (List.replicate (GroupPlan.lg (Θ.ent x).1.J) 6 ++ (List.replicate 9 6 ++ [5]))).flatten)) ++ List.replicate 7 5) ++
      Seal.bits (Θ.ent x).1.top (Θ.ent x).1.ins) := rfl
  rw [e]
  generalize GroupPlan.lg (Θ.ent x).1.J = l', GroupPlan.bits (Θ.ord x.1.1) 5 = bd, Seal.bits (Θ.ent x).1.top (Θ.ent x).1.ins = bs, (Θ.ent x).1.lv0.gf = g at *
  refine ⟨fun i m => ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.mem_flatten, List.mem_replicate, List.cons_append] at m
    rcases m with rfl | rfl | ((m | m | ⟨_, ⟨-, rfl⟩, m⟩) | m) | m
    · exact a
    · decide
    · exact (d i m).trans (by decide)
    · omega
    · simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at m; omega
    · omega
    · exact b i m
  · simp only [List.length_cons, List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_replicate,
      List.length_nil, smul_eq_mul]
    omega
theorem _root_.LoggedLedger.Lists.rnds {St : Type} [Fintype St] (Λ : Lists B K K' St J ℕ (List Bk) Z) (x) : Rnds (Λ.on 0 x) (Λ.bits x).length := by
  obtain ⟨ε, -, -, g⟩ := (Λ.built x).lst Λ.cards.1 Λ.cards.2 (Λ.hE x) Λ.es (Λ.T x) (Λ.hD x) (Λ.hb x) (Λ.loc x)
  exact Like.rnds (p := Λ.on ε x) ((built_like (Λ.built x) _ _ _ _ _ (.refl _)).bind fun _ => .refl _) _ (g.map _)
/-- One list: from some length of answers on. -/
theorem shut1 (hon : Θ.Honest') (x) (met : Θ.Met x) (few : (GroupPlan.bits (Θ.ord x.1.1) 5).length ≤ 2 ^ 20) : ∀ᶠ m : ℕ in .atTop,
    let c := Θ.closer' d0 G m; ∀ tr : (Θ.wide' d0 G m).W → Option (Θ.wide' d0 G m).A, (∀ l, tr (.other l) = none) →
    Wp.Reach (fun _ => (Θ.wide' d0 G m).μ) (fun w => ∃ l, w = .other l) tr (2 ^ 100) (1 / 2 ^ 10)
      fun tb => ∀ y z, Θ.At x y z → c.seals.V9 (tb ∘ c.call) y := by
  obtain ⟨n, h⟩ := (Θ.closes' d0 x hon met).fin.exists
  obtain ⟨b1, b2⟩ := Θ.bits_small d0 x few
  refine (Filter.eventually_ge_atTop (2 ^ (32 + 1) * n)).mono fun m le => ?_
  intro c tr fr
  have f := (Θ.fmts' d0 G m x).choose_spec.2 32 n b1 ((Nat.le_succ_of_le le).trans_eq (Fintype.card_fin _).symm)
  have r := (Θ.lists d0).rnds x
  obtain ⟨Tc, hc, tc⟩ : ∃ Tc, 2 ^ 32 * (1024 + 1) - 1 ≤ Tc ∧ Tc ≤ 2 ^ 43 := ⟨_, by norm_num, le_rfl⟩
  refine (Wp.Reach.rename (μ := fun _ => (Θ.wide' d0 G m).μ) (tr := tr) (T := fun _ => True) c.beside.inj
    (R := fun tb => ∀ y z, Θ.At x y z → c.seals.V9 tb y) (Wp.Reach.ask (.con x []) trivial (by positivity) fun tb a g e =>
    (Closes.reach (j := 31) (fun _ _ z => z.2) hc (it := c.it) (π0 := c.seals.π) (f0 := c.fmt) _ _ _ [] _ none _ _ _ _ _ tb h f r .nil .init
      (.sid (.c0 ⟨a, e, rfl⟩)) (fun i _ b st d k => (g.2 (.round i b st d k) nofun).trans (fr _))
      fun _ _ s q _ => ⟨fun _ _ _ _ t => ⟨x, q, t⟩, fun _ _ t => ⟨x, q, t⟩⟩).imp ?_)).mono (fun _ ⟨_, _, e⟩ => ⟨_, e⟩) ?_ ?_ fun _ _ => id
  · rintro t - ⟨o, rs, -, u, ⟨rfl, v⟩, -⟩ y z w
    exact ⟨(o, rs), u, v, z, w⟩
  · generalize ((Θ.lists d0).bits x).length = k at b2
    have : k * (Tc + 1 + 2 ^ (32 + 1 + 31)) ≤ 2 ^ 21 * 2 ^ 65 := Nat.mul_le_mul b2 (by omega)
    exact (Nat.succ_le_succ (Nat.add_le_add this tc)).trans (by norm_num)
  · have : (((Θ.lists d0).bits x).length : ℝ) ≤ 2 ^ 21 := by exact_mod_cast b2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
/-- **The closer**: one length of answers for finitely many lists. -/
theorem shut (hon : Θ.Honest') {X : Set Θ.Sh} (fin : X.Finite) (met : ∀ x ∈ X, Θ.Met x ∧ (GroupPlan.bits (Θ.ord x.1.1) 5).length ≤ 2 ^ 20) :
    ∃ m : ℕ, let c := Θ.closer' d0 G m; ∀ x ∈ X, ∀ tr : (Θ.wide' d0 G m).W → Option (Θ.wide' d0 G m).A, (∀ l, tr (.other l) = none) →
    Wp.Reach (fun _ => (Θ.wide' d0 G m).μ) (fun w => ∃ l, w = .other l) tr (2 ^ 100) (1 / 2 ^ 10)
      fun tb => ∀ y z, Θ.At x y z → c.seals.V9 (tb ∘ c.call) y :=
  ((Filter.eventually_all_finite fin).2 fun x m => Θ.shut1 d0 G hon x (met x m).1 (met x m).2).exists
end Types
end LoggedLedger
#print axioms LoggedLedger.Types.shut
#print axioms LoggedLedger.back_exists
