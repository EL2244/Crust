import FoldTower.JohnsonCount
import FoldTower.LocatorDegreeRows
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests.Code
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F] (c : Code B F) {h τ a : ℕ}

theorem unique_decoding_line (h2 : c.n + c.k ≤ 2 * a) (ha : a ≤ c.n) (U : c.Oracle (h + 1)) {Y : Finset F}
    (hY : GG c.n c.k a < #Y) (hg : ∀ y ∈ Y, ∃ g, a ≤ #(c.fit g (c.foldO y U))) :
    ∃ l, ∀ y g, a ≤ #(c.fit g (c.foldO y U)) → g = fold c.lag y l := by
  obtain ⟨e, t, θ, s, o⟩ := UniqueDecodeCount.udOK_closed c.two c.lt h2 ha
  let ι := c.Dom.equivFin.symm
  have dg : ∀ g : c.Row, UniqueDecodeCount.Deg (c.k - 1) fun x => (c.poly g).eval x := fun g => ⟨_, by
    rcases (deg_lt_iff _ _).1 (c.poly_deg g) with e | e
    · simp [e]
    · omega, fun _ => rfl⟩
  have ag : ∀ y g b, a ≤ #(c.fit g (c.foldO y U)) → a ≤ #{i | (c.poly (g b)).eval (algebraMap B F (ι i)) =
      lo (U (ι i)) b + y * slope c.lag (U (ι i)) b} := fun y g b hh =>
    hh.trans (card_le_card_of_injOn ι.symm (fun x hx => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
      exact congrFun (c.mem_fit.1 hx) b) ι.symm.injective.injOn)
  choose! G hG using hg
  choose Q R hQ using fun b => UniqueDecodeCount.ud_row o (x := fun i => algebraMap B F (ι i))
    ((algebraMap B F).injective.comp (Subtype.val_injective.comp ι.injective)) Y hY
    (fun y x => (c.poly (G y b)).eval x) fun y hy => ⟨dg _, ag y _ b (hG y hy)⟩
  obtain ⟨l, hl⟩ := c.line_of_set (I := univ) (fun x => line c.lag (fun b => Q b (algebraMap B F x))
    fun b => R b (algebraMap B F x)) (by rw [card_univ, Fintype.card_coe]; exact c.lt.le)
  refine ⟨l, fun y g hh => hl y g fun x _ => c.mem_fit.2 ?_⟩
  rw [foldO, fold_line]
  exact funext fun b => hQ b y _ (dg (g b)) (ag y g b hh) _

theorem unique_decoding_lined (h2 : c.n + c.k ≤ 2 * a) (ha : a ≤ c.n) (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)) :
    c.Lined a 0 (GG c.n c.k a) U z ∨ c.Lined a 1 0 U z := by
  rcases le_or_gt #{y | ∃ g, a ≤ #(c.fit g (c.foldO y U))} (GG c.n c.k a) with H | H
  · exact .inl fun v s => ⟨∅, _, le_rfl, H, fun y hy g hg => absurd (mem_filter.2 ⟨mem_univ _, g, hg.1⟩) hy⟩
  · obtain ⟨l, hl⟩ := c.unique_decoding_line h2 ha U H fun y hy => (mem_filter.1 hy).2
    exact .inr fun v s => ⟨{l}, ∅, by simp, le_rfl, fun y _ g hg => ⟨l, mem_singleton_self _, hl y g hg.1⟩⟩

theorem allLined_unique (h2 : c.n + c.k ≤ 2 * a) (ha : a ≤ c.n) (U : c.Oracle h) (z : c.Pts τ h) :
    c.AllLined a (fun lam D => lam = 0 ∧ D = GG c.n c.k a ∨ lam = 1 ∧ D = 0) 0 U z :=
  c.allLined_of (fun _ U z => (c.unique_decoding_lined h2 ha U z).elim (fun H => ⟨_, _, .inl ⟨rfl, rfl⟩, H⟩)
    fun H => ⟨_, _, .inr ⟨rfl, rfl⟩, H⟩) U z
end FoldTowerTests.Code
