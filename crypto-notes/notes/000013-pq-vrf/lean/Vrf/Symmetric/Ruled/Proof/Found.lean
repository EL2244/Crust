import Vrf.Symmetric.AnyKey.Proof.Effort
import Vrf.Select.Main
import Vrf.Math.Counted
import Common.Ladder.Proof.Law
import Vrf.Vole.Proof.Stall
import Vrf.Vole.Quantum.Proof.Trace
/-! # A rare event in a cell of a random oracle is hard to find -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Fintype
open Common hiding beside right
open Quantum (Tabled)
open scoped ENNReal
variable {Z G J H α : Type} {V : Z → Type} {RG : G → Type} {RJ : J → Type} {ν : (z : Z) → PMF (V z)}

/-- The test bad h reads the points that h owns, and passes with chance at most ε. -/
structure Rare (ν : (z : Z) → PMF (V z)) (own : Z → Option H) (bad : H → Prog Z V Prop) (ε : ℝ) : Prop where
  (fin : ∀ h, Finite {z // own z = some h}) (loc : ∀ h, (bad h).Calls (fun z => own z ≠ some h) 0) (plain : ∀ h, NoDraw (bad h))
  (pos : 0 ≤ ε) (rare : ∀ h, odds ν (bad h) (fun _ => none) ≤ .ofReal ε)
namespace Rare
variable {own : Z → Option H} {bad : H → Prog Z V Prop} {ε : ℝ} (r : Rare ν own bad ε)
include r
theorem all [Fintype H] (p : Prog Z V H) : (Env.random ν).Pr (p >>= bad) ≤ card H * ε := by
  refine Env.pr_le_ofReal _ (mul_nonneg (Nat.cast_nonneg _) r.pos) ?_
  rw [Env.law_true]
  refine (mean_pure ..).le.trans ?_
  refine le_trans (le_of_eq ?_) ((odds_after_all ν p id fun _ => none).trans ((Finset.sum_le_card_nsmul _ _ _ fun h _ => r.rare h).trans_eq ?_))
  · exact mean_lawWith_seq ..
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), nsmul_eq_mul, Finset.card_univ, ENNReal.ofReal_natCast]
theorem found [∀ z, Fintype (V z)] {p : Prog Z V H} {q d h} (c : Counted Qrom.all (fun z => (own z).isSome) 1 q d h p) :
    (Env.random ν).Pr (p >>= bad) ≤ Core.work q d (h + 1) * ε := by
  let C : Select.Chain V (H ⊕ Z) (J := 0) fun _ => Unit :=
    ⟨fun z => (own z).elim (.inr z) .inl, nofun, nofun, nofun, nofun, fun g _ k => ∃ h, k = .inl h ∧ val g (bad h)⟩
  have cell (z h) : C.cell z = .inl h ↔ own z = some h := by simp only [C]; cases own z <;> simp
  have fin (k) : Finite (C.Cell k) := by
    rcases k with h | z
    · have := r.fin h; exact .of_injective (fun z : C.Cell _ => (⟨z.1, (cell ..).1 z.2⟩ : {z // own z = some h})) fun _ _ e =>
        Subtype.ext (congrArg (·.1) e)
    · refine .of_injective (fun _ => ()) fun a b _ => Subtype.ext ?_
      have one (a : C.Cell (.inr z)) : a.1 = z := by have := a.2; simp only [C] at this; revert this; cases own a.1 <;> simp
      rw [one a, one b]
  let _ (k) : Fintype (C.Cell k) := .ofFinite _
  have ok : C.Ok ν Sum.isLeft ε := ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun _ _ _ ⟨_, e, _⟩ => ⟨e ▸ rfl, nofun⟩, fun g _ k => by
    rcases k with h | z
    · refine le_trans (le_of_eq ?_) (r.rare h)
      have := Math.Counted.lazy_finite (C.cell · = .inl h) ν g (bad h) (by simpa only [cell] using r.loc h) (fun _ => none) ind
      refine .trans ?_ (this.symm.trans ?_)
      · refine mean_congr _ fun w _ => ?_
        rw [fixed_eq_val _ (r.plain h), mean_pure]
        exact ind_congr ⟨fun ⟨_, e, u⟩ => by cases e; convert u using 2; rw [Select.Chain.put, Option.getD_none]; congr, fun u => ⟨h, rfl, by convert u using 2; rw [Select.Chain.put, Option.getD_none]; congr⟩⟩
      · rw [← Ladder.law_random, Env.mean_law]; exact mean_pure ..
    · exact mean_le _ fun _ _ => (ind_neg fun ⟨_, e, _⟩ => by cases e).le.trans zero_le⟩
  have := Select.digestsAfter.1 Z Empty _ H Prop V (fun _ => Unit) 0 _ C ν (table (.pure ()) fun _ _ => ()) Qrom.all Sum.isLeft (left p)
    (fun h => left (bad h)) (·.2) (fun h => (nofun, .inl h)) q d h ∅ (fun _ => False) ε 1 0 r.pos one_pos le_rfl (by simp) nofun ok
    (fun _ _ => nofun) (Proof.whole_tabled (Proof.whole_table ..) _) ?_ ?_
  · refine Env.pr_le_ofReal _ (mul_nonneg (sq_nonneg _) r.pos) (le_trans (le_of_eq ?_) (this.trans_eq (congrArg _ ?_)))
    · rw [Select.passes, ← Proof.law_left _ (table (.pure ()) fun (_ : Unit) (_ : Empty) => ())]
      simp only [Select.checked, left, via_bind, _root_.map_bind, Functor.map_map, id_map']
    · simp [Select.chainBound, Real.sq_sqrt r.pos]
  · have := c.via (a' := Sum.elim Qrom.all Qrom.all) (o' := Sum.elim (Sum.isLeft ∘ C.cell) fun _ : Empty => false) (k := 1)
      (f := fun z => call (R := Two V fun _ => Unit) (.inl z)) fun z => ⟨rfl, by simp only [C, Sum.elim_inl, Function.comp]; cases own z <;> simp, fun _ => trivial⟩
    rwa [one_mul, one_mul] at this
  · intro g _ y hy t
    simp only [Select.checked, left, ← via_map] at hy
    erw [law_then _ g _ fun h => noDraw_map (h, ·) (r.plain h)] at hy
    obtain ⟨h, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [val_map] at t ⊢
    exact .inr ⟨nofun, h, rfl, t⟩
end Rare

/-- The tables γ and η answer all calls but those of Z. -/
def fill (γ : (c : G) → RG c) (η : (j : J) → RJ j) : (x : (G ⊕ Z) ⊕ J) → Prog Z V (Two (Two RG V) RJ x)
  | .inl (.inl c) => pure (γ c) | .inl (.inr z) => call z | .inr j => pure (η j)
theorem fill_le {E : Env G RG} (hE : Tabled E all) (ρ : (j : J) → PMF (RJ j)) {p : Prog _ (Two (Two RG V) RJ) Prop} {c : ℝ}
    (h : ∀ γ η, (Env.random ν).Pr (p.via (fill γ η)) ≤ c) : (beside (beside E (.random ν)) (.random ρ)).Pr p ≤ c := by
  refine ((Via.swap.onLeft _).trans Via.assoc).le (Normal.tabled_beside hE ρ) fun g => le_of_eq_of_le ?_ (h (fun c => g (.inl c)) fun j => g (.inr j))
  refine congrArg (fun f => (Env.random ν).Pr (p.via f)) (funext ?_)
  rintro ((c | z) | j) <;> simp only [down, Proof.onLeft, Proof.swap, left, via_call, Via.assocMap, Math.fill, fill]
/-- A first step with no call is a draw. -/
theorem pr_free {E : Env Z V} {p : Prog Z V α} (u : Law.Calls all p 0) {f : α → Prog Z V Prop} {c : ℝ} (h : ∀ a, E.Pr (f a) ≤ c) :
    E.Pr (p >>= f) ≤ c := by
  have c0 : 0 ≤ c := by
    induction p with
    | ret a => exact (Env.pr_nonneg ..).trans (h a)
    | draw d k ih => exact ih _ (u _ d.support_nonempty.some_mem)
    | ask x k => cases u.1
  refine Env.pr_le_ofReal _ c0 ?_
  induction p with
  | ret a => exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) c0).2 (h a)
  | draw d k ih =>
    have := fun b hb => ih b (u b hb)
    simp only [Env.law_true] at this ⊢
    exact ((mean_congr _ fun _ _ => mean_bind ..).trans (mean_comm ..)).le.trans (mean_le _ this)
  | ask x k => cases u.1
end Vrf.Symmetric
