import VrfRefine.AsconRing.Proof.GamesFits
import Vrf.Math.Tables
/-! # The games under any key, at fixed tables -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Core Function
open Vrf.Math hiding val
open Vrf.Vole (val fixed_eq_val)
variable {P Q α β : Type} {R : Q → Type} {O : P → Type} {t : (y : P) → O y} {g : (z : Q) → R z}
theorem pr_after {p : Prog P O α} {p' : Prog Q R α} (e : fixed t p = fixed g p') (f : α → β) {k : α → Prog P O Prop} {k' : β → Prog Q R Prop}
    (h : ∀ a ∈ (fixed t p).support, fixed t (k a) True ≤ fixed g (k' (f a)) True) :
    (Env.fixed t).Pr (p >>= k) ≤ (Env.fixed g).Pr ((f <$> p') >>= k') := by
  rw [fixed_pr, fixed_pr, fixed_seq, fixed_seq, fixed_map, ← e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [← mean_ind_true, mean_bind, mean_map] at h ⊢
  exact mean_mono _ h
theorem pure_le {a b : Prop} (h : a → b) : PMF.pure a True ≤ PMF.pure b True := by
  simp only [← mean_ind_true, mean_pure]; exact ind_mono h
namespace Wire
variable {M : Ring Q R} {w : Wire M} {c : w.Code} (hw : w.Exact) (h : w.Fits c g)
/-- The model's verdict. -/
def verdict (g : (z : Q) → R z) (d : M.Claim) : Option M.Out := val g (M.check d)
include hw
theorem fixed_check (d : M.Claim) : fixed g (M.check d) = .pure (verdict g d) := fixed_eq_val g (hw.verify ..)
omit hw in
theorem fixed_code (d : w.Claim) : fixed t ((c.ring O).check d) = .pure (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2) := rfl
include h
omit hw in
theorem code_eq {d : w.Claim} (n : c.verify d.1 d.2.1 d.2.2.1 d.2.2.2 ≠ none) :
    c.verify d.1 d.2.1 d.2.2.1 d.2.2.2 = verdict g (w.claim d) := h.sound _ _ _ _ n
theorem wrong_le {T : Truth Q R M.PK M.In M.Out} {T' : Truth P O w.PK w.In M.Out}
    (hT : ∀ k x, val t (T'.at' k x) = val g (T.at' (w.pk k) (w.inp x))) {A A'} (e : fixed t (A ()) = fixed g (A' ())) :
    (c.ring O).wrong (.fixed t) T' A ≤ M.wrong (.fixed g) T (w.claims A') := by
  refine pr_after e _ fun l _ => ?_
  rw [fixed_anyOf t _ (fun d : w.Claim => let v := c.verify d.1 d.2.1 d.2.2.1 d.2.2.2
      v ≠ none ∧ ¬ ∃ k ∈ d.1, v = val t (T'.at' k d.2.1)) _ fun d _ => by
      rw [fixed_seq, fixed_code, PMF.pure_bind, fixed_seq, fixed_anyOf t _ _ _ fun k _ => by
        rw [fixed_map, fixed_eq_val t (T'.plain ..), PMF.pure_map], PMF.pure_bind]; rfl,
    fixed_anyOf g _ (fun d : M.Claim => verdict g d ≠ none ∧ ¬ ∃ k ∈ d.1, verdict g d = val g (T.at' k d.2.1)) _ fun d _ => by
      rw [fixed_seq, fixed_check hw, PMF.pure_bind, fixed_seq, fixed_anyOf g _ _ _ fun k _ => by
        rw [fixed_map, fixed_eq_val g (T.plain ..), PMF.pure_map], PMF.pure_bind]; rfl]
  refine pure_le fun ⟨d, m, n, u⟩ => ⟨_, List.mem_map_of_mem m, code_eq h n ▸ n, fun ⟨k, hk, v⟩ => ?_⟩
  obtain ⟨k', j, rfl⟩ := List.mem_map.1 hk
  exact u ⟨k', j, (code_eq h n).trans (v.trans (hT ..).symm)⟩
theorem exceeds_le {A A'} (e : fixed t (A ()) = fixed g (A' ())) :
    (c.ring O).exceeds (.fixed t) A ≤ M.exceeds (.fixed g) (w.claims A') := by
  refine pr_after e _ fun l _ => ?_
  rw [fixed_seq, fixed_seq, fixed_mapM t _ _ _ fun d _ => fixed_code d, fixed_mapM g _ _ _ fun d _ => fixed_check hw d,
    PMF.pure_bind, PMF.pure_bind]
  refine pure_le fun ⟨⟨x, hx⟩, lt⟩ => ⟨⟨w.inp x, fun d m => ?_⟩, lt_of_le_of_lt ?_ (lt.trans_le (Finset.card_le_card fun y hy => ?_))⟩
  · obtain ⟨d, j, rfl⟩ := List.mem_map.1 m
    exact congrArg w.inp (hx d j)
  · refine le_trans (Finset.card_le_card fun k hk => ?_) (Finset.card_image_le (f := w.pk))
    obtain ⟨_, m, h₁⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hk)
    obtain ⟨d, j, rfl⟩ := List.mem_map.1 m
    obtain ⟨k', h₂, rfl⟩ := List.mem_map.1 h₁
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨d, j, h₂⟩))
  · obtain ⟨v, m, hv⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hy)
    obtain ⟨d, j, rfl⟩ := List.mem_map.1 m
    exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem j),
      (code_eq h (by rw [show c.verify .. = some y from hv]; nofun)).symm.trans hv⟩)
theorem hits_le (T : M.In → Set M.Out) {A : Unit → Prog P O w.Claim} {A' : Unit → Prog Q R w.Claim} (e : fixed t (A ()) = fixed g (A' ())) :
    (c.ring O).hits (.fixed t) (T ∘ w.inp) A ≤ M.hits (.fixed g) T fun _ => w.claim <$> A' () := by
  refine pr_after e _ fun d _ => ?_
  rw [fixed_seq, fixed_seq, fixed_code, fixed_check hw, PMF.pure_bind, PMF.pure_bind]
  exact pure_le fun ⟨y, hy, m⟩ => ⟨y, (code_eq h (by rw [show c.verify .. = some y from hy]; nofun)).symm.trans hy, m⟩
end Wire
end VrfRefine.AsconRing
