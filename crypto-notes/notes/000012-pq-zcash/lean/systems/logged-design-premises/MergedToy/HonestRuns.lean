import MergedToy.HonestRead
/-! Runs of honest provers: Read returns the word or 0, and if the values and openings read off are functions of the prefix,
the finders for digests and columns never win. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
theorem MeanU_zero {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (P : Space X I) {f : X → (I → List X) → ℝ} (f0 : ∀ ω tp, 0 ≤ f ω tp)
    (h : ∀ ω tp, P.μ.w ω ≠ 0 → (∀ x, ∀ e ∈ tp x, (P.dr x).w e ≠ 0) → f ω tp = 0) (c) : P.MeanU f ≤ c :=
  ((P.MeanU_le f0 (c := 0) fun n => (Law.E_mono' _ (g := fun _ => 0) fun ω w => (Law.E_mono' _ (g := fun _ => 0) fun v u => (h ω _ w fun x e m => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 m
    have : (Law.pi fun _ : Fin n => P.dr x).w (v x) ≠ 0 := prod_ne_zero_iff.1 u x (mem_univ _)
    exact fun z => this (prod_eq_zero (mem_univ j) z)).le).trans (Law.E_const _ _).le).trans (Law.E_const _ _).le).trans_eq
      ENNReal.ofReal_zero).trans zero_le
variable {S : Sys} {M : Main S}
theorem w_cond (s : M.Fork) (H : M.Run) : M.law.w H * ind (M.On s H) = M.reach s * (M.draw s).w H := by
  have := M.draw_cond s fun H' => ind (H' = H)
  simp only [Law.E, ← mul_assoc, ind, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this ⊢
  exact this
theorem table_mem {x : M.Site} {u p b} : ∀ {l : List M.X}, M.table x u p l = some b → ∃ ω ∈ l, ∃ a, M.prf x ω = some (a, b) ∧ p ∈ S.rpos a.rc
  | [], h => nomatch h
  | ω :: l, h => by
    rw [table] at h; split_ifs at h with hc
    · obtain ⟨a, b', h1, -⟩ := val_eq.mp hc.1
      obtain rfl : b' = b := by simpa [h1] using h
      exact ⟨ω, .head _, a, h1, (prf_eq.mp h1).1.pos ▸ hc.2⟩
    · exact (table_mem h).imp fun _ z => ⟨.tail _ z.1, z.2⟩
variable (M) (Wd : S.Ty → S.Hd → S.Sl → List S.Rec → S.Word)
/-- At each needed slot, Read returned the word Wd or 0. -/
def Sane (ω : M.X) : Prop := ∀ a ∈ M.Need ω.1, ¬ S.leaf a.rc.id →
  M.word ω a = Wd a.rc.id a.rc.hd a.c a.R ∨ M.word ω a = S.emb a.rc.id a.rc.hd a.c 0
variable {M Wd} (ok : S.OK) (sh : ∀ id hd c R, S.emb id hd c (S.mat id hd c (Wd id hd c R)) = Wd id hd c R)
  (ev : ∀ H, ∀ a ∈ M.Need H, ¬ S.leaf a.rc.id → evOf a = S.eval a.rc.id a.rc.hd a.c (Wd a.rc.id a.rc.hd a.c a.R) (a.rc.st (S.io a.rc.id)).ρ)
include ok sh ev
theorem sane {ω : M.X} (w : M.law.w ω.1 ≠ 0) (k : (M.ker ω.1).w ω.2 ≠ 0) : Sane M Wd ω := fun a ha nl => by
  obtain ⟨x, at', hi, -⟩ := ex_site ha (ok.io a.rc.id).le
  have r : (M.read x ω.1).1.w (ω.2 x) ≠ 0 := prod_ne_zero_iff.1 k x (mem_univ _)
  have o := occ_eq.2 at'
  rw [at'.read (by simp [o]), readK, if_pos ⟨nl, hi⟩] at r
  obtain ⟨u, -, r⟩ := exists_ne_zero_of_sum_ne_zero r
  rw [word, site_eq.2 ⟨at', hi⟩, Option.elim_some, at'.2.2.1]
  obtain ⟨e, r⟩ := ite_ne_right_iff.1 r
  have d : (M.draw x.1).w ω.1 ≠ 0 := right_ne_zero_of_mul (w_cond x.1 ω.1 ▸ mul_ne_zero w (by simp [ind_pos at'.1]))
  refine (FiniteLaws.Par.get_true _ 1 _ _ _ _ (ok.rp _ _ _).1 (S.mat _ _ _ (Wd a.rc.id a.rc.hd x.2 a.R)) (fun H l => ?_) d (by simp [o]) r).imp
    (fun (y : u = _) => e.symm.trans ((congrArg _ y).trans (sh ..))) fun (y : u = _) => e.symm.trans (congrArg _ y)
  obtain ⟨a', o'⟩ := Option.ne_none_iff_exists'.1 l
  have t := occ_eq.1 o'
  obtain ⟨c1, c2, -, -, -, c3⟩ := cands t at' rfl
  have := ev H a' t.2.1 (c1 ▸ nl)
  rw [c1, c2, (c3 rfl).1, t.2.2.1, ← hi, ← t.chal] at this
  rw [o']; exact this
/-- Budgets, and no finder wins on sane runs. -/
theorem hyp_of_sane {B : Heads S} (U : Use B M) (τ : S.Ty → S.Hd → S.Sl → List S.Rec → List S.Step → S.T)
    (op : S.Ty → S.Hd → S.Sl → List S.Rec → ℕ → S.Salt × S.Sym × List S.Hash)
    (h : ∀ ω, Sane M Wd ω → ∀ a ∈ M.Need ω.1, ∀ b, M.opn ω a = some b → (∀ i ≤ S.last a.rc.id, b.τ i = τ a.rc.id a.rc.hd a.c a.R (a.rc.past i)) ∧
      ∀ p ∈ S.rpos a.rc, (b.salt p, b.col p, b.path p) = op a.rc.id a.rc.hd a.c a.R p)
    (n3 : ∀ k ω, Sane M Wd ω → ¬ U.HeadWin k ω) (n4 : ∀ H, ¬ U.Win H) {Q T : ℕ} {N W : ℝ} {Wk} (hQ : ∀ H, M.t.nq H ≤ Q) (QT : Q ≤ T)
    (hT : ∀ s, #(M.flds s) ≤ T) (hN : ∀ H, #(M.Need H) ≤ N) (Z0 : 0 < N * S.wb) (W0 : 0 < W) (Wk0 : ∀ k, 0 < Wk k) : U.Hyp Q T N W Wk := by
  have s0 : ∀ ω, M.space.μ.w ω ≠ 0 → Sane M Wd ω := fun ω w => sane ok sh ev (left_ne_zero_of_mul w) (right_ne_zero_of_mul w)
  have s1 : ∀ ω x a e, M.space.μ.w ω ≠ 0 → M.At x ω.1 a → (M.space.dr x).w e ≠ 0 → Sane M Wd e := fun ω x a e w t d => by
    have r : M.reach x.1 ≠ 0 := left_ne_zero_of_mul (w_cond x.1 ω.1 ▸ mul_ne_zero (left_ne_zero_of_mul w) (by simp [ind_pos t.1]))
    exact sane ok sh ev (left_ne_zero_of_mul ((w_cond x.1 e.1).symm ▸ mul_ne_zero r (left_ne_zero_of_mul d))) (right_ne_zero_of_mul d)
  have w0 : ∀ a : S.Item, 0 ≤ a.w / (N * S.wb) ∧ 0 ≤ a.wh / (N * S.wb) := fun a => by
    have := ok.wn1 a.rc.id a.rc.hd a.c
    refine ⟨div_nonneg ?_ Z0.le, div_nonneg ?_ Z0.le⟩ <;> simp only [Item.w, Item.wh, Sys.w, Sys.wh] <;> split_ifs <;> positivity
  refine ⟨hQ, QT, hT, hN, Z0, W0, Wk0, fun k => MeanU_zero _ (fun _ _ => sum_nonneg fun a _ => ?_) (fun ω tp w d => sum_eq_zero fun a _ => ?_) _,
    MeanU_zero _ (fun _ _ => sum_nonneg fun a _ => mul_nonneg (w0 a).2 (ind_nonneg _)) (fun ω tp w d => sum_eq_zero fun a _ => ?_) _, fun k => ?_, ?_⟩
  · rw [mul_div_assoc]; exact mul_nonneg (mul_nonneg (ind_nonneg _) (w0 a).1) (ind_nonneg _)
  · refine mul_eq_zero_of_right _ (ind_neg fun ⟨x, u, V, tt, hv, hf, _⟩ => ?_)
    obtain ⟨f1, f2⟩ := fail_spec _ _ _ _ _ hf
    obtain ⟨u', hu, ne⟩ := exists_mem_ne f1 u
    obtain ⟨e, m, hv'⟩ := f2 u' (by simpa [ne] using hu)
    obtain ⟨a1, b1, p1, rfl⟩ := val_eq.mp hv
    obtain ⟨a2, b2, p2, rfl⟩ := val_eq.mp hv'
    obtain ⟨t1, o1⟩ := prf_eq.mp p1
    obtain ⟨t2, o2⟩ := prf_eq.mp p2
    obtain ⟨c1, c2, c3, -, -, c4⟩ := cands t1 t2 rfl
    refine ne (((h e (s1 ω x _ e w tt (d x e (List.mem_of_mem_take m))) _ t2.2.1 _ o2).1 _ t2.2.2.2.1).trans (Eq.trans ?_
      ((h ω (s0 ω w) _ t1.2.1 _ o1).1 _ t1.2.2.2.1).symm))
    rw [c1, c2, c3, (c4 rfl).1, t1.2.2.1, t2.2.2.1]
  · refine mul_eq_zero_of_right _ (ind_neg fun ⟨x, sx, a1, b1, b2, p, p1, _, m1, tb, c⟩ => ?_)
    obtain ⟨e, m, a2, p2, m2⟩ := table_mem tb
    obtain ⟨t1, o1⟩ := prf_eq.mp p1
    obtain ⟨t2, o2⟩ := prf_eq.mp p2
    obtain ⟨c1, c2, -, -, -, c4⟩ := cands t1 t2 rfl
    have x1 := (h ω (s0 ω w) _ t1.2.1 _ o1).2 p m1
    have x2 := (h e (s1 ω x _ e w t1 (d x e (List.mem_of_mem_take m))) _ t2.2.1 _ o2).2 p m2
    rw [← c1, ← c2, ← (c4 rfl).1, t2.2.2.1, ← t1.2.2.1, ← x1] at x2
    obtain ⟨y1, y2⟩ := Prod.mk.inj x2
    rw [y1, (Prod.mk.inj y2).1, (Prod.mk.inj y2).2] at c
    cases hp : b1.path p <;> simp [hp, clashH, Coll] at c
  · exact ((Law.E_mono' _ (g := fun _ => 0) fun ω w => (ind_neg (n3 k ω (s0 ω w))).le).trans (Law.E_const _ _).le).trans
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Wk0 k).le) (add_nonneg zero_le_one (Law.E_nonneg _
        fun _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (Main.rc_nonneg _ _))))
  · rw [show Space.Ev U.Solved = ∅ from Set.eq_empty_of_forall_notMem fun _ h => h.exists.elim fun _ z => n4 _ z.1.2, MeasureTheory.measure_empty]
    exact zero_le
end LoggedLedger
