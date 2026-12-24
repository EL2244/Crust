import Extraction.SiteSums
/-! Candidates, bad sets, true and missed items; their bounds at one site. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine.Main
open Car Sys Space
variable {S : Sys} (M : Main S)
noncomputable def tab (x : M.Site) (u : S.T) (l : List M.X) (p : ℕ) : S.Sym := (M.table x u p l).elim default (·.col p)
def Cand (x : M.Site) (tp : M.Tapes) (z : S.Pre × List S.Rec) : Prop :=
  ∃ ω a b x0, M.prf x ω = some (a, b) ∧ M.Listed x (b.τ (M.rnd x.1)) (tp x) ∧ M.site ω.1 a 0 = some x0 ∧
    z = (a.rc.pre (b.τ (M.rnd x.1)) (M.tab x0 (b.τ 0) (tp x0)) (M.rnd x.1), a.R)
def bd (x : M.Site) (l : List M.X) (z : S.Pre × List S.Rec) (ρ : S.Chal) : Prop :=
  if S.leaf z.1.id ∧ z.1.past.length = S.last z.1.id then
    if (S.law z.1.id (S.last z.1.id)).P (fun ρ => ∃ nv, S.V z.1 nv ρ) ≤ S.ε z.1.id (S.last z.1.id) then ∃ nv, S.V z.1 nv ρ
    else S.pos z.1.id ρ ⊆ posns ((grow (M.val x) (M.posAt x) z.1.τ ∅ l).take (S.v z.1.id - 1))
  else S.B z.1 x.2 z.2 ρ
def bad (x : M.Site) (tp : M.Tapes) (ρ : S.Chal) : Prop := ∃ z, M.Cand x tp z ∧ M.bd x (tp x) z ρ
/-- W = Ω*. -/
def Star (x : M.Site) (tp : M.Tapes) (W : S.Word) : Prop :=
  ∃ z, M.Cand x tp z ∧ W = S.Ω z.1 x.2 z.2 ∧ S.Valid z.1.id z.1.hd x.2 z.2 z.1.τ.port W
def tru (x : M.Site) (H : M.Run) (tp : M.Tapes) (W : S.Word) : Prop :=
  M.Star x tp W ∧ ∃ a, M.At x H a ∧ ∃ z, M.Cand x tp z ∧
    evOf a = S.eval a.rc.id a.rc.hd x.2 W (M.chal x.1 H) + S.side z.1 x.2 z.2 (M.chal x.1 H)
def colOff (x : M.Site) (ω : M.X) (l : List M.X) : Prop :=
  ∃ a b p, M.prf x ω = some (a, b) ∧ M.Listed x (b.τ 0) l ∧ p ∈ S.rpos a.rc ∧ b.col p ≠ M.tab x (b.τ 0) l p
def Dev (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := ∃ x u, M.At x ω.1 a ∧ M.val x ω = some u ∧ ¬ M.Listed x u (tp x)
def Col (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := ∃ x, M.site ω.1 a 0 = some x ∧ M.colOff x ω (tp x)
def Bad (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := ∃ x, M.At x ω.1 a ∧ M.bad x tp (M.chal x.1 ω.1)
def Caught (ω : M.X) (tp : M.Tapes) (a : S.Item) : Prop := (M.Dev ω tp a ∨ M.Col ω tp a) ∨ M.Bad ω tp a
noncomputable def colInd (x : M.Site) (ω : M.X) (tp : M.Tapes) : ℝ := (M.occ x ω.1).elim 0 fun a => ind (M.Col ω tp a)
noncomputable def gMiss : M.G := fun x ω tp => ind (∃ W, M.tru x ω.1 tp W ∧ ω.2 x ≠ W)
noncomputable def gFalse : M.G := fun x ω tp => ind (¬ ∃ W, M.tru x ω.1 tp W)

variable {M} {x : M.Site} {H : M.Run} {a : S.Item} {tp : M.Tapes}
theorem cand_unique {z z'} (h : M.Cand x tp z) (h' : M.Cand x tp z') : z = z' := by
  obtain ⟨ω, a, b, x0, h1, h2, h3, rfl⟩ := h
  obtain ⟨ω', a', b', x0', h1', h2', h3', rfl⟩ := h'
  obtain ⟨e1, e2, e3, e4, -, e5⟩ := cands (prf_eq.mp h1).1 (prf_eq.mp h1').1 rfl
  have e := listed_eq _ ((pass_iff _ _ _ _).mp h2) ((pass_iff _ _ _ _).mp h2')
  obtain rfl : x0 = x0' := Option.some.inj (h3.symm.trans ((e5 rfl).2.trans h3'))
  simp only [Rec.pre, e1, e2, e3, (Rec.of_q e4).2.2.2, (e5 rfl).1, e, Body.τ_zero e]
theorem Cand.fix {z} (c : M.Cand x tp z) (h : M.At x H a) :
    z.1.id = a.rc.id ∧ z.1.hd = a.rc.hd ∧ z.2 = a.R ∧ z.1.past.length = M.rnd x.1 := by
  obtain ⟨ω, a', b, x0, h1, -, -, rfl⟩ := c
  obtain ⟨e1, e2, -, -, -, e5⟩ := cands (prf_eq.mp h1).1 h rfl
  exact ⟨e1, e2, (e5 rfl).1, Rec.past_length _⟩
theorem star_unique {W W'} (h : M.Star x tp W) (h' : M.Star x tp W') : W = W' := by
  obtain ⟨z, c, rfl, -⟩ := h
  obtain ⟨z', c', rfl, -⟩ := h'
  rw [cand_unique c c']
theorem E_dr (x : M.Site) (f : M.Run → ℝ) : (M.space.dr x).E (fun ω => f ω.1) = (M.draw x.1).E f := by
  simp only [space, Law.E_ext, Law.E_const]
theorem chal_law (h : M.At x H a) (f : S.Chal → ℝ) :
    (M.draw x.1).E (fun H => f (M.chal x.1 H)) = (S.law a.rc.id (M.rnd x.1)).E f := by
  simp only [Tree.draw, Law.E_map, chal_eq (M.t.mem_log_graft _ _ _), Tree.E_fresh, Law.E_const]
  change (S.oracle.law _).E (fun b => f b.2) = _
  rw [h.oracle.2, Law.E_prod]; exact Law.E_const _ ((S.law a.rc.id (M.rnd x.1)).E f)
theorem At.read (h : M.At x H a) {H'} (o : M.occ x H' ≠ none) : M.read x H' = M.readK a.rc.id a.rc.hd x H' := by
  obtain ⟨a', e⟩ := Option.ne_none_iff_exists'.mp o
  rw [Main.read, e, Option.elim_some, (cands (occ_eq.mp e) h rfl).1, (cands (occ_eq.mp e) h rfl).2.1]
variable (ok : S.OK) (h : M.At x H a) (n : ℕ)
include h in
theorem loc_read : M.loc n x (fun x ω _ => (M.read x ω.1).2) ≤ (S.rp a.rc.id a.rc.hd a.c).n := by
  simp only [loc, Law.E_const]
  rw [E_dr x fun H => ind (M.occ x H ≠ none) * (M.read x H).2, h.2.2.1]
  refine le_trans (Law.E_mono _ fun H' => ?_) (RP.read_time _ (M.draw x.1) (fun H => M.occ x H ≠ none)
    (fun H => S.pt a.rc.id a.rc.hd x.2 (M.chal x.1 H))
    (fun H => S.rest a.rc.id a.rc.hd x.2 (M.chal x.1 H)) fun H => (M.occ x H).elim 0 evOf)
  by_cases o : M.occ x H' ≠ none
  · simp only [ind_pos o, one_mul, h.read o, readK]
    split_ifs; exacts [le_rfl, RP.draws_nonneg ..]
  · simp only [ind_neg o, zero_mul, le_refl]
include ok
theorem bd_small (l z) : (S.law z.1.id z.1.past.length).P (M.bd x l z) ≤ S.ε z.1.id z.1.past.length := by
  unfold bd
  by_cases c : S.leaf z.1.id ∧ z.1.past.length = S.last z.1.id
  · simp only [c, and_self, if_true]
    split_ifs with c'
    · exact c'
    · refine ok.cov _ _ c.1 ((List.toFinset_card_le _).trans_lt ?_)
      have := ok.ev z.1.id
      rw [List.length_map, List.length_take]; omega
  · simp only [c, if_false]; exact ok.B_small _ _ _
include h
theorem loc_bad : M.loc n x (fun x ω tp => ind (M.bad x tp (M.chal x.1 ω.1))) ≤ S.ε a.rc.id (M.rnd x.1) := by
  refine (Law.E_comm _ _ _).trans_le (Law.E_le _ fun v => (Law.E_mono _ fun ω => mul_le_of_le_one_left (ind_nonneg _)
    (ind_le_one _)).trans (((E_dr x fun H => ind (M.bad x (un v) (M.chal x.1 H))).trans
      (chal_law h fun ρ => ind (M.bad x (un v) ρ))).trans_le ?_))
  by_cases ex : ∃ z, M.Cand x (un v) z
  · obtain ⟨z, c⟩ := ex
    rw [← (c.fix h).1, ← (c.fix h).2.2.2]
    exact (Law.P_mono _ fun ρ ⟨z', c', b⟩ => cand_unique c' c ▸ b).trans (bd_small ok (un v x) z)
  · exact Law.E_le _ fun ρ => (ind_neg fun ⟨z, c, _⟩ => ex ⟨z, c⟩).trans_le (ok.ε0 _ _)
/-- The bound on missed items at a site. -/
theorem loc_miss (nl : ¬ S.leaf a.rc.id) (hi : M.rnd x.1 = S.io a.rc.id) :
    M.loc n x M.gMiss ≤ (S.rp a.rc.id a.rc.hd a.c).ζ + S.α a.rc.id a.rc.hd a.c * M.loc n x M.gFalse := by
  have al := (ok.rp _ _ _).2 _ (((loc' h.2.1).2.2.2 _ _ (content h.2.1)).2 nl).2.2.2
  have a0 := (RP.α0 _ (ok.rp _ _ _).1).trans al
  rw [h.2.2.1] at al a0
  unfold loc
  rw [Law.E_comm (M.space.dr x), Law.E_comm (M.space.dr x), ← Law.E_mul, ← Law.E_const (M.space.tl n) (RP.ζ _), ← Law.E_add,
    h.2.2.1]
  refine Law.E_mono _ fun v => ?_
  by_cases ex : ∃ W, M.Star x (un v) W
  swap
  · exact Law.E_le _ fun ω => (mul_eq_zero_of_right _ (ind_neg fun t => ex (t.imp fun _ t => t.1.1))).trans_le
      (add_nonneg (RP.ζ0 _) (mul_nonneg a0 (Law.E_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))))
  obtain ⟨W0, st⟩ := ex
  have sh : S.emb a.rc.id a.rc.hd x.2 (S.mat a.rc.id a.rc.hd x.2 W0) = W0 := by
    obtain ⟨z, c, rfl, -⟩ := st
    rw [← (c.fix h).1, ← (c.fix h).2.1]; exact ok.shape _ _ _
  obtain ⟨z0, c0, -⟩ := id st
  have sd := ok.side z0.1 x.2 z0.2 ((c0.fix h).1 ▸ nl)
  rw [(c0.fix h).1, (c0.fix h).2.1] at sd
  obtain ⟨U, sd⟩ := sd
  have tr : ∀ H' W, M.tru x H' (un v) W ↔ W = W0 ∧ M.occ x H' ≠ none ∧ (M.occ x H').elim 0 evOf =
      FiniteLaws.Par.tv (S.mat a.rc.id a.rc.hd x.2 W0) (S.pt a.rc.id a.rc.hd x.2 (M.chal x.1 H'))
        (U (S.rest a.rc.id a.rc.hd x.2 (M.chal x.1 H'))) := fun H' W => by
    constructor
    · rintro ⟨s, a', h', z, c, e⟩
      rw [cand_unique c c0, sd, star_unique s st, (cands h' h rfl).1, (cands h' h rfl).2.1] at e
      exact ⟨star_unique s st, by simp [occ_eq.mpr h'], by rw [occ_eq.mpr h']; exact e⟩
    · rintro ⟨rfl, o, e⟩
      obtain ⟨a', e'⟩ := Option.ne_none_iff_exists'.mp o
      have h' := occ_eq.mp e'
      rw [e'] at e
      exact ⟨st, a', h', z0, c0, by rw [sd, (cands h' h rfl).1, (cands h' h rfl).2.1]; exact e⟩
  have key := RP.read_err _ (M.draw x.1) (fun H => M.occ x H ≠ none) (fun H => S.pt a.rc.id a.rc.hd x.2 (M.chal x.1 H))
    (fun H => S.rest a.rc.id a.rc.hd x.2 (M.chal x.1 H))
    (fun H => (M.occ x H).elim 0 evOf) (ok.rp _ _ _).1 (fun p p' q => (chal_law h fun ρ => ind (S.pt _ _ _ ρ = p ∧ S.rest _ _ _ ρ = q)).trans
      (Eq.trans (hi ▸ ok.pt _ _ _ p p' q nl) (chal_law h fun ρ => ind (S.pt _ _ _ ρ = p' ∧ S.rest _ _ _ ρ = q)).symm)) (S.mat _ _ _ W0) U
  refine le_trans ?_ (key.trans ((add_comm _ _).trans_le (add_le_add le_rfl (mul_le_mul al (le_of_eq ?_)
    (Law.P_nonneg _ _) a0))))
  · simp only [space, Law.E_ext, gMiss, tr, and_assoc, exists_eq_left]
    refine Law.E_mono _ fun H' => ?_
    by_cases o : M.occ x H' ≠ none
    · simp only [ind_and, ind_pos o, one_mul, Law.E_mul]
      refine mul_le_mul_of_nonneg_left ((Law.E_pi _ x fun W => ind (W ≠ W0)).trans_le ?_) (ind_nonneg _)
      simp only [h.read o, readK, if_pos (And.intro nl hi), Law.E_map]
      exact Law.P_mono _ fun m ne e => ne (e ▸ sh)
    · simp only [ind_and, ind_neg o, zero_mul, Law.E_const, le_refl]
  · rw [Law.P, ← E_dr]
    refine Law.E_congr _ fun ω => ?_
    simp only [gFalse, tr, exists_eq_left, ← ind_and]
    exact congrArg _ (propext (by tauto))
/-- The bound at a last site: the probes in Col among those that Fill reads. -/
theorem loc_dirty (hi : M.rnd x.1 ≠ 0) : M.loc n x (fun x ω tp => M.fillPay x (fun b => M.colInd x b tp) ω (tp x)) ≤
    0 + S.v a.rc.id * M.loc n x M.colInd := by
  have c0 : ∀ tp b, 0 ≤ M.colInd x b tp := fun tp b => elim_nonneg _ fun _ => ind_nonneg _
  have inv : ∀ (v : M.Site → Fin n → M.X) l b, M.colInd x b (un (Function.update v x l)) = M.colInd x b (un v) := by
    intro v l b
    refine congrArg (Option.elim _ 0) (funext fun a' => congrArg ind (propext (exists_congr fun x0 => and_congr_right fun e => ?_)))
    rw [un, Function.update_of_ne fun e' : x0 = x => hi (e' ▸ (site_eq.mp e).2), un]
  refine (Law.E_mono _ fun ω => (Law.E_mono _ fun v => mul_le_of_le_one_left (elim_nonneg _ fun _ => pay_nonneg (c0 _) _ _)
    (ind_le_one _)).trans_eq (Law.pi_resample _ x (fun v l => M.fillPay x (fun b => M.colInd x b (un v)) ω (List.ofFn l))
      fun v l => by simp only [inv])).trans ((Law.E_comm _ _ _).trans_le ?_)
  rw [zero_add, loc, Law.E_comm (M.space.dr x), ← Law.E_mul]
  refine Law.E_mono _ fun v => (fill_pay ok h n _ (c0 _)).trans_eq (congrArg _ (Law.E_congr _ fun ω => ?_))
  unfold colInd; cases M.occ x ω.1 <;> simp [ind]
end TapeTheorems.CompiledLine.Main
