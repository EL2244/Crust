import NearLinearGoldreich.Identity.Digest.Band
import NearLinearGoldreich.Identity.Digest.Exchange

/-! # The digest, and all steps

The variables of a list are light at the start and heavy at the end, while the weight of a term hardly grows. So at the
end only a few variables are left in the list. -/
noncomputable section
namespace NearLinearGoldreich.Digest.Band
open Finset Function Pke Pke.NormalForm

variable {n n' t T f : ℕ} {Ω J Pos : Type} [Fintype J] (D : Band n n' t) (hT : n + n' ≤ T) (c : V f → Pos → F2)

open Classical in
/-- What word l of list a adds to position ι of word j of the digest. -/
def summand (x : J → Fin n × Pos → F2) (y : J × Fin T → V f) (j : Fin n') (ι : Pos) (a : J) (l : Fin n) : F2 :=
  if D.Meets l j then c (y (a, ⟨l + j, by omega⟩)) ι * x a (l, ι) else 0

/-- The digest of the lists x. -/
def digest (x : J → Fin n × Pos → F2) (y : J × Fin T → V f) (v : Fin n' × Pos) : F2 :=
  ∑ q : J × Fin n, D.summand hT c x y v.1 v.2 q.1 q.2

variable (x : Ω → J → Fin n × Pos → F2) (y : Ω → J × Fin T → V f) (a : J)

/-- The variables are the bits of list a and of the digest. -/
def vars (v : (Fin n ⊕ Fin n') × Pos) (ω : Ω) : F2 :=
  v.1.elim (fun l => x ω a (l, v.2)) fun j => D.digest hT c (x ω) (y ω) (j, v.2)

variable [DecidableEq J]

/-- In step i every word is idle or meets one other word, and either way its variables can be exchanged. -/
theorem exchangeable (i : Fin T) (u : Fin n ⊕ Fin n') : ∃ lo hi, lo ≤ hi ∧ (lo + (1 / 2 + 1 / t) * (hi - lo) ≤ D.weight i u ∧
    hi - lo ≤ 3 * (D.moved (i + 1) u - D.moved i u)) ∧ ∀ ι, Exchangeable (D.vars hT c x y a) y (D.weight (i + 1)) (a, i)
      (fun ω => (x ω, update (y ω) (a, i) 0)) (c · ι) lo hi (D.vars hT c x y a (u, ι)) := by
  classical
  let see (ω : Ω) := (x ω, update (y ω) (a, i) 0)
  have var (u ι) : D.vars hT c x y a (u, ι) ∈ Light (D.vars hT c x y a) y (D.weight (i + 1)) (D.weight (i + 1) u) := Light.var (u, ι)
  have list (l ι) : D.vars hT c x y a (.inl l, ι) ∈ Via see := fun _ _ e => congrFun (congrFun (congrArg Prod.fst e) a) _
  have other (j : Fin n') (ι) (q : J × Fin n) (h : q.1 = a → q.2.1 + j.1 = i → ¬D.Meets q.2 j) :
      (fun ω => D.summand hT c (x ω) (y ω) j ι q.1 q.2) ∈ Via see := fun ω ω' e => by
    obtain ⟨ex, ey⟩ := Prod.mk.inj e
    refine ite_congr rfl (fun meets => ?_) fun _ => rfl
    have ne : (q.1, (⟨q.2 + j, by omega⟩ : Fin T)) ≠ (a, i) := fun e => h (Prod.mk.inj e).1 (congrArg Fin.val (Prod.mk.inj e).2) meets
    rw [ex, ← update_of_ne ne 0 (y ω), ey, update_of_ne ne]
  by_cases active : ∃ (l : Fin n) (j : Fin n'), l.1 + j.1 = i ∧ D.Meets l j ∧ (u = .inl l ∨ u = .inr j)
  · obtain ⟨l, j, step, meets, hu⟩ := active
    obtain ⟨lo, hi, le, hlo, hhi, bounds⟩ := D.meeting meets
    rw [step] at hlo hhi bounds
    refine ⟨lo, hi, le, bounds u hu, fun ι => ?_⟩
    have rest (ω) : D.vars hT c x y a (.inr j, ι) ω + c (y ω (a, i)) ι * D.vars hT c x y a (.inl l, ι) ω =
        ∑ q ∈ univ.erase (a, l), D.summand hT c (x ω) (y ω) j ι q.1 q.2 := by
      refine (congrArg (· + _) (sum_erase_add univ _ (mem_univ (a, l))).symm).trans ?_
      simp only [summand, ite_eq_left meets, step, vars, Sum.elim_inl, add_assoc, CharTwo.add_self_eq_zero, add_zero, Fin.eta]
    have masked : (fun ω => D.vars hT c x y a (.inr j, ι) ω + c (y ω (a, i)) ι * D.vars hT c x y a (.inl l, ι) ω) ∈ Via see :=
      fun ω ω' e => (rest ω).trans ((sum_congr rfl fun q hq => other j ι q (fun ha hl =>
        (ne_of_mem_erase hq (Prod.ext ha (Fin.ext (show q.2.1 = l.1 by omega)))).elim) ω ω' e).trans (rest ω').symm)
    have both := exchangeable_of_meeting (y := y) (wt := D.weight (i + 1)) (i := (a, i)) (c := (c · ι)) (D.weight_nonneg _)
      (list l ι) masked (Light.mono (var (.inr j) ι) hlo) (Light.mono (var (.inl l) ι) hhi) le
    rcases hu with rfl | rfl
    exacts [both.1, both.2]
  · refine ⟨D.weight (i + 1) u, _, le_rfl, ⟨?_, by linarith [D.moved_mono i u]⟩, fun ι =>
      exchangeable_of_idle (D.weight_nonneg _) ?_ (var u ι)⟩
    · rw [sub_self, mul_zero, add_zero]
      rcases u with l | j
      exacts [D.weight_list_idle fun j step meets => active ⟨l, j, step, meets, .inl rfl⟩, D.weight_digest_idle i j]
    · rcases u with l | j
      exacts [list l ι, fun ω ω' e => sum_congr rfl fun q _ =>
        other j ι q (fun _ step meets => active ⟨q.2, j, step, meets, .inr rfl⟩) ω ω' e]

variable [Fintype Pos] {r L κ : ℕ}

omit [DecidableEq J] in
/-- At the start, a function of the list and the blocks is light. -/
theorem start : Via (fun ω => (x ω a, y ω)) ≤ Light (D.vars hT c x y a) y (D.weight 0) (n * Fintype.card Pos * 2) := by
  classical
  intro g hg
  obtain ⟨Φ, hΦ⟩ := Via.exists_eq hg
  choose F eq using fun y => exists_eq_sum_monom fun x => Φ (x, y)
  rw [show g = ∑ S : Finset (Fin n × Pos), (fun ω => F (y ω) S) * ∏ v ∈ S, D.vars hT c x y a (.inl v.1, v.2) from
    funext fun ω => by simp only [hΦ, eq, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl]
  refine sum_mem fun S _ => Light.mono (Light.mul (D.weight_nonneg 0) (Light.of_blocks fun _ _ e => congrArg (F · S) e)
    (Light.prod (D.weight_nonneg 0) S fun v => Light.mono (Light.var _) (D.weight_start v.1))) ?_
  rw [zero_add, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ S).trans_eq (by simp)) zero_le_two

omit [DecidableEq J] [Fintype Pos] in
/-- At the end, a term of weight ρ M has at most ρ variables in the list. -/
theorem finish (ρ : ℕ) : Light (D.vars hT c x y a) y (D.weight T) (ρ * D.M) ≤
    NormalForm.Poly ρ (bitsOf (x · a)) * Via fun ω => (D.digest hT c (x ω) (y ω), y ω) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨F, hF, S, light, rfl⟩
  rw [SetLike.mem_coe, ← prod_filter_mul_prod_filter_not S (·.1.isLeft), mul_left_comm]
  refine Submodule.mul_mem_mul (Poly.mono ?_ le_rfl (Poly.prod_mem _ (fun _ => 1) _ ?_))
    (Via.mul_mem (fun _ _ e => hF _ _ (congrArg Prod.snd e)) (prod_induction _ (· ∈ Via _) (fun _ _ => Via.mul_mem) (fun _ _ _ => rfl) ?_))
  · have heavy : ∑ _v ∈ S with (Prod.fst _v).isLeft, D.M ≤ ∑ v ∈ S with v.1.isLeft, D.weight T v.1 := sum_le_sum <| by
      rintro ⟨l | j, ι⟩ hv
      exacts [D.weight_end hT l, by simp at hv]
    replace heavy := heavy.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun v _ _ => D.weight_nonneg T v.1).trans light)
    rw [sum_const, nsmul_eq_mul] at heavy
    rw [← card_eq_sum_ones]
    exact_mod_cast le_of_mul_le_mul_right heavy (two_pos.trans_le D.two_le)
  · rintro ⟨l | j, ι⟩ hv
    exacts [Poly.le_poly le_rfl _ (bit_mem_bitsOf (x · a) (l, ι)), by simp at hv]
  · rintro ⟨l | j, ι⟩ hv
    exacts [by simp at hv, fun _ _ e => congrFun (congrArg Prod.fst e) (j, ι)]

open Classical in
/-- **All steps.** The digest stands in for list a, up to coefficients of degree ρ and terms of degree κ in one block of its team. -/
theorem all_steps {ρ : ℕ} (code : ∀ S, #{γ | ¬Balanced t r S (c γ)} ≤ L) (few : 2 * (n + n') * L ≤ 2 ^ κ)
    (hρ : n * Fintype.card Pos * 2 + 6 * r * ((n + n') * (2 * D.M)) ≤ ρ * D.M) :
    Via (fun ω => (x ω a, y ω)) ≤ NormalForm.Poly ρ (bitsOf (x · a)) * Via (fun ω => (D.digest hT c (x ω) (y ω), y ω)) ⊔
      ⨆ i, NormalForm.Poly κ (bitsOf (y · (a, i))) * Via fun ω => (x ω, update (y ω) (a, i) 0) := by
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have steps (i : ℕ) (hi : i ≤ T) : Via (fun ω => (x ω a, y ω)) ≤
      Light (D.vars hT c x y a) y (D.weight i) (n * Fintype.card Pos * 2 + 6 * r * ∑ u, D.moved i u) ⊔
        ⨆ i, NormalForm.Poly κ (bitsOf (y · (a, i))) * Via fun ω => (x ω, update (y ω) (a, i) 0) := by
    induction i with
    | zero =>
      exact le_sup_of_le_left fun g hg => Light.mono (D.start hT c x y a hg)
        (by linarith [mul_nonneg r0 (sum_nonneg (s := univ) fun u _ => D.moved_nonneg 0 u)])
    | succ i ih =>
      choose lo up le bounds step using D.exchangeable hT c x y a ⟨i, hi⟩
      refine (ih (by omega)).trans (sup_le ((exchange code (κ := κ) (by simpa using few) (fun _ _ e => congrArg Prod.snd e)
        (D.weight_nonneg _) le (fun u => (bounds u).1) fun v => step v.1 v.2).trans
        (sup_le_sup (fun g hg => Light.mono hg ?_) (le_iSup_of_le ⟨i, hi⟩ le_rfl))) le_sup_right)
      have loss := sum_le_sum (s := univ) fun u _ => (bounds u).2
      rw [← mul_sum, sum_sub_distrib (f := D.moved _)] at loss
      linarith [mul_le_mul_of_nonneg_left loss r0]
  refine (steps T le_rfl).trans (sup_le_sup_right (fun g hg => D.finish hT c x y a ρ (Light.mono hg ?_)) _)
  have total : ∑ u, D.moved T u ≤ (n + n') * (2 * D.M) := (sum_le_sum fun u _ => D.moved_le T u).trans_eq (by simp)
  linarith [mul_le_mul_of_nonneg_left total r0]

end NearLinearGoldreich.Digest.Band
