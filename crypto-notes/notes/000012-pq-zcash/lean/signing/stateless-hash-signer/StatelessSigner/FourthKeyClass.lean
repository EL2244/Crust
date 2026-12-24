import StatelessSigner.QuantumForgeryBound
/-! random_fn_bound (Theorem B) with a fourth class of key: words sk from which a further random function derives the seeds. -/
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
open QuantumForgery
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] {Sk Sib : Type}
abbrev Side (t : Ty) (Sk Sib : Type) := (t.U → Sk) × (Sk → t.Seed × Sib) × (t.U → Sib)
abbrev X4 (t : Ty) (Sk Sib : Type) := Sib ⊕ Sk ⊕ (t.Seed × Sib) ⊕ Unit
local notation "Q4" => Qry t ⊕ Sk
local notation "A4" => Ans t × X4 t Sk Sib
def extra (e : Side t Sk Sib) : Qry t → X4 t Sk Sib
  | .pub u | .sign u _ _ => .inl (e.2.2 u)
  | .corrupt u => .inr (.inl (e.1 u))
  | _ => .inr (.inr (.inr ()))
/-- The oracles with the fourth function, which holds (seed, sibling) at the words sk of rel. -/
noncomputable def up (a : Qry t → Ans t) (sd : t.U → t.Seed) (rel : t.U → Prop) (e : Side t Sk Sib) : Q4 → A4
  | .inl q => (a q, extra e q)
  | .inr s => (.out (Classical.arbitrary _),
      .inr (.inr (.inl (ovr (fun u s => rel u ∧ e.1 u = s) (fun u => (sd u, e.2.2 u)) e.2.1 s))))
def pj (θ : Hs Q4 A4) : Hist t := θ.filterMap fun x => x.1.getLeft?.map fun q => (q, x.2.1)
omit [Nonempty t.Out]
theorem pj_suf {θ η : Hs Q4 A4} (h : θ <:+ η) : pj θ <:+ pj η := h.filterMap _
theorem asked_pj (θ : Hs Q4 A4) (q) : asked (pj θ) q ↔ asked θ (.inl q) := by
  induction θ with
  | nil => simp [pj, asked]
  | cons x θ ih =>
    rcases x with ⟨y | y, a⟩
    · show asked ((y, a.1) :: pj θ) q ↔ _
      simp [asked_cons, ih]
    · show asked (pj θ) q ↔ _
      simp [asked_cons, ih]
def Ev4 : Q4 → Prop := Sum.elim Ev fun _ => True
def lf (S : Hist t → Qry t → Prop) (θ : Hs Q4 A4) : Q4 → Prop := Sum.elim (S (pj θ)) fun _ => False
theorem clean_pj {S : Hist t → Qry t → Prop} {S' : Hs Q4 A4 → Q4 → Prop} (h : ∀ θ q, S (pj θ) q → S' θ (.inl q))
    {θ} (c : clean S' θ) : clean S (pj θ) := by
  induction θ with
  | nil => trivial
  | cons x θ ih =>
    rcases x with ⟨y | y, a⟩
    · exact ⟨fun k => c.1 (h _ _ k), ih c.2⟩
    · exact ih c.2
variable [Nonempty t.Out]
noncomputable def upc (ans : Oq t Q → Hist t → Qry t → Ans t) (ω : Oq t Q × Side t Sk Sib) (θ : Hs Q4 A4) :=
  up (ans ω.1 (pj θ)) ω.1.1.seed (cor (pj θ)) ω.2
noncomputable def famUp {ans : Oq t Q → Hist t → Qry t → Ans t} {S wt} (F : Fam ans Ev S wt)
    (hs : ∀ ω θ i v u, F.hid ω θ i → cor θ u → ((F.l i).set ω v).1.seed u = ω.1.seed u) :
    Fam (upc (Sk := Sk) (Sib := Sib) ans) Ev4 (fun ω => lf (S ω.1)) fun ω => Sum.elim (wt ω.1) fun _ => 0 where
  W := F.W
  ι := F.ι
  fW := F.fW
  nW := F.nW
  fι := F.fι
  l i := (F.l i).fst _
  hid ω θ := F.hid ω.1 (pj θ)
  tgt ω q i v := ∃ y, q = .inl y ∧ F.tgt ω.1 y i v
  hS ω θ q h := by
    rcases q with q | q
    · exact (F.hS _ _ _ h).imp fun i k => ⟨k.1, q, rfl, k.2⟩
    · exact h.elim
  ha ω x θ i h := by
    rcases x with ⟨y | y, a⟩
    exacts [F.ha _ _ _ _ h, h]
  he ω q a θ i k h := by
    rcases q with y | y
    exacts [F.he _ _ _ _ _ k h, h]
  hb ω q a θ i v h := by
    rcases q with y | y
    · exact Prod.ext (F.hb _ _ _ _ _ v h) rfl
    · simp only [upc, up]; congr 4
      exact ovr_congr (fun _ => Iff.rfl) (fun u k => Prod.ext (hs _ _ _ v u h k.1) rfl) rfl
  hc ω θ i v := F.hc _ _ _ v
  hd ω q i v x := fun ⟨y, a, b⟩ => ⟨y, a, F.hd _ _ _ v _ b⟩
  hw ω θ q := by
    rcases q with y | y
    · simpa using F.hw ω.1 (pj θ) y
    · simp [pr]
def s0 (ω : Oq t Q × Side t Sk Sib) (θ : Hs Q4 A4) (q : Q4) : Prop := ∃ u, ¬ cor (pj θ) u ∧ q = .inr (ω.2.1 u)
variable [Fintype t.U] [Fintype Sk] [Nonempty Sk]
noncomputable def fam0 (ans : Oq t Q → Hist t → Qry t → Ans t) : Fam (upc (Sk := Sk) (Sib := Sib) ans) Ev4 s0
    fun _ q => if ∃ s, q = .inr s then crd t.U * (1 / crd Sk) else 0 where
  W := Sk
  ι := t.U
  l u := ⟨fun ω => ω.2.1 u, fun ω v => (ω.1, update ω.2.1 u v, ω.2.2), by simp, by simp⟩
  hid _ θ u := ¬ cor (pj θ) u
  tgt _ q _ v := q = .inr v
  hS _ _ _ h := h
  ha ω x θ i h := by
    rcases x with ⟨y | y, a⟩
    exacts [ncor_tail h, h]
  he ω q a θ i k h := by
    rcases q with y | y
    exacts [ncor_ev k h, h]
  hb ω q a θ i v h := by
    rcases q with y | y
    · refine Prod.ext rfl ?_
      cases y <;> try rfl
      simp [upc, up, extra, ne_of_cor h (.inl rfl)]
    · simp only [upc, up]; congr 4
      refine ovr_congr (fun u => and_congr_right fun k => ?_) (fun _ _ => rfl) rfl
      rw [update_of_ne (show u ≠ i from fun e => h (e ▸ k))]
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this

variable [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
    [Fintype Sib] [Nonempty Sib] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)
set_option synthInstance.maxSize 4000 in
theorem random_fn_bound_sk (G : Reg Q4 A4) {Ot : Type} (p : Prog G Ot) (ψ : G.St) (q c Q : ℕ) (δ : ℝ) (hm : MkInj A mk)
    (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val)
    (hδ : ∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ)
    (hG : ∀ x, Ev4 (G.pt x)) (hψ : ‖ψ‖ = 1) (hq : nq p q) (hc : nc Ev4 p c) :
    √(𝔼 w : World t × Side t Sk Sib, prob (fun _ => up (real A mk w.1) w.1.seed (fun _ => True) w.2)
        (fun _ θ => Win A mk w.1 (pj θ) ∧ Within Q (pj θ)) p [] ψ) ≤
      2 * q * (√(max (eps1 t) (crd t.U / crd Sk)) + √(𝔼 L : t.U → Fin Q → t.Out, eps2 A δ L)) +
      √(c * (max (eps1 t) (crd t.U / crd Sk) + 𝔼 L : t.U → Fin Q → t.Out, eps2 A δ L) +
        crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out)) := by
  let Ω := Oq t Q × Side t Sk Sib
  let l0 : Lens Ω (World t × Side t Sk Sib) := ⟨fun ω => (ω.1.1.world, ω.2),
    fun ω v => ((lW.set ω.1.1 v.1, ω.1.2), v.2), fun _ _ => rfl, fun _ _ => rfl⟩
  let l1 : Lens Ω (Om t Q) := ⟨fun ω => ω.1.1, fun ω v => ((v, ω.1.2), ω.2), fun _ _ => rfl, fun _ _ => rfl⟩
  have := two_hops Ev4 (fun (ω : Ω) θ => up (ans0 A mk ω.1 (pj θ)) ω.1.1.seed (fun _ => True) ω.2)
    (upc (ans1 A mk)) (upc fun ω => ansL A mk (theta A ω)) (upc (ans2 A mk))
    (fun ω θ y => s0 ω θ y ∨ lf (bad1 ω.1.1) θ y ∨ lf (bad2 ω.1.1) θ y ∨ lf (bad3 ω.1.1) θ y ∨ lf (bad4 ω.1.1) θ y)
    (fun ω θ y => lf (s5 A mk ω.1) θ y ∨ lf (s6 A mk ω.1) θ y ∨ lf (s7 A ω.1) θ y ∨ lf (s8 A ω.1) θ y)
    (fun ω => Good A ω.1.1) (fun ω => Good A ω.1.1)
    (fun ω _ θ => E0 A mk Q ω.1 (pj θ)) (fun ω _ θ => E1 A mk (theta A ω.1).1 (pj θ)) p ψ hψ q c hq hc
    (fun _ => max (eps1 t) (crd t.U / crd Sk)) (fun ω => eps2 A δ ω.1.1.L)
    (fun _ => le_trans eps1_nonneg (le_max_left _ _)) (fun _ => eps2_nonneg A _ _)
    (𝔼 w : World t × Side t Sk Sib, prob (fun _ => up (real A mk w.1) w.1.seed (fun _ => True) w.2)
        (fun _ θ => Win A mk w.1 (pj θ) ∧ Within Q (pj θ)) p [] ψ)
    (crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out)) (by positivity)
    ?_ (fun _ _ _ h => h.1) ?_ ?_ ?_ (fun _ _ _ h => h.1) ?_ ?_
    (fun ω _ θ h k => E1_false A mk hm h (clean_Clean (clean_pj (fun _ _ z => z) k)))
  · rw [Fintype.expect_const] at this
    rw [← (((lL (t := t) (Q := Q)).fst (Ex t)).fst (Side t Sk Sib)).expect_get]
    exact this
  · rw [← l0.expect_get]
    refine (ex_inj _ (fun ω => (prob_le _ _ _ _).trans (by simp [hψ])) (fun ω : Ω => Good A ω.1.1)
      (fun ω => (psi0 A mk ω.1, ω.2)) fun _ _ g g' e => Prod.ext (psi0_inj A mk g g' (congrArg Prod.fst e))
        (congrArg Prod.snd e :)).trans (add_le_add (expect_le_expect fun ω _ => ?_) ?_)
    · split_ifs with g
      · simp only [show ans0 A mk ω.1 = fun _ => real A mk (psi0 A mk ω.1).1.world from
          funext fun θ => funext fun q => (psi0_real A mk g θ q).symm]
        exact prob_mono (fun _ _ h => ⟨g, h⟩) _ _ _
      · exact prob_nonneg _ _ _ _
    · exact (l1.expect_get fun v => ind (¬ Good A v)).le.trans (partGood (Q := Q) A)
  · rintro ω g θ (y | y) n
    · exact Prod.ext (ans01 A mk g fun k => n (.inr k)) rfl
    · simp only [upc, up]; congr 4
      refine ovr_congr (fun d => and_congr_left fun k => ⟨fun _ => ?_, fun _ => trivial⟩) (fun _ _ => rfl) rfl
      by_contra w; exact n (.inl ⟨d, w, by rw [k]⟩)
  · intro a b ha hb
    refine (chg_or ha hb _ _ _ _ _ p ψ ((fam0 _).bound hG ha hb p ψ) (chg_or ha hb _ _ _ _ _ p ψ
      ((famUp (fam1 A mk) fun ω θ i v u h k => update_of_ne (show u ≠ i from fun e => h (e ▸ k)) _ _).bound
        hG ha hb p ψ) (chg_or ha hb _ _ _ _ _ p ψ
      ((famUp (fam2 A mk) fun _ _ _ _ _ _ _ => rfl).bound hG ha hb p ψ) (chg_or ha hb _ _ _ _ _ p ψ
      ((famUp (fam3 A mk) fun _ _ _ _ _ _ _ => rfl).bound hG ha hb p ψ)
      ((famUp (fam4 A mk) fun _ _ _ _ _ _ _ => rfl).bound hG ha hb p ψ))))).trans
      (expect_le_expect fun ω _ => chg_mono ha hb _ _ fun _ y => ?_)
    rcases y with y | y
    · rw [if_neg (by simp), zero_add]
      refine (wsum1 A mk ω.1 y).trans ?_
      by_cases k : Ev y
      · rw [if_pos k, if_pos (show Ev4 (.inl y) from k)]; exact le_max_left _ _
      · rw [if_neg k, if_neg (show ¬ Ev4 (.inl y) from k)]
    · simp [Ev4, div_eq_mul_inv]
  · refine le_trans ?_ (ex_bij (fun ω : Ω => (theta A ω.1, ω.2))
      (fun _ _ e => Prod.ext ((theta_inv A).injective (congrArg Prod.fst e)) (congrArg Prod.snd e :))
      (fun ω => prob (upc (ansL A mk) ω) (fun _ θ => E1 A mk ω.1.1 (pj θ)) p [] ψ)).le
    refine relabel _ _ _ _ (fun f (ω : Ω) => (phi (pj f) ω.1, ω.2))
      (fun f _ _ e => Prod.ext (phi_inj _ (congrArg Prod.fst e)) (congrArg Prod.snd e :))
      (fun f ω _ h => (phi_E1 A mk ω.1 _ _).1 (win_E1 A mk h.1.1 h.1.2.1 h.1.2.2
        (clean_Clean (clean_pj (fun _ _ z => .inr z) h.2)))) (fun f ω θ x s => ?_) ?_ p ψ
    · have := hG x
      rcases k : G.pt x with y | y
      · rw [k] at this; exact Prod.ext (phi_ans_ev A mk ω.1 (pj_suf s) this) rfl
      · rfl
    · rintro f ω θ (y | y) a s
      · exact Prod.ext (phi_ans_ask A mk ω.1 (pj_suf s)) rfl
      · rfl
  · rintro ω g θ (y | y) n
    · exact Prod.ext (ansL2 A mk g n) rfl
    · rfl
  · refine small4 (famUp (fam5 A mk hm ht) fun _ _ _ _ _ _ _ => rfl) (famUp (fam6 A mk hm) fun _ _ _ _ _ _ _ => rfl)
      (famUp (fam7 A mk δ ht hδ) fun _ _ _ _ _ _ _ => rfl) (famUp (fam8 A mk) fun _ _ _ _ _ _ _ => rfl) hG _ ?_ p ψ
    rintro ω (y | y)
    · exact wsum2 A mk δ hm ht hδ ω.1 y
    · simpa [Ev4] using eps2_nonneg A δ ω.1.1.L
end HashSigs.RandomFunctionGame
