import NodeHiding.OperationsBranch
import NodeHiding.PotentialChainRule
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
theorem Op.run_ok {Ob In : Type} {V : In → Prop} (p : Op Ob In) (h : p.Ok V) : ∀ i, p.run.w (some i) ≠ 0 → V i := by
  induction p with
  | last j => intro i e; rw [Op.run] at e; cases supp_ret e; exact h
  | inner μ k ih =>
    intro i e
    rw [Op.run] at e
    obtain ⟨o, a, b⟩ := supp_bind e
    cases o with
    | none => cases supp_ret b
    | some o => exact ih o (h o a) i b

variable {Req Ans σ σ' : Type} (A : Adversary Req Ans)
theorem playS_keep {O : σ → Req → Law (Ans × σ)} {bad : σ → Prop}
    (k : ∀ s q a, bad s → (O s q).w a ≠ 0 → bad a.2) {f : Bool × σ → ℝ} (hf : ∀ a, bad a.2 → f a = 0) (N : ℕ) :
    ∀ s hist, bad s → (playS A O N s hist).E f = 0 := by
  induction N with
  | zero => intro s hist b; simp only [playS, E_map, hf (_, s) b, E_const]
  | succ N ih =>
    intro s hist b
    simp only [playS, E_bind]
    refine (E_congr _ fun o => ?_).trans (E_const _ 0)
    cases o with
    | none => simp only [Option.elim_none, E_map, hf (_, s) b, E_const]
    | some q =>
      simp only [Option.elim_some, E_bind]
      exact (E_congr' _ fun a ha => ih _ _ (k s q a b ha)).trans (E_const _ 0)

theorem playS_same {O O' : σ → Req → Law (Ans × σ)} {bad : σ → Prop}
    (k : ∀ s q a, bad s → (O' s q).w a ≠ 0 → bad a.2)
    (h : ∀ s q (f : Ans × σ → ℝ), (∀ a, bad a.2 → f a = 0) → (O s q).E f = (O' s q).E f)
    {f : Bool × σ → ℝ} (hf : ∀ a, bad a.2 → f a = 0) (N : ℕ) :
    ∀ s hist, (playS A O N s hist).E f = (playS A O' N s hist).E f := by
  induction N with
  | zero => intro s hist; simp only [playS]
  | succ N ih =>
    intro s hist
    simp only [playS, E_bind]
    refine E_congr _ fun o => ?_
    cases o with
    | none => simp only [Option.elim_none]
    | some q =>
      simp only [Option.elim_some, E_bind, ih]
      exact h s q _ fun a b => playS_keep A k hf N _ _ b

/-- identical until bad -/
theorem adv_bad {p q : Law (Bool × σ)} {bad : σ → Prop}
    (h : ∀ f : Bool × σ → ℝ, (∀ a, bad a.2 → f a = 0) → p.E f = q.E f) :
    adv (p.map Prod.fst) (q.map Prod.fst) ≤ p.Pr fun a => bad a.2 := by
  have a := h (fun a => if bad a.2 then 0 else 1) fun a b => if_pos b
  have b := h (fun a => if bad a.2 then 0 else if a.1 = true then 1 else 0) fun a b => if_pos b
  have c : ∀ r : Law (Bool × σ), (r.E fun a => if bad a.2 then 0 else if a.1 = true then 1 else 0) ≤ (r.map Prod.fst).w true ∧
      (r.map Prod.fst).w true + (r.E fun a => if bad a.2 then 0 else 1)
        ≤ (r.E fun a => if bad a.2 then 0 else if a.1 = true then 1 else 0) + 1 ∧
      (r.Pr fun a => bad a.2) + (r.E fun a => if bad a.2 then 0 else 1) = 1 := fun r => by
    rw [w_map, Pr, Pr, ← E_add, ← E_add]
    refine ⟨E_mono _ fun a => by split_ifs <;> norm_num, ?_,
      (E_congr _ fun a => by split_ifs <;> norm_num).trans (E_const r 1)⟩
    rw [← sub_le_iff_le_add', ← E_sub]
    exact E_le _ fun a => by split_ifs <;> norm_num
  obtain ⟨p1, p2, p3⟩ := c p
  obtain ⟨q1, q2, q3⟩ := c q
  rw [adv, abs_le]
  constructor <;> linarith

theorem playS_dv' {O : σ → Req → Law (Ans × σ)} {O' : σ' → Req → Law (Ans × σ')} (g : σ → σ') (φ : σ → ℝ)
    (h0 : ∀ s, 0 ≤ φ s)
    (h : ∀ s q, DV ((O s q).map fun a => (a.1, g a.2)) (O' (g s) q) (φ s - (O s q).E fun a => φ a.2)) (N : ℕ) :
    ∀ s hist, DV ((playS A O N s hist).map Prod.fst) ((playS A O' N (g s) hist).map Prod.fst) (φ s) := by
  have bm : ∀ {α β γ : Type} (μ : Law α) (f : α → Law β) (g : β → γ), (μ.bind f).map g = μ.bind fun a => (f a).map g :=
    fun μ f g => ext_E fun _ => by simp
  induction N with
  | zero => intro s hist; simp only [playS, Reproofs.map_map]; exact (DV.refl _).mono (h0 s)
  | succ N ih =>
    intro s hist
    simp only [playS, bm]
    refine (DV.bindR _ (e := fun _ => φ s) fun o _ => ?_).mono (by simp)
    cases o with
    | none => simp only [Option.elim_none, Reproofs.map_map]; exact (DV.refl _).mono (h0 s)
    | some rq =>
      simp only [Option.elim_some, bm]
      exact ((h s rq).chain (e := fun a => φ a.2) fun a _ => ih _ _).mono (by simp)

variable {In Rc Ob : Type}
theorem releases_side (inn : Req → Law (Option In)) (bad : Req → Law Ans) (att : Req → In → Law Rc)
    (res : Req → Rc → Option Ob) (rel : Req → List Rc × Option Ob → Law Ans) (D : Req → Law Rc) {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ q i, (inn q).w (some i) ≠ 0 → DV (att q i) (D q) η) (cap N Q : ℕ) :
    adv ((releases A inn bad att res rel cap N Q).map Prod.fst)
      ((playS A (fun s q => (retry (D q) (res q) (min cap s)).bind fun r => (rel q r).map fun a => (a, s - r.1.length))
        N Q []).map Prod.fst)
      ≤ √(Q * η / 2) + (releases A inn bad att res rel cap N Q).Pr fun a => a.2.2 = true := by
  let H : ℕ × Bool → Req → Law (Ans × ℕ × Bool) := fun s q => (inn q).bind fun o =>
    (retry (o.elim (D q) (att q)) (res q) (min cap s.1)).bind fun r =>
      (rel q r).map fun a => (a, s.1 - r.1.length, o.elim true fun _ => s.2)
  have a : adv ((releases A inn bad att res rel cap N Q).map Prod.fst) ((playS A H N (Q, false) []).map Prod.fst)
      ≤ (releases A inn bad att res rel cap N Q).Pr fun a => a.2.2 = true := by
    refine adv_bad (bad := fun s : ℕ × Bool => s.2 = true) fun f hf => playS_same A (bad := fun s : ℕ × Bool => s.2 = true) (fun s q a b e => ?_)
      (fun s q f hf => ?_) hf N _ _
    · obtain ⟨o, -, e⟩ := supp_bind e
      obtain ⟨r, -, e⟩ := supp_bind e
      obtain ⟨x, -, rfl⟩ := supp_map e
      cases o <;> simp [b]
    · simp only [H, E_bind]
      refine E_congr _ fun o => ?_
      cases o with
      | none => simp only [Option.elim_none, E_map, hf (_, _, true) rfl, E_const]
      | some i => simp only [Option.elim_some, E_bind]
  have b := playS_dv' A (O := H) (O' := fun s q => (retry (D q) (res q) (min cap s)).bind fun r =>
      (rel q r).map fun a => (a, s - r.1.length)) Prod.fst (fun s => s.1 * η) (fun s => by positivity)
    (fun s q => by
      have c := DV.mix (inn q) fun o ho => (retry_pot (att := o.elim (D q) (att q)) (att' := D q) (ε := η) (by
        cases o with
        | none => exact (DV.refl _).mono h0
        | some i => exact h q i ho) (res q) cap s.1).bindL fun r => (rel q r).map fun a => (a, s.1 - r.1.length)
      convert c using 1
      · exact ext_E fun f => by simp only [H, E_map, E_bind]
      · simp only [H, E_map, E_bind, E_sub, E_const]) N (Q, false) []
  have c := abs_sub_le (((releases A inn bad att res rel cap N Q).map Prod.fst).w true)
    (((playS A H N (Q, false) []).map Prod.fst).w true)
  exact (c _).trans ((add_le_add a b.adv).trans (add_comm _ _).le)

theorem range_le {Td Tau : Type} [Finite Td] [Finite Tau] [Nonempty Tau] (Fn : Td → Tau) :
    ((unif Tau).Pr fun τ => ∃ td, Fn td = τ) ≤ Nat.card Td / Nat.card Tau := by
  have := Fintype.ofFinite Tau
  rw [Pr, E_unif, sum_boole]
  have := Fintype.ofFinite Td
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  gcongr
  refine le_trans (card_le_card (t := univ.image Fn) fun τ h => ?_) card_image_le
  simpa using h
end NodeHiding
