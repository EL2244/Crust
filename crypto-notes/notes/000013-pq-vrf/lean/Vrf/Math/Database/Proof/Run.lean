import Vrf.Math.Database.Proof.Plan
import Vrf.Math.Database.Proof.Cells
import Vrf.Math.Database.Proof.Whole
import Quantum.Proof.WalkTreeTie
/-! # The walk over a tree -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Finset Compressed Common.Walk
open scoped ENNReal
variable {X Y K B σ ι α C A : Type} [Fintype Y] [Nonempty Y] [Fintype C] {Γ : Game X Y K B σ ι} {e : C ↪ X} {F : Finset X}
  {S : Regs} {N : ℕ} {δ η : ℝ} {cost : σ → ℝ≥0∞} {E : σ → Entries X Y → Prop} {t : ℕ → σ → (DB C Y → ℝ) → ℝ}

/-- The result of a routine on the function g. -/
def valueOn [Zero A] (g : X → Y) : Prog (Call X K) (Call.Reply Y B) A → A
  | .ret a => a
  | .ask (.ask x) k => valueOn g (k (g x))
  | _ => 0
omit [Fintype Y] [Nonempty Y] in
theorem law_still [Zero A] (g : X → Y) {f : Prog (Call X K) (Call.Reply Y B) A} (hf : Law.Plain (· matches .ask _) f 1) (u) :
    lawWith (still Γ g) f u = .pure (valueOn g f, u) := by
  rcases plain_one hf with ⟨a, rfl⟩ | ⟨x, k, rfl⟩
  · rfl
  · exact PMF.pure_bind _ _
variable (Γ e) in
/-- The form of a tree, added over the functions on the cells. -/
def summed (T : Tree S (Call X K) (Call.Reply Y B) α) (φ : σ × Entries X Y → ℝ≥0∞) (Ψ : St S.Basis C Y) (u : σ × Entries X Y) : ℝ≥0∞ :=
  ∑ h, T.form (still Γ (full e (fun _ => none) h)) (fun _ => valueOn (full e (fun _ => none) h)) (fun r => φ r.2) (Ψ · h) u
variable (φ : σ × Entries X Y → ℝ≥0∞) (Ψ : St S.Basis C Y) (s : σ) (D : Entries X Y)
theorem summed_ret (a : α) (Rc) : summed Γ e (.ret a) φ Ψ (s, D) = φ (s, D) * .ofReal (whole (wts Rc Ψ)) := by
  simp only [summed, Tree.form, whole, wt, if_true, wts, sum_rho, Tie.nrm_eq_mass, ← mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _]
theorem summed_draw {β : Type} (p : PMF β) (k : β → Tree S (Call X K) (Call.Reply Y B) α) :
    summed Γ e (.draw p k) φ Ψ (s, D) = ∑' b, p b * summed Γ e (k b) φ Ψ (s, D) := by
  simp only [summed, Tree.form, mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
theorem summed_step (c : K) (k : B → Tree S (Call X K) (Call.Reply Y B) α) :
    summed Γ e (.ask (.step c) k) φ Ψ (s, D) = ∑' b, Γ.draw s c b * summed Γ e (k b) φ Ψ (Γ.next s c b, D) := by
  simp only [summed, Tree.form, mul_sum, still, tsum_map_mul']
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
theorem summed_act (m op) (k : Fin (m + 1) → Tree S (Call X K) (Call.Reply Y B) α) :
    summed Γ e (.act m op k) φ Ψ (s, D) = ∑ o, summed Γ e (k o) φ (app (op o) Ψ) (s, D) := sum_comm
omit [Fintype Y] [Nonempty Y] [Fintype C] in
theorem cut_at (j : C) (v : Y) (h : C → Y) : (cut j v Ψ · h) = if h j = v then (Ψ · h) else 0 := by
  funext z; unfold cut; split_ifs <;> rfl
theorem summed_cut (j : C) (k : Y → Tree S (Call X K) (Call.Reply Y B) α) (u : Y → σ × Entries X Y) :
    ∑ v, summed Γ e (k v) φ (cut j v Ψ) (u v) = ∑ h, (k (h j)).form (still Γ (full e (fun _ => none) h))
      (fun _ => valueOn (full e (fun _ => none) h)) (fun r => φ r.2) (Ψ · h) (u (h j)) := by
  unfold summed
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single (h j) (fun v _ hv => by rw [cut_at, if_neg hv.symm, form_zero]) (by simp), cut_at, if_pos rfl]
theorem summed_ask (j : C) (k : Y → Tree S (Call X K) (Call.Reply Y B) α) :
    summed Γ e (.ask (.ask (e j)) k) φ Ψ (s, D) = ∑ v, summed Γ e (k v) φ (cut j v Ψ) (s, D) := by
  rw [summed_cut]
  simp only [summed, Tree.form, still, tsum_pure_mul', full_none e (T := fun _ => none) rfl]
theorem summed_look {Rc : DB C Y} (hA : Agrees Rc Ψ) (j : C) (k : Y → Tree S (Call X K) (Call.Reply Y B) α) :
    summed Γ e (.ask (.look (e j)) k) φ Ψ (s, ent e Rc) = ∑ v, summed Γ e (k v) φ (cut j v Ψ) (s, ent e (Rc.put j v)) := by
  rw [summed_cut]
  simp only [summed, Tree.form, still, tsum_pure_mul', full_none e (T := fun _ => none) rfl]
  refine sum_congr rfl fun h _ => ?_
  cases c : Rc j with
  | none => rw [ent_put c]
  | some v =>
    by_cases z : (Ψ · h) = 0
    · rw [z, form_zero, form_zero]
    obtain ⟨b, hb⟩ := Function.ne_iff.1 z
    rw [hA b h hb j v c, insert_eq_of_mem (mem_ent.2 ⟨j, rfl, c⟩), show Rc.put j v = Rc by simp [DB.put, ← c]]

variable (Γ e cost t) in
/-- x is bounded from the weights ρ with r queries to come. -/
abbrev Bound (x z : ℝ≥0∞) (r : ℕ) (s : σ) (ρ : DB C Y → ℝ) : Prop := Rel x (cost s * .ofReal (whole ρ)) z (won Γ e s ρ) (t r s ρ)
variable (P : Plan Γ N e E t) {s} {r n : ℕ}
include P
omit [Nonempty Y] in
theorem Plan.sum {O : Type} [Fintype O] {ρ : O → DB C Y → ℝ} {x z : O → ℝ≥0∞} (h0 : ∀ o D, 0 ≤ ρ o D)
    (h : ∀ o, Bound Γ e cost t (x o) (z o) r s (ρ o)) : Bound Γ e cost t (∑ o, x o) (∑ o, z o) r s fun D => ∑ o, ρ o D := by
  have := Rel.sum (fun o => wt_nonneg (h0 o) _) h (Real.sqrt_le_iff.1 (P.split O r s ρ h0)).2
  rwa [Bound, won, whole, wt_sum, wt_sum, ENNReal.ofReal_sum_of_nonneg fun o _ => wt_nonneg (h0 o) _, mul_sum]
omit [Nonempty Y] in
theorem Plan.back {ρ ρ' : DB C Y → ℝ} {x z : ℝ≥0∞} (h0 : ∀ D, 0 ≤ ρ D) (h0' : ∀ D, 0 ≤ ρ' D) (G : Gain ρ ρ') (few : Few n ρ)
    (hn : n < N) (h : Bound Γ e cost t x z r s ρ') : Bound Γ e cost t x z (r + 1) s ρ := by
  obtain ⟨d, hd, a, b⟩ := P.gain r s ρ ρ' n h0 G few hn
  rw [Bound, ← show whole ρ' = whole ρ from G.same]
  exact h.gain (wt_nonneg h0 _) (wt_nonneg h0' _) hd (P.nonneg ..) a b
/-- A layer is one query for each slot. -/
theorem Plan.layer (Rc : DB C Y) (val : (C → Y) → S.X → S.V) (hv : ∀ x, OneCell (val · x)) (l : Finset (Fin S.K))
    (few : Few n (wts Rc Ψ)) (hn : n + l.card ≤ N) : Few (n + l.card) (wts Rc fun z h => shift l (val h) (Ψ · h) z) ∧
      ∀ r x z, Bound Γ e cost t x z r s (wts Rc fun z h => shift l (val h) (Ψ · h) z) → Bound Γ e cost t x z (r + l.card) s (wts Rc Ψ) := by
  induction l using Finset.induction_on with
  | empty => exact ⟨few, fun _ _ _ h => h⟩
  | insert i l hi ih =>
    rw [card_insert_of_notMem hi] at hn ⊢
    obtain ⟨a, b⟩ := ih (by omega)
    have G := gain_slot Rc (fun z h => shift l (val h) (Ψ · h) z) i val hv
    have q : (fun z h => shift (insert i l) (val h) (Ψ · h) z) =
        fun z h => shift {i} (val h) (fun z => shift l (val h) (Ψ · h) z) z := by
      funext z h
      refine congrArg (Ψ · h) (Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl))
      by_cases c1 : c = i
      · simp [c1, hi]
      · simp [c1]
    rw [q]
    refine ⟨G.few _ a, fun r x z h => ?_⟩
    rw [show r + (l.card + 1) = r + 1 + l.card by omega]
    exact b _ x z (P.back (rho_nonneg _ _) (rho_nonneg _ _) G a (by omega) h)
theorem Plan.run (ok : Γ.Priced N δ η cost) (hF : ∀ x ∈ F, ∃ j, e j = x) (T : Tree S (Call X K) (Call.Reply Y B) α)
    (hT : TreeIn F T) {q d c : ℕ} (cap : T.Caps (fun c => !c matches .step _) (Law.Plain (· matches .ask _) · 1) q d c)
    (hr : q + c ≤ r) (Rc : DB C Y) (hA : Agrees Rc Ψ) (few : Few n (wts Rc Ψ)) (hn : n + r ≤ N) :
    Bound Γ e cost t (summed Γ e T (fun u => if E u.1 u.2 then 1 else 0) Ψ (s, ent e Rc))
      (summed Γ e T (fun u => cost u.1) Ψ (s, ent e Rc)) r s (wts Rc Ψ) := by
  induction T generalizing Ψ s r n q d c Rc with
  | ret a =>
    rw [summed_ret _ _ _ _ _ Rc, summed_ret _ _ _ _ _ Rc]
    refine Rel.last (wt_nonneg (rho_nonneg _ _) _) ?_ le_rfl
    split_ifs with h
    · rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.1 (P.last r s Rc _ (rho_nonneg _ _) (within_of_rho hA) h)).2
    · simp
  | draw p k ih =>
    rw [summed_draw, summed_draw]
    exact Rel.avg p (fun b hb => ih b Ψ (hT b) (cap b hb) hr Rc hA few hn) (tsum_const ..).ge
      (by rw [tsum_const, tsum_const])
  | ask x k ih =>
    have keep (j v) : Agrees Rc (cut j v Ψ) := fun b h hb => hA b h fun z => hb (by simp [cut, z])
    cases x with
    | ask x =>
      obtain ⟨j, rfl⟩ := hF x hT.1
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have : 1 ≤ c := cap.1; omega⟩
      have G := gain_ask Rc j Ψ
      rw [summed_ask, summed_ask]
      exact P.back (rho_nonneg _ _) (fun _ => sum_nonneg fun _ _ => rho_nonneg ..) G few (by omega)
        (P.sum (fun _ => rho_nonneg _ _) fun v => ih v _ (hT.2 v) (cap.2 v) (by have : 1 ≤ c := cap.1; simp; omega) Rc (keep j v)
          ((G.few _ few).part (fun _ => rho_nonneg _ _) v) (by omega))
    | look x =>
      obtain ⟨j, rfl⟩ := hF x hT.1
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have : 1 ≤ c := cap.1; omega⟩
      have G := gain_look Rc j Ψ
      rw [summed_look _ _ _ hA, summed_look _ _ _ hA]
      refine P.back (rho_nonneg _ _) (fun _ => sum_nonneg fun _ _ => rho_nonneg ..) G few (by omega)
        (P.sum (fun _ => rho_nonneg _ _) fun v => ih v _ (hT.2 v) (cap.2 v) (by have : 1 ≤ c := cap.1; simp; omega) _
          (fun b h hb i u hi => ?_) ((G.few _ few).part (fun _ => rho_nonneg _ _) v) (by omega))
      by_cases a : i = j
      · subst a
        have : h i = v := by by_contra z; exact hb (by simp [cut, z])
        simpa [DB.put, this] using hi
      · exact keep j v b h hb i u (by simpa [DB.put, a] using hi)
    | step x =>
      rw [summed_step, summed_step]
      refine Rel.avg _ (c' := fun b => cost (Γ.next s x b) * _) (fun b _ => ?_) ?_ (won_step (rho_nonneg _ _) few s ok (by omega) x)
      · rw [← P.step r s _ n x b few (by omega)]
        exact ih b Ψ (hT.2 b) (cap.2 b) hr Rc hA few hn
      · simp only [← mul_assoc, ENNReal.tsum_mul_right]
        exact mul_le_mul_left (ok.rises s x) _
  | act m op k ih =>
    have q : wts Rc Ψ = fun D => ∑ o, wts Rc (app (op o) Ψ) D := funext fun D => (wts_act op cap.1 Ψ D).symm
    rw [summed_act, summed_act, q]
    rw [q] at few
    refine P.sum (fun _ => rho_nonneg _ _) fun o => ih o _ (hT o) (cap.2 o) hr Rc (fun b h hb => ?_)
      (few.part (fun _ => rho_nonneg _ _) o) hn
    by_cases z : (Ψ · h) = 0
    · exact (hb (by simp [app, z])).elim
    · obtain ⟨b', hb'⟩ := Function.ne_iff.1 z
      exact hA b' h hb'
  | layer l f k ih =>
    have c1 : l.card ≤ q := cap.2.1
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + l.card := ⟨r - l.card, by omega⟩
    obtain ⟨a, b⟩ := P.layer (cost := cost) (s := s) Ψ Rc (fun h x => valueOn (full e (fun _ => none) h) (f x)) (fun x => by
      have i := hT.1 x
      rcases plain_one (cap.1 x) with ⟨a, c⟩ | ⟨y, g, c⟩ <;> rw [c] at i ⊢
      · exact .inl ⟨a, fun _ => rfl⟩
      · obtain ⟨j, rfl⟩ := hF y i.1
        exact .inr ⟨j, g, fun h => congrArg g (full_none e rfl h)⟩) l few (by omega)
    exact b r _ _ (ih _ hT.2 cap.2.2.2 (by omega) Rc (fun z h hb => hA _ h hb) a (by omega))
end Vrf.Database
