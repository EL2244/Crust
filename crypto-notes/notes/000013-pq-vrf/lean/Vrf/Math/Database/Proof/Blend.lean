import Vrf.Math.Database.Proof.Top
/-! # The database lemma for a blend of properties

A hidden uniform ω picks the property. No step raises the share of the ω whose property holds, so a record that has all of
them is as rare as the share at the start allows. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Finset Compressed Common.Walk MeasureTheory
open scoped ENNReal
variable {X Y K B σ ι α C Ω : Type} [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Ω] [Nonempty Ω] (Γ : Game X Y K B σ ι)
  (ev : Ω → σ → Entries X Y → Prop) {e : C ↪ X} {F : Finset X} {S : Regs} {N : ℕ} {δ c l : ℝ}
def share (s : σ) (D : Entries X Y) : ℝ≥0∞ := (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ ω, if ev ω s D then 1 else 0
structure Blend (N : ℕ) (δ c : ℝ) : Prop where
  grows : ∀ ω s D D', Table D' → D ⊆ D' → ev ω s D → ev ω s D'
  rare : ∀ ω s D x, Fresh N D x → ¬ ev ω s D → Textbook.pr (unif Y) (fun y => ev ω s (insert (x, y) D)) ≤ δ
  step : ∀ s D k, Table D → ∑' b, Γ.draw s k b * share ev (Γ.next s k b) D ≤ share ev s D
  first : ∀ s ∈ Γ.start.support, share ev s ∅ ≤ .ofReal c
variable (e) in
def mix (s : σ) (ρ : DB C Y → ℝ) : ℝ := ∑ ω, (Fintype.card Ω : ℝ)⁻¹ * wt (fun D => ev ω s (ent e D)) ρ
variable (e δ) in
abbrev Held (x : ℝ≥0∞) (r : ℕ) (s : σ) (ρ : DB C Y → ℝ) : Prop := Rel x 0 0 (mix ev e s ρ) (r * (2 * √δ * √(whole ρ)))
variable {Γ ev} {s : σ} {ρ ρ' : DB C Y → ℝ} {r n : ℕ}
omit [Nonempty Y] [Nonempty Ω] in
theorem mix_nonneg (h0 : ∀ D, 0 ≤ ρ D) : 0 ≤ mix ev e s ρ := sum_nonneg fun _ _ => mul_nonneg (by positivity) (wt_nonneg h0 _)
omit [Nonempty Y] in
theorem mix_eq (h0 : ∀ D, 0 ≤ ρ D) : .ofReal (mix ev e s ρ) = ∑ D, share ev s (ent e D) * .ofReal (ρ D) := by
  have q (A : DB C Y → Prop) : ENNReal.ofReal (wt A ρ) = ∑ D, (if A D then 1 else 0) * .ofReal (ρ D) := by
    rw [wt, ENNReal.ofReal_sum_of_nonneg fun D _ => by split_ifs; exacts [h0 D, le_rfl]]
    exact sum_congr rfl fun D _ => by split_ifs <;> simp
  rw [mix, ← mul_sum, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => wt_nonneg h0 _,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  simp only [q, share]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun D _ => by rw [← sum_mul, ← mul_assoc]
omit [Nonempty Y] in
theorem mix_same (w : ℝ) : ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ * w = w := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
omit [Nonempty Y] [Nonempty Ω] in
theorem Held.sum {O : Type} [Fintype O] {ρ : O → DB C Y → ℝ} {x : O → ℝ≥0∞} (h0 : ∀ o D, 0 ≤ ρ o D)
    (h : ∀ o, Held ev e δ (x o) r s (ρ o)) : Held ev e δ (∑ o, x o) r s fun D => ∑ o, ρ o D := by
  have u : Under (fun o => r * (2 * √δ * √(whole (ρ o)))) (r * (2 * √δ * √(whole fun D => ∑ o, ρ o D))) := by
    refine (Under.mul (by positivity) ?_).mul (Nat.cast_nonneg r)
    rw [whole, wt_sum]; exact under_root fun o => wt_nonneg (h0 o) _
  have := Rel.sum (fun o => mix_nonneg (h0 o)) h (Real.sqrt_le_iff.1 u).2
  rw [sum_const_zero] at this
  convert this using 1
  simp only [mix, wt_sum, mul_sum]; exact sum_comm
variable (ok : Blend Γ ev N δ c)
include ok
theorem Blend.back {x : ℝ≥0∞} (h0 : ∀ D, 0 ≤ ρ D) (h0' : ∀ D, 0 ≤ ρ' D) (G : Gain ρ ρ') (few : Few n ρ) (hn : n < N)
    (h : Held ev e δ x r s ρ') : Held ev e δ x (r + 1) s ρ := by
  refine h.gain (d := 2 * √δ * √(whole ρ)) (mix_nonneg h0) (mix_nonneg h0') (by positivity) (by positivity) ?_
    (by rw [show whole ρ' = whole ρ from G.same]; push_cast; linarith)
  have k : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := by positivity
  have := root_sum (x' := fun ω => (Fintype.card Ω : ℝ)⁻¹ * wt (fun D => ev ω s (ent e D)) ρ') (z := fun _ => 0) (c := 2 * √δ)
    (by positivity) (fun ω => mul_nonneg k (wt_nonneg h0 fun D => ev ω s (ent e D)))
    (fun _ => mul_nonneg k (wt_nonneg h0 fun _ => True)) (fun _ => le_rfl) fun ω => by
      have := G.root n (fun D => ev ω s (ent e D)) (fun _ => True) (fun _ => False) δ few fun E j hE m => by
        by_cases a : ev ω s (ent e E)
        · exact .inl ⟨a, fun u => ok.grows ω s _ _ (ent_table (E.put j u)) (by rw [ent_put hE]; exact subset_insert _ _) a⟩
        refine .inr (.inr (.inr ⟨a, trivial, fun _ => trivial, ?_⟩))
        simp only [chance_eq_pr, ent_put hE]
        exact ok.rare ω s _ _ (ent_fresh hE m hn) a
      rw [show wt (fun _ => False) ρ = 0 by simp [wt]] at this
      simp only [Real.sqrt_mul k, Real.sqrt_zero] at this ⊢
      nlinarith [mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (Fintype.card Ω : ℝ)⁻¹)]
  rwa [mix_same, sum_const_zero, Real.sqrt_zero, add_zero] at this
theorem Blend.layer (Ψ : St S.Basis C Y) (Rc : DB C Y) (val : (C → Y) → S.X → S.V) (hv : ∀ x, OneCell (val · x)) (l : Finset (Fin S.K))
    (few : Few n (wts Rc Ψ)) (hn : n + l.card ≤ N) : Few (n + l.card) (wts Rc fun z h => shift l (val h) (Ψ · h) z) ∧
      ∀ r x, Held ev e δ x r s (wts Rc fun z h => shift l (val h) (Ψ · h) z) → Held ev e δ x (r + l.card) s (wts Rc Ψ) := by
  induction l using Finset.induction_on with
  | empty => exact ⟨few, fun _ _ h => h⟩
  | insert i l hi ih =>
    rw [card_insert_of_notMem hi] at hn ⊢
    obtain ⟨a, b⟩ := ih (by omega)
    have G := gain_slot Rc (fun z h => shift l (val h) (Ψ · h) z) i val hv
    have q : (fun z h => shift (insert i l) (val h) (Ψ · h) z) =
        fun z h => shift {i} (val h) (fun z => shift l (val h) (Ψ · h) z) z := by
      funext z h
      refine congrArg (Ψ · h) (Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl))
      by_cases c1 : c = i <;> simp [c1, hi]
    rw [q]
    refine ⟨G.few _ a, fun r x h => ?_⟩
    rw [show r + (l.card + 1) = r + 1 + l.card by omega]
    exact b _ x (ok.back (rho_nonneg _ _) (rho_nonneg _ _) G a (by omega) h)
variable {E : σ → Entries X Y → Prop} (hE : ∀ s D, E s D → ∀ ω, ev ω s D)
include hE
theorem Blend.run (Ψ : St S.Basis C Y) (hF : ∀ x ∈ F, ∃ j, e j = x) (T : Tree S (Call X K) (Call.Reply Y B) α)
    (hT : TreeIn F T) {q d c : ℕ} (cap : T.Caps (fun c => !c matches .step _) (Law.Plain (· matches .ask _) · 1) q d c)
    (hr : q + c ≤ r) (Rc : DB C Y) (hA : Agrees Rc Ψ) (few : Few n (wts Rc Ψ)) (hn : n + r ≤ N) :
    Held ev e δ (summed Γ e T (fun u => if E u.1 u.2 then 1 else 0) Ψ (s, ent e Rc)) r s (wts Rc Ψ) := by
  induction T generalizing Ψ s r n q d c Rc with
  | ret a =>
    rw [summed_ret _ _ _ _ _ Rc]
    refine Rel.last (mix_nonneg (rho_nonneg _ _)) ?_ le_rfl
    split_ifs with h
    · rw [one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.1 (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt ?_) (by positivity))).2
      rw [← mix_same (Ω := Ω) (whole _)]
      exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (wt_mono (rho_nonneg _ _) fun D z _ =>
        ok.grows ω s _ _ (ent_table D) (ent_mono (within_of_rho hA D z)) (hE _ _ h ω)) (by positivity)
    · simp
  | draw p k ih =>
    rw [summed_draw]
    simpa using Rel.avg p (c := 0) (fun b hb => ih b Ψ (hT b) (cap b hb) hr Rc hA few hn) zero_le (by rw [tsum_const, tsum_const])
  | ask x k ih =>
    have keep (j v) : Agrees Rc (cut j v Ψ) := fun b h hb => hA b h fun z => hb (by simp [cut, z])
    cases x with
    | ask x =>
      obtain ⟨j, rfl⟩ := hF x hT.1
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have : 1 ≤ c := cap.1; omega⟩
      have G := gain_ask Rc j Ψ
      rw [summed_ask]
      exact ok.back (rho_nonneg _ _) (fun _ => sum_nonneg fun _ _ => rho_nonneg ..) G few (by omega)
        (Held.sum (fun _ => rho_nonneg _ _) fun v => ih v _ (hT.2 v) (cap.2 v) (by have : 1 ≤ c := cap.1; simp; omega) Rc (keep j v)
          ((G.few _ few).part (fun _ => rho_nonneg _ _) v) (by omega))
    | look x =>
      obtain ⟨j, rfl⟩ := hF x hT.1
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have : 1 ≤ c := cap.1; omega⟩
      have G := gain_look Rc j Ψ
      rw [summed_look _ _ _ hA]
      refine ok.back (rho_nonneg _ _) (fun _ => sum_nonneg fun _ _ => rho_nonneg ..) G few (by omega)
        (Held.sum (fun _ => rho_nonneg _ _) fun v => ih v _ (hT.2 v) (cap.2 v) (by have : 1 ≤ c := cap.1; simp; omega) _
          (fun b h hb i u hi => ?_) ((G.few _ few).part (fun _ => rho_nonneg _ _) v) (by omega))
      by_cases a : i = j
      · subst a
        have : h i = v := by by_contra z; exact hb (by simp [cut, z])
        simpa [DB.put, this] using hi
      · exact keep j v b h hb i u (by simpa [DB.put, a] using hi)
    | step x =>
      rw [summed_step]
      have := Rel.avg (Γ.draw s x) (c := 0) (w := mix ev e s (wts Rc Ψ))
        (fun b _ => ih b (s := Γ.next s x b) Ψ (hT.2 b) (cap.2 b) hr Rc hA few hn) zero_le (by
          simp only [mix_eq (rho_nonneg _ _), mul_zero, tsum_zero, add_zero, mul_sum, ← mul_assoc]
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact sum_le_sum fun D _ => by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (ok.step s _ x (ent_table D)) _)
      simpa using this
  | act m op k ih =>
    have q : wts Rc Ψ = fun D => ∑ o, wts Rc (app (op o) Ψ) D := funext fun D => (wts_act op cap.1 Ψ D).symm
    rw [summed_act, q]
    rw [q] at few
    refine Held.sum (fun _ => rho_nonneg _ _) fun o => ih o _ (hT o) (cap.2 o) hr Rc (fun b h hb => ?_)
      (few.part (fun _ => rho_nonneg _ _) o) hn
    by_cases z : (Ψ · h) = 0
    · exact (hb (by simp [app, z])).elim
    · obtain ⟨b', hb'⟩ := Function.ne_iff.1 z
      exact hA b' h hb'
  | layer l f k ih =>
    have c1 : l.card ≤ q := cap.2.1
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + l.card := ⟨r - l.card, by omega⟩
    obtain ⟨a, b⟩ := ok.layer (e := e) (s := s) Ψ Rc (fun h x => valueOn (full e (fun _ => none) h) (f x)) (fun x => by
      have i := hT.1 x
      rcases plain_one (cap.1 x) with ⟨a, c⟩ | ⟨y, g, c⟩ <;> rw [c] at i ⊢
      · exact .inl ⟨a, fun _ => rfl⟩
      · obtain ⟨j, rfl⟩ := hF y i.1
        exact .inr ⟨j, g, fun h => congrArg g (full_none e rfl h)⟩) l few (by omega)
    exact b r _ (ih _ hT.2 cap.2.2.2 (by omega) Rc (fun z h hb => hA _ h hb) a (by omega))
theorem Blend.cells (hl : 0 < l) (hs : s ∈ Γ.start.support) (e : C ↪ X) (hF : ∀ x ∈ F, ∃ j, e j = x)
    (T : Tree S (Call X K) (Call.Reply Y B) α) (hT : TreeIn F T) {q d n : ℕ}
    (cap : T.Caps (fun c => !c matches .step _) (Law.Plain (· matches .ask _) · 1) q d n) (hr : q + n ≤ N) {ψ} (hψ : mass ψ = 1) :
    mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (mark E) ≤
      .ofReal (1 + l) * .ofReal c + .ofReal ((1 + 1 / l) * (N * (2 * √δ)) ^ 2) := by
  have tie (φ : σ × Entries X Y → ℝ≥0∞) : Fintype.card (C → Y) * mean (seen Γ) (T.shadow ψ) (fun _ => none, s, ∅) (fun r => φ r.2.2) =
      summed Γ e T φ (start ψ) (s, ∅) := (lazy_whole Γ e hF (fun r => φ r.2) _ (inside_shadow T hT ψ) _ s ∅).trans
    (sum_congr rfl fun h _ => mean_eq_form _ _ _ cap (fun f u hf => law_still _ hf u) hψ _)
  have e0 : ent e (fun _ => none : DB C Y) = ∅ := by simp [ent, entries]
  have sup (D) (h : wts (fun _ => none : DB C Y) (start ψ) D ≠ 0) : D = fun _ => none := start_rho ψ D h
  have run := (ok.run hE (start ψ) (s := s) (n := 0) hF T hT cap hr (fun _ => none) (fun _ _ _ _ _ => nofun)
    (fun D h => by simp [sup D h, entries]) (by omega)).2 l hl
  have all : whole (wts (fun _ => none : DB C Y) (start ψ)) = Fintype.card (C → Y) := by
    simp only [whole, wt, if_true, wts, sum_rho, Tie.nrm_eq_mass, start]
    simp [show (mass fun z => ψ z) = 1 from hψ]
  have w0 : .ofReal (mix ev e s (wts (fun _ => none : DB C Y) (start ψ))) ≤ Fintype.card (C → Y) * ENNReal.ofReal c := by
    rw [mix_eq (rho_nonneg _ _), ← ENNReal.ofReal_natCast, ← all, whole, wt, ENNReal.ofReal_sum_of_nonneg fun D _ => by
      rw [if_pos trivial]; exact rho_nonneg _ _ D, sum_mul]
    refine sum_le_sum fun D _ => ?_
    by_cases z : wts (fun _ => none : DB C Y) (start ψ) D = 0
    · simp [z]
    · rw [if_pos trivial, mul_comm, sup D z, e0]; exact mul_le_mul_right (ok.first s hs) _
  rw [mul_zero, add_zero, add_zero, e0, ← tie, all, ← mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at run
  refine (ENNReal.mul_le_mul_iff_right (a := Fintype.card (C → Y)) (by simp) (by simp)).1 (run.trans ?_)
  rw [mul_add (Fintype.card (C → Y) : ℝ≥0∞), mul_left_comm (Fintype.card (C → Y) : ℝ≥0∞)]
  refine add_le_add (mul_le_mul_right w0 _) (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
omit [Fintype C] in
/-- **The quantum bound.** Each of N queries adds at most 2√δ to the root of the share. -/
theorem Blend.quantum {Q : Type} {R : Q → Type} (A : Attacker Unit Q R α) {o} {q d h n : ℕ} (hA : A.Caps o 1 q d h) (hN : q + h + n ≤ N)
    (H : σ → Relay R (Call.Reply (X := X) (K := K) Y B))
    (hH : ∀ s, (H s).Fits o (· matches .ask _) (fun c => !c matches .step _) (A.shadow ()) 1 n) (hc : 0 ≤ c) :
    chance Γ (fun s => (fun _ => ()) <$> (H s).run (A.shadow ())) E ≤ (N * (2 * √δ) + √c) ^ 2 := by
  rw [chance_eq]
  refine root_of_linear hc (by positivity) fun l hl => (weighted_le _ fun s hs => ?_).trans_eq (tsum_const ..)
  have : Nonempty α := nonempty_of_host (seen Γ) ((H s).run (A.shadow ())) (fun _ => none, s, ∅)
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := bridge _ _ _ _ _ A (H s) o _ _ 1 q d h (hH s).1 hA fun _ u => ⟨1, u⟩
  rw [(hm _ (seen Γ) _ _).2]
  refine (lintegral_mono fun g => ?_).trans_eq ((lintegral_const _).trans (by rw [measure_univ, mul_one]))
  have cap := bridgeCounts.2 _ _ _ _ _ _ _ _ _ _ (((hT g).1).mono (ok' := (Law.Plain (· matches .ask _) · 1)) ?_ le_rfl le_rfl le_rfl)
    ((hT g).2.2 _ n (hH s))
  · refine (stop_sup _ _ _ cap _ _).trans (iSup_le fun F => (mean_mono _ _ _ fun ⟨a, u⟩ => ?_).trans
      (ok.cells hE hl hs (Function.Embedding.subtype (· ∈ F)) (fun x h => ⟨⟨x, h⟩, rfl⟩) _ (stop_in _) (stop_caps _ cap) (by omega) hA.1))
    cases a
    exacts [zero_le, le_rfl]
  rintro _ ⟨f, u, v, hf, rfl⟩
  exact bridgeCounts.1 _ _ _ _ _ (H s) o _ 1 1 f u v (hH s).1 hf
end Vrf.Database
