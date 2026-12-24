import NodeHiding.LazyDraws
import NodeHiding.UnseenInnerSteps
/-! the ideal game as a table -/
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
variable {P V Rq Rq' Rc Out I₁ I₂ I J D₁ D₂ Pt D : Type}

theorem E_updM [Fintype I] {M : Law D} (i : I) (f : (I → D) → ℝ) :
    (pi fun _ : I => M).E f = M.E fun d => (pi fun _ : I => M).E fun F => f (Function.update F i d) := by
  rw [resample _ (fun j => j = i), ← E_pi_coord (fun _ : I => M) i]
  refine E_congr _ fun x => E_congr _ fun y => congrArg f ?_
  funext j; by_cases c : j = i
  · subst c; simp
  · simp [c]

section
variable [Fintype I₁] [Fintype I₂] (M₁ : Law D₁) (M₂ : Law D₂)
theorem lz2_tabM (h : P → V) (k₁ : Rq → I₁) (k₂ : Rq → I₂) (att : Rq → D₁ → D₂ → Rc)
    (hk : ∀ q q', k₂ q = k₂ q' → k₁ q = k₁ q' ∧ att q = att q') (f : Out → ℝ) (A : Adv P V Rq Rc Out) :
    ∀ l : List (Rq × D₁ × Rc), ((pi fun _ : I₁ => M₁).E fun F₁ => (pi fun _ : I₂ => M₂).E fun F₂ => f (A.eval h fun q =>
      (look k₂ q l).elim (att q ((look k₁ q l).elim (F₁ (k₁ q)) Prod.fst) (F₂ (k₂ q))) Prod.snd))
      = (lz2 h k₂ (orc (fun _ => True) k₁ (fun _ => M₁) fun q d => M₂.map (att q d)) A l).E f := by
  induction A with
  | done o => intro l; simp [eval, lz2]
  | call x k ih => intro l; simpa only [eval, lz2] using ih _ l
  | req q k ih =>
    intro l
    simp only [eval, lz2]
    cases c : look k₂ q l with
    | some e => simp only [Option.elim_some, ← ih]
    | none =>
      simp only [Option.elim_none, orc, if_true, E_bind, E_map]
      simp only [← ih]
      have key : ∀ (d₁ : D₁) (F₁ F₁' : I₁ → D₁), (look k₁ q l).elim (F₁' (k₁ q)) Prod.fst = d₁ →
          (∀ i, i ≠ k₁ q → F₁' i = F₁ i) →
          ((pi fun _ : I₂ => M₂).E fun F₂ => f ((k (att q ((look k₁ q l).elim (F₁' (k₁ q)) Prod.fst) (F₂ (k₂ q)))).eval h
            fun q => (look k₂ q l).elim (att q ((look k₁ q l).elim (F₁' (k₁ q)) Prod.fst) (F₂ (k₂ q))) Prod.snd))
          = M₂.E fun d₂ => (pi fun _ : I₂ => M₂).E fun F₂ => f ((k (att q d₁ d₂)).eval h fun q' =>
            (look k₂ q' ((q, d₁, att q d₁ d₂) :: l)).elim (att q' ((look k₁ q' ((q, d₁, att q d₁ d₂) :: l)).elim
              (F₁ (k₁ q')) Prod.fst) (F₂ (k₂ q'))) Prod.snd) := fun d₁ F₁ F₁' e1 e2 => by
        rw [E_updM (k₂ q)]
        refine E_congr _ fun d₂ => E_congr _ fun F₂ => ?_
        simp only [Function.update_self, e1]
        congr 2; funext q'
        by_cases e : k₂ q = k₂ q'
        · obtain ⟨a, b⟩ := hk _ _ e
          simp [look, ← e, ← look_congr k₂ e, ← look_congr k₁ a, c, ← a, ← b, e1]
        · by_cases a : k₁ q = k₁ q'
          · simp [look, e, Function.update_of_ne (Ne.symm e), ← look_congr k₁ a, ← a, e1]
          · simp [look, e, Function.update_of_ne (Ne.symm e), a, e2 _ (Ne.symm a)]
      cases c1 : look k₁ q l with
      | some e =>
        simp only [Option.elim_some, E_ret]
        rw [E_comm M₂]
        refine E_congr _ fun F₁ => ?_
        simpa only [c1, Option.elim_some] using key e.1 F₁ F₁ (by simp [c1]) fun _ _ => rfl
      | none =>
        simp only [Option.elim_none]
        rw [E_updM (k₁ q)]
        refine E_congr _ fun d₁ => ?_
        rw [E_comm M₂]
        refine E_congr _ fun F₁ => ?_
        simpa only [c1, Option.elim_none] using key d₁ F₁ (Function.update F₁ (k₁ q) d₁) (by simp [c1])
          fun i n => Function.update_of_ne n _ _

end

theorem dv_w {p q : Law Out} {e : ℝ} (h : DV p q e) (a : Out) : |p.w a - q.w a| ≤ √(e / 2) := by
  rw [w_eq, w_eq]
  exact h.pinsker _ (fun b => by split_ifs <;> norm_num) fun b => by split_ifs <;> norm_num

theorem dv_zero {p q : Law Out} (h : DV p q 0) : p = q := by
  ext a; simpa [sub_eq_zero] using dv_w h a

/-- one law of tables serves every adversary -/
theorem ideal_tab [Finite I] [Finite J] (sl : I → Prop) (L₁ : I → Law Pt) (L₂ : I → Pt → Law Rc)
    (hs : ∀ i, ¬ sl i → ∃ p, L₁ i = ret p) : ∃ ν : Law (I × J → Rc), ∀ (Rq Out : Type) (h : P → V) (s : Rq → I × J)
      (A : Adv P V Rq Rc Out) (n : ℕ), A.Reqs n → (ν.map fun F => A.eval h fun q => F (s q)) =
      lz2 h s (orc (fun q => sl (s q).1) (fun q => (s q).1) (fun q => L₁ (s q).1) fun q => L₂ (s q).1) A [] := by
  have := Fintype.ofFinite I; have := Fintype.ofFinite J
  choose p₀ hp using fun i => exists_w (L₁ i)
  let pt := fun (i : I) (d : I → Pt) => (if c : d i ∈ (L₁ i).w.support then ⟨d i, c⟩
    else ⟨p₀ i, Finsupp.mem_support_iff.mpr (hp i)⟩ : (L₁ i).w.support)
  let M := pi fun x : Σ i, (L₁ i).w.support => L₂ x.1 x.2
  refine ⟨(pi fun _ : I => pi L₁).bind fun F₁ => (pi fun _ : I × J => M).map
    fun F₂ j => F₂ j ⟨j.1, pt j.1 (F₁ j.1)⟩, fun Rq Out h s A n hn => dv_zero ?_⟩
  have := lz2_dv h (fun q => sl (s q).1) (fun q => (s q).1) s (pi L₁)
    (fun q d => M.map fun d' => d' ⟨(s q).1, pt (s q).1 d⟩)
    (fun q => L₁ (s q).1) (fun q => L₂ (s q).1) (fun q d => pt (s q).1 d) le_rfl le_rfl
    (fun q q' e => by rw [e]) (fun q q' e => by rw [e]) (fun q => ?_) (fun q d => ?_)
    (fun q d c => ?_) A n [] hn
  · rw [add_zero, mul_zero] at this
    convert this using 1
    · refine ext_E fun f => ?_
      simp only [E_map, E_bind]
      exact lz2_tabM _ _ h (fun q => (s q).1) s
        (fun q d (d' : (Σ i, (L₁ i).w.support) → Rc) => d' ⟨(s q).1, pt (s q).1 d⟩)
        (fun q q' e => by rw [e]; exact ⟨rfl, rfl⟩) f A []
    · rfl
  · convert DV.refl _ using 1
    refine ext_E fun f => ?_
    rw [E_map]
    refine Eq.trans (E_congr' _ fun a c => ?_) (E_pi_coord L₁ (s q).1 fun a => f (if c : a ∈ (L₁ (s q).1).w.support
      then ⟨a, c⟩ else ⟨p₀ _, Finsupp.mem_support_iff.mpr (hp _)⟩ : (L₁ (s q).1).w.support)).symm
    rw [dif_pos (Finsupp.mem_support_iff.mpr c)]
  · convert DV.refl _ using 1
    exact ext_E fun f => by rw [E_map, E_pi_coord (fun x : Σ i, (L₁ i).w.support => L₂ x.1 x.2)]
  · obtain ⟨p, e⟩ := hs _ c
    have := Finsupp.mem_support_iff.mp (pt (s q).1 d).2
    generalize (pt (s q).1 d).1 = a at *
    rw [e] at this ⊢; rw [supp_ret this]

theorem Runs.eval {m : Rq → Rq' → Prop} {sk} {H : Adv P V Rq Rc (Option Bool)} {A} (r : Runs m sk H A) (h : P → V)
    {a a'} (ha : ∀ q q', m q q' → a q = a' q') : H.eval h a = none ∨ H.eval h a = some (A.eval h a') := by
  induction r with
  | halt A => exact .inl rfl
  | done o => exact .inr rfl
  | call x k k' _ ih => exact ih _
  | req q q' k k' e _ ih => simp only [Adv.eval, ← ha _ _ e]; exact ih _
  | inner q k A _ _ ih => exact ih _

theorem halt_reqs (bad : Rq → Rq → Prop) (att : Rq → D → Rc) (A : Adv P V Rq Rc Out) :
    ∀ l n, A.Reqs n → (halt bad att A l).Reqs n := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro l n h y; exact ih y l n (h y)
  | req q k ih =>
    intro l n h; simp only [halt]; split_ifs
    · trivial
    · exact ⟨h.1, fun d => ih _ _ _ (h.2 _)⟩

theorem adv_of {p q : Law Bool} {c : ℝ} (h : ∀ b, p.w b ≤ q.w b + c) : adv p q ≤ c := by
  have t : ∀ p : Law Bool, p.w true + p.w false = 1 := fun p => by
    have := E_fin p fun _ => 1
    simpa using this.symm
  have := t p; have := t q; have := h true; have := h false
  unfold adv; rw [abs_le]; constructor <;> linarith
end NodeHiding
