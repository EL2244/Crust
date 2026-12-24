import MaskedHiding.SeedHops
/-! two levels of lazy draws -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
variable {P V Rq Rc Out I₁ I₂ I₁' I₂' D₁ D₂ Pt E : Type}

def lz2 (h : P → V) (k₂ : Rq → I₂) (O : List (Rq × E × Rc) → Rq → Law (E × Rc)) :
    Adv P V Rq Rc Out → List (Rq × E × Rc) → Law Out
  | .done o, _ => ret o
  | .call x k, l => lz2 h k₂ O (k (h x)) l
  | .req q k, l => (look k₂ q l).elim ((O l q).bind fun e => lz2 h k₂ O (k e.2) ((q, e) :: l))
      fun e => lz2 h k₂ O (k e.2) l

def orc (sl : Rq → Prop) (k₁ : Rq → I₁) (L₁ : Rq → Law E) (L₂ : Rq → E → Law Rc) (l : List (Rq × E × Rc)) (q : Rq) :
    Law (E × Rc) :=
  (if sl q then (look k₁ q l).elim (L₁ q) fun e => ret e.1 else L₁ q).bind fun p => (L₂ q p).map fun r => (p, r)

theorem lz2_pat (h : P → V) (sl) (k₁ : Rq → I₁) (k₂ : Rq → I₂) (k₁' : Rq → I₁') (k₂' : Rq → I₂')
    (L₁ : Rq → Law E) (L₂ : Rq → E → Law Rc) (A : Adv P V Rq Rc Out) : ∀ l l', (∀ q ∈ l.map Prod.fst, q ∈ l') →
    A.Always (fun q' q => (k₂ q' = k₂ q ↔ k₂' q' = k₂' q) ∧ (sl q → (k₁ q' = k₁ q ↔ k₁' q' = k₁' q))) l' →
    lz2 h k₂ (orc sl k₁ L₁ L₂) A l = lz2 h k₂' (orc sl k₁' L₁ L₂) A l := by
  induction A with
  | done o => intros; rfl
  | call x k ih => intro l l' s a; exact ih _ l l' s (a _)
  | req q k ih =>
    intro l l' s a
    have e : orc sl k₁ L₁ L₂ l q = orc sl k₁' L₁ L₂ l q := by
      unfold orc; split_ifs with c
      · rw [look_pat k₁ k₁' q l fun q' m => (a.1 q' (s q' m)).2 c]
      · rfl
    simp only [lz2, ← look_pat k₂ k₂' q l fun q' m => (a.1 q' (s q' m)).1, e]
    congr 1
    · congr 1; funext e
      exact ih _ _ (q :: l') (fun q' m => by
        simp only [List.map_cons, List.mem_cons] at m ⊢; exact m.imp_right (s q')) (a.2 _)
    · funext e; exact ih _ _ (q :: l') (fun q' m => List.mem_cons_of_mem _ (s q' m)) (a.2 _)

theorem look_map {I : Type} (k : Rq → I) (pt : Rq → D₁ → Pt) (hk : ∀ q q', k q = k q' → pt q = pt q') (q : Rq)
    (l : List (Rq × D₁ × Rc)) : look k q (l.map fun e => (e.1, pt e.1 e.2.1, e.2.2))
      = (look k q l).map fun e => (pt q e.1, e.2) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, look, ih]; split_ifs with c
    · simp [hk _ _ c]
    · rfl

theorem lz2_dv (h : P → V) (sl) (k₁ : Rq → I₁) (k₂ : Rq → I₂) (M₁ : Law D₁) (M₂ : Rq → D₁ → Law Rc)
    (L₁ : Rq → Law Pt) (L₂ : Rq → Pt → Law Rc) (pt : Rq → D₁ → Pt) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (h1 : ∀ q q', k₁ q = k₁ q' → pt q = pt q') (h2 : ∀ q q', k₂ q = k₂ q' → pt q = pt q')
    (hp : ∀ q, DV (M₁.map (pt q)) (L₁ q) a) (hr : ∀ q d, DV (M₂ q d) (L₂ q (pt q d)) b)
    (hs : ∀ q d, ¬ sl q → L₁ q = ret (pt q d)) (A : Adv P V Rq Rc Out) : ∀ (n : ℕ) l, A.Reqs n →
    DV (lz2 h k₂ (orc (fun _ => True) k₁ (fun _ => M₁) M₂) A l)
      (lz2 h k₂ (orc sl k₁ L₁ L₂) A (l.map fun e => (e.1, pt e.1 e.2.1, e.2.2))) (n * (a + b)) := by
  induction A with
  | done o => intro n l _; exact (DV.refl _).mono (by positivity)
  | call x k ih => intro n l hn; exact ih _ n l (hn _)
  | req q k ih =>
    intro n l hn
    have c : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn.1]; simp
    simp only [lz2, look_map k₂ pt h2]
    cases look k₂ q l with
    | some e => exact (ih _ _ l (hn.2 _)).mono (by rw [c]; nlinarith)
    | none =>
      simp only [Option.map_none, Option.elim_none]
      have p : DV (((look k₁ q l).elim M₁ fun e => ret e.1).map (pt q))
          (if sl q then (look k₁ q (l.map fun e => (e.1, pt e.1 e.2.1, e.2.2))).elim (L₁ q) fun e => ret e.1
            else L₁ q) a := by
        rw [look_map k₁ pt h1]
        cases look k₁ q l with
        | none => simpa using hp q
        | some e =>
          have : (ret e.1).map (pt q) = ret (pt q e.1) := ext_E fun f => by simp
          simp only [Option.elim_some, Option.map_some, this]
          split_ifs with s
          · exact (DV.refl _).mono a0
          · rw [hs q e.1 s]; exact (DV.refl _).mono a0
      have o := p.chain (f := fun d => (M₂ q d).map fun r => (pt q d, r))
        (f' := fun p => (L₂ q p).map fun r => (p, r)) fun d _ => (hr q d).map _
      refine (DV.chain (g := fun e => (pt q e.1, e.2)) (a := a + b) (e := fun _ => ((n - 1 : ℕ) : ℝ) * (a + b)) ?_
        fun e _ => ih _ _ ((q, e) :: l) (hn.2 _)).mono (by rw [E_const, c]; linarith)
      rw [E_const] at o
      convert o using 1
      · exact ext_E fun f => by simp [orc]
      · rfl

variable [Finite I₁] [Finite I₂] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
theorem lz2_tab (h : P → V) (k₁ : Rq → I₁) (k₂ : Rq → I₂) (att : Rq → D₁ → D₂ → Rc)
    (hk : ∀ q q', k₂ q = k₂ q' → k₁ q = k₁ q' ∧ att q = att q') (f : Out → ℝ) (A : Adv P V Rq Rc Out) :
    ∀ l : List (Rq × D₁ × Rc), ((unif (I₁ → D₁)).E fun F₁ => (unif (I₂ → D₂)).E fun F₂ => f (A.eval h fun q =>
      (look k₂ q l).elim (att q ((look k₁ q l).elim (F₁ (k₁ q)) Prod.fst) (F₂ (k₂ q))) Prod.snd))
      = (lz2 h k₂ (orc (fun _ => True) k₁ (fun _ => unif D₁) fun q d => (unif D₂).map (att q d)) A l).E f := by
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
          ((unif (I₂ → D₂)).E fun F₂ => f ((k (att q ((look k₁ q l).elim (F₁' (k₁ q)) Prod.fst) (F₂ (k₂ q)))).eval h
            fun q => (look k₂ q l).elim (att q ((look k₁ q l).elim (F₁' (k₁ q)) Prod.fst) (F₂ (k₂ q))) Prod.snd))
          = (unif D₂).E fun d₂ => (unif (I₂ → D₂)).E fun F₂ => f ((k (att q d₁ d₂)).eval h fun q' =>
            (look k₂ q' ((q, d₁, att q d₁ d₂) :: l)).elim (att q' ((look k₁ q' ((q, d₁, att q d₁ d₂) :: l)).elim
              (F₁ (k₁ q')) Prod.fst) (F₂ (k₂ q'))) Prod.snd) := fun d₁ F₁ F₁' e1 e2 => by
        rw [E_updS (k₂ q)]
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
        rw [E_comm (unif D₂)]
        refine E_congr _ fun F₁ => ?_
        simpa only [c1, Option.elim_some] using key e.1 F₁ F₁ (by simp [c1]) fun _ _ => rfl
      | none =>
        simp only [Option.elim_none]
        rw [E_updS (k₁ q)]
        refine E_congr _ fun d₁ => ?_
        rw [E_comm (unif D₂)]
        refine E_congr _ fun F₁ => ?_
        simpa only [c1, Option.elim_none] using key d₁ F₁ (Function.update F₁ (k₁ q) d₁) (by simp [c1])
          fun i n => Function.update_of_ne n _ _

theorem tab_dv (h : P → V) (sl) (k₁ : Rq → I₁) (k₂ : Rq → I₂) (att : Rq → D₁ → D₂ → Rc)
    (L₁ : Rq → Law Pt) (L₂ : Rq → Pt → Law Rc) (pt : Rq → D₁ → Pt) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (h1 : ∀ q q', k₁ q = k₁ q' → pt q = pt q') (hk : ∀ q q', k₂ q = k₂ q' → k₁ q = k₁ q' ∧ att q = att q')
    (hp : ∀ q, DV ((unif D₁).map (pt q)) (L₁ q) a) (hr : ∀ q d, DV ((unif D₂).map (att q d)) (L₂ q (pt q d)) b)
    (hs : ∀ q d, ¬ sl q → L₁ q = ret (pt q d)) (A : Adv P V Rq Rc Out) (n : ℕ) (hn : A.Reqs n) :
    DV ((unif ((I₁ → D₁) × (I₂ → D₂))).map fun F => A.eval h fun q => att q (F.1 (k₁ q)) (F.2 (k₂ q)))
      (lz2 h k₂ (orc sl k₁ L₁ L₂) A []) (n * (a + b)) := by
  convert lz2_dv h sl k₁ k₂ _ _ L₁ L₂ pt a0 b0 h1 (fun q q' e => h1 _ _ (hk _ _ e).1) hp hr hs A n [] hn using 1
  · exact ext_E fun f => by rw [E_map, E_unif_prod]; exact lz2_tab h k₁ k₂ att hk f A []
  · rfl
end NodeHiding
