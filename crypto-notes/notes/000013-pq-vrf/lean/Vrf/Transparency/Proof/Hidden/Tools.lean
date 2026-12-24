import Vrf.Transparency.Proof.Twin
import Vrf.Math.Early
import Common.Tools.Coupled
/-! # Values that are drawn late, and families of runs -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Function Vrf.Early
open scoped ENNReal
variable {X F Q α β ω I : Type} {R : Q → Type}

section Late
variable [Fintype F] [Zero F]
/-- An independent uniform value for each listed name. -/
def scatter (F : Type) [Fintype F] [Zero F] : List X → PMF (X → F)
  | [] => .pure 0
  | x :: l => (scatter F l).bind fun π => (unif F).map (update π x)
theorem spread_again {D : List X} {x : X} (h : x ∈ D) (g : (X → F) → ℝ≥0∞) :
    mean (scatter F D) g = mean (scatter F D) fun π => mean (unif F) fun v => g (update π x v) := by
  induction D generalizing g with
  | nil => cases h
  | cons y D ih =>
    simp only [scatter, mean_bind, mean_map]
    by_cases e : x = y
    · subst e; simp
    · rw [ih (by simpa [e] using h)]
      refine mean_congr _ fun π _ => ?_
      rw [mean_comm]; simp only [update_comm e]
/-- The value of one name changes places with a fresh one. -/
theorem spread_swap {D : List X} {x : X} (h : x ∈ D) (g : (X → F) → F → ℝ≥0∞) :
    mean (scatter F D) (fun π => mean (unif F) (g π)) = mean (unif F) fun v => mean (scatter F D) fun π => g (update π x v) (π x) := by
  rw [spread_again h, mean_comm]
  refine mean_congr _ fun v _ => ?_
  rw [spread_again h fun π => g (update π x v) (π x)]; simp
/-- A fresh value becomes that of a further name. -/
theorem spread_cons (D : List X) (x : X) (g : (X → F) → F → ℝ≥0∞) :
    mean (scatter F D) (fun π => mean (unif F) (g π)) ≤ ⨆ v, mean (scatter F (x :: D)) fun π => g (update π x v) (π x) := by
  by_cases h : x ∈ D
  · rw [spread_swap h]
    refine mean_le _ fun v _ => le_iSup_of_le v (le_of_eq ?_)
    rw [spread_again h]; simp [scatter]
  · have z : ∀ π ∈ (scatter F D).support, π x = 0 := by
      induction D with
      | nil => intro π hπ; simp [scatter] at hπ; simp [hπ]
      | cons y D ih =>
        intro π hπ
        simp only [scatter, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hπ
        obtain ⟨π, hπ, v, -, rfl⟩ := hπ
        simp only [List.mem_cons, not_or] at h
        rw [update_of_ne h.1, ih h.2 π hπ]
    refine le_iSup_of_le 0 (le_of_eq ?_)
    simp only [scatter, mean_bind, mean_map, update_idem, update_self]
    exact mean_congr _ fun π hπ => by rw [← z π hπ, update_eq_self]
/-- The values of distinct names are shown. -/
theorem spread_show (h : Host R ω) (u : ω) {D : List X} (name : α → X) (hid : α → Prop) (val : α → F) (hid' : β → Prop) [∀ b, Decidable (hid' b)]
    (val' : β → F)
    {l : List α} {l' : List β} (e : List.Forall₂ (fun a b => (hid a ↔ hid' b) ∧ (hid a → name a ∈ D) ∧ (¬ hid a → val a = val' b)) l l')
    (d : (l.map name).Nodup) (g : List F × ω → ℝ≥0∞) :
    mean (scatter F D) (fun π => g (l.map fun a => if hid a then π (name a) else val a, u)) =
    mean (lawWith h (l'.mapM fun b => if hid' b then sample (unif F) else pure (val' b)) u) g := by
  induction e generalizing g with
  | nil => simp
  | @cons a b l l' e _ ih =>
    rw [List.map_cons, List.nodup_cons] at d
    simp only [List.mapM_cons, mean_lawWith_seq, mean_lawWith_pure, List.map_cons]
    by_cases ha : hid a
    · simp only [ha, e.1.1 ha, if_true, mean_lawWith_sample, ← ih d.2]
      rw [spread_again (e.2.1 ha), mean_comm]
      refine mean_congr _ fun v _ => mean_congr _ fun π _ => ?_
      rw [update_self]; congr 3
      refine List.map_congr_left fun x hx => ?_
      have : name x ≠ name a := fun e' => d.1 (e' ▸ List.mem_map_of_mem hx)
      rw [update_of_ne this]
    · simp only [ha, e.1.not.1 ha, if_false, mean_lawWith_pure, ← ih d.2, e.2.2 ha]
theorem unif_again [Fintype I] [DecidableEq I] (i : I) (g : (I → F) → ℝ≥0∞) :
    mean (unif (I → F)) g = mean (unif (I → F)) fun v => mean (unif F) fun a => g (update v i a) := by
  have inv : Involutive fun x : (I → F) × F => (update x.1 i x.2, x.1 i) := fun x => by simp
  have := mean_unif_equiv inv.toPerm fun x => g x.1
  simpa [mean_unif_prod] using this.symm
end Late

/-- A family of programs that all are twins of one program. -/
theorem twins (h : Host R ω) (μ : PMF I) {Rel : I → α → β → Prop} {ψ : α × ω → ℝ≥0∞} {ψ' : β × ω → ℝ≥0∞}
    (hψ : ∀ (r : I → α) b u, (∀ i, Rel i (r i) b) → mean μ (fun i => ψ (r i, u)) ≤ ψ' (b, u)) (p' : Prog Q R β) :
    ∀ (p : I → Prog Q R α) u, (∀ i, Twin (Rel i) (p i) p') → mean μ (fun i => mean (lawWith h (p i) u) ψ) ≤ mean (lawWith h p' u) ψ' := by
  induction p' with
  | ret b =>
    intro p u t
    choose r e₁ e₂ using fun i => show ∃ a, p i = .ret a ∧ Rel i a b by
      have := t i; generalize p i = x at this; cases this; exact ⟨_, rfl, ‹_›⟩
    simpa [e₁, lawWith] using hψ r b u e₂
  | draw l k ih =>
    intro p u t
    choose r e₁ e₂ using fun i => show ∃ k', p i = .draw l k' ∧ ∀ c, Twin (Rel i) (k' c) (k c) by
      have := t i; generalize p i = x at this; cases this; exact ⟨_, rfl, ‹_›⟩
    simp only [e₁, lawWith, mean_bind]; rw [mean_comm]
    exact mean_mono _ fun c _ => ih c (fun i => r i c) u fun i => e₂ i c
  | ask x k ih =>
    intro p u t
    choose r e₁ e₂ using fun i => show ∃ k', p i = .ask x k' ∧ ∀ c, Twin (Rel i) (k' c) (k c) by
      have := t i; generalize p i = x at this; cases this; exact ⟨_, rfl, ‹_›⟩
    simp only [e₁, lawWith, mean_bind]; rw [mean_comm]
    exact mean_mono _ fun c _ => ih c.1 (fun i => r i c.1) c.2 fun i => e₂ i c.1

/-- If each result may be moved, all may be. -/
theorem each_shift (h : Host R ω) : ∀ (n : ℕ) (f : Fin n → Prog Q R α) (g : Fin n → α → α),
    (∀ i u, lawWith h (g i <$> f i) u = lawWith h (f i) u) → ∀ u (ψ : _ → ℝ≥0∞),
    mean (lawWith h (each n f) u) ψ = mean (lawWith h (each n f) u) fun r => ψ (fun i => g i (r.1 i), r.2) := by
  intro n f g e u ψ
  refine Eq.trans ?_ (mean_lawWith_map h ψ (fun (v : Fin n → α) i => g i (v i)) _ u)
  rw [← each_map]
  congr 1; clear ψ
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [each_succ, lawWith_seq, e, ← ih (fun i => f i.succ) (fun i => g i.succ) fun i => e i.succ]
/-- A call that commutes with all others, and whose answer nobody reads. -/
theorem calm {h : Host R ω} {x : Q} (c : ∀ y s (ψ : R y → ω → ℝ≥0∞), mean (h x s) (fun r => mean (h y r.2) fun r' => ψ r'.1 r'.2) =
      mean (h y s) fun r' => mean (h x r'.2) fun r => ψ r'.1 r.2) (p : Prog Q R α) {ψ : α × ω → ℝ≥0∞}
    (hψ : ∀ a s, mean (h x s) (fun r => ψ (a, r.2)) = ψ (a, s)) :
    ∀ s, mean (h x s) (fun r => mean (lawWith h p r.2) ψ) = mean (lawWith h p s) ψ := by
  induction p with
  | ret a => intro s; simpa [lawWith] using hψ a s
  | draw l k ih => intro s; simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask y k ih =>
    intro s; simp only [lawWith, mean_bind]
    rw [c y s fun a t => mean (lawWith h (k a) t) ψ]; simp only [ih]
theorem coupled_self (p : PMF α) {Rel : α → α → Prop} (h : ∀ a ∈ p.support, Rel a a) : Coupled Rel 1 0 p p := fun F F' _ e => by
  simpa using mean_mono p fun a ha => e a a (h a ha)
theorem ite_rel {A B : Sort _} {D : A → B → Prop} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {a a' b b'} (e : c ↔ c')
    (h : D a b) (h' : D a' b') : D (if c then a else a') (if c' then b else b') := by
  by_cases k : c
  · rwa [if_pos k, if_pos (e.1 k)]
  · rwa [if_neg k, if_neg (mt e.2 k)]
theorem twin_eq {p p' : Prog Q R α} (h : Twin Eq p p') : p = p' := by
  induction h with
  | ret h => rw [h]
  | draw l _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact congrArg _ (funext ih)
theorem _root_.List.forall₂_of_mem {D D' : α → β → Prop} {l l'} (h : List.Forall₂ D l l') (i : ∀ a ∈ l, ∀ b, D a b → D' a b) :
    List.Forall₂ D' l l' := by
  induction h with
  | nil => exact .nil
  | cons d _ ih => exact .cons (i _ List.mem_cons_self _ d) (ih fun a ha => i a (List.mem_cons_of_mem _ ha))
theorem Order.Keeps.both {M : Type} {O : Order R M} {Post : α → M → Prop} {A : α → Prop} {p : Prog Q R α} {m} (h : O.Keeps Post p m)
    (a : Leaves A p) : O.Keeps (fun r m => Post r m ∧ A r) p m := by
  induction p generalizing m with
  | ret _ => exact ⟨h, a⟩
  | draw l k ih => exact fun c => ih c (h c) (a c)
  | ask x k ih => exact ⟨h.1, fun c => ih c (h.2 c) (a c)⟩
theorem swap_one {h : Host R ω} {x : Q} (c : ∀ y s (ψ : R y → ω → ℝ≥0∞), mean (h x s) (fun r => mean (h y r.2) fun r' => ψ r'.1 r'.2) =
      mean (h y s) fun r' => mean (h x r'.2) fun r => ψ r'.1 r.2) (p : Prog Q R α) : ∀ s (ψ : α → ω → ℝ≥0∞),
    mean (h x s) (fun r => mean (lawWith h p r.2) fun r' => ψ r'.1 r'.2) = mean (lawWith h p s) fun r' => mean (h x r'.2) fun r => ψ r'.1 r.2 := by
  induction p with
  | ret a => intro s ψ; simp [lawWith]
  | draw l k ih => intro s ψ; simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask y k ih =>
    intro s ψ; simp only [lawWith, mean_bind]
    rw [c y s fun a t => mean (lawWith h (k a) t) fun r' => ψ r'.1 r'.2]; simp only [ih]
theorem Twin.mean_eq (h : Host R ω) {Rel : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (t : Twin Rel p p') {ψ : α × ω → ℝ≥0∞}
    {ψ' : β × ω → ℝ≥0∞} (e : ∀ a b u, Rel a b → ψ (a, u) = ψ' (b, u)) : ∀ u, mean (lawWith h p u) ψ = mean (lawWith h p' u) ψ' := by
  induction t with
  | ret r => intro u; simpa [lawWith] using e _ _ u r
  | draw l _ ih => intro u; simp only [lawWith, mean_bind, ih]
  | ask x _ ih => intro u; simp only [lawWith, mean_bind, ih]
/-- Two hosts whose states are related, under a program that keeps to an order. -/
theorem Order.Keeps.out_eq {M σ τ : Type} {O : Order R M} {h : Host R σ} {h' : Host R τ} {Rel : M → σ → τ → Prop}
    (step : ∀ x m s t, O.ok x m → Rel m s t → ∀ (ψ : R x × σ → ℝ≥0∞) (ψ' : R x × τ → ℝ≥0∞),
      (∀ a s' t', Rel (O.next x m a) s' t' → ψ (a, s') = ψ' (a, t')) → mean (h x s) ψ = mean (h' x t) ψ')
    {Post : α → M → Prop} {p : Prog Q R α} (φ) : ∀ {m s t}, O.Keeps Post p m → Rel m s t → out h p s φ = out h' p t φ := by
  induction p with
  | ret a => intros; simp
  | draw l k ih => intro m s t k r; simp only [out_draw]; exact mean_congr _ fun c _ => ih c (k c) r
  | ask x k ih => intro m s t k r; simp only [out_ask]; exact step x m s t k.1 r _ _ fun a _ _ r' => ih a (k.2 a) r'
end Vrf.Transparency
