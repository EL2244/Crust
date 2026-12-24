import NodeHiding.StepPrograms
import MaskedHiding.SeedHops
import MaskedHiding.ConditionalBounds
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
variable {P V Rq Rc Ob Out I : Type}

theorem ask_eval (res : Rc → Option Ob) (q : Rq) (h : P → V) (a : Rq × I → Rc) (l : List I) :
    ∀ k : _ → Adv P V (Rq × I) Rc Out,
      (stepAsk res q l k).eval h a = (k (stepD res (fun i => a (q, i)) l)).eval h a := by
  induction l with
  | nil => intro k; rfl
  | cons i l ih => intro k; simp only [stepAsk, eval, stepD]; split_ifs <;> simp only [ih]

theorem steps_eval (res : Rq → Rc → Option Ob) (l : List I) (h : P → V) (a : Rq × I → Rc)
    (A : Adv P V Rq _ Out) :
    (steps res l A).eval h a = A.eval h fun q => stepD (res q) (fun i => a (q, i)) l := by
  induction A with
  | done o => rfl
  | call x k ih => exact ih _
  | req q k ih => simp only [steps, ask_eval, eval, ih]

theorem ask_reqs (res : Rc → Option Ob) (q : Rq) (n : ℕ) (l : List I) :
    ∀ k : _ → Adv P V (Rq × I) Rc Out, (∀ o, (k o).Reqs n) → (stepAsk res q l k).Reqs (n + l.length) := by
  induction l with
  | nil => intro k h; exact h _
  | cons i l ih =>
    intro k h
    refine ⟨by simp, fun r => ?_⟩
    dsimp only; split_ifs
    · exact ih _ fun o => h _
    · exact reqs_mono _ _ _ (by simp) (h _)

theorem steps_reqs (res : Rq → Rc → Option Ob) (l : List I) (A : Adv P V Rq _ Out) :
    ∀ n, A.Reqs n → (steps res l A).Reqs (n * l.length) := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro n h y; exact ih y n (h y)
  | req q k ih =>
    intro n h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.1; omega⟩
    rw [add_mul, one_mul]
    exact ask_reqs _ _ _ _ _ fun o => ih o m (h.2 o)

theorem ask_always (res : Rc → Option Ob) (q : Rq) (p : Rq → Rq → Prop) (L : List Rq) (hp : ∀ q' ∈ q :: L, p q' q)
    (l : List I) : ∀ (k : _ → Adv P V (Rq × I) Rc Out) (m : List (Rq × I)), (∀ e ∈ m, e.1 ∈ q :: L) →
    (∀ o m, (∀ e ∈ m, e.1 ∈ q :: L) → (k o).Always (fun a b => p a.1 b.1) m) →
    (stepAsk res q l k).Always (fun a b => p a.1 b.1) m := by
  induction l with
  | nil => intro k m hm h; exact h _ m hm
  | cons i l ih =>
    intro k m hm h
    have : ∀ e ∈ (q, i) :: m, e.1 ∈ q :: L := List.forall_mem_cons.mpr ⟨by simp, hm⟩
    refine ⟨fun e he => hp _ (hm e he), fun r => ?_⟩
    dsimp only; split_ifs
    · exact ih _ _ this fun o => h _
    · exact h _ _ this

theorem steps_always (res : Rq → Rc → Option Ob) (l : List I) (p : Rq → Rq → Prop) (hp : ∀ q, p q q)
    (A : Adv P V Rq _ Out) : ∀ L m, (∀ e ∈ m, e.1 ∈ L) → A.Always p L →
    (steps res l A).Always (fun a b => p a.1 b.1) m := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro L m hm h y; exact ih y L m hm (h y)
  | req q k ih =>
    intro L m hm h
    exact ask_always _ q p L (List.forall_mem_cons.mpr ⟨hp q, h.1⟩) l _ m
      (fun e he => List.mem_cons_of_mem _ (hm e he)) fun o m' hm' => ih o _ m' hm' (h.2 o)

theorem always_mono {p p' : Rq → Rq → Prop} (hp : ∀ a b, p a b → p' a b) (A : Adv P V Rq Rc Out) :
    ∀ L, A.Always p L → A.Always p' L := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro L h y; exact ih y L (h y)
  | req q k ih => intro L h; exact ⟨fun q' m => hp _ _ (h.1 q' m), fun r => ih r _ (h.2 r)⟩

/-- on independent draws stepD has the law Reproofs.retry -/
theorem stepD_law {D : Type} [Finite I] [Finite D] [Nonempty D] (res : Rc → Option Ob) (att : D → Rc)
    (l : List I) (hl : l.Nodup) : (unif (I → D)).map (fun F => stepD res (fun i => att (F i)) l)
      = retry ((unif D).map att) res l.length := by
  have c : ∀ (a a' : I → Rc) (l : List I), (∀ i ∈ l, a i = a' i) → stepD res a l = stepD res a' l := by
    intro a a' l
    induction l with
    | nil => intro _; rfl
    | cons i l ih => intro h; simp only [stepD, h i (by simp), ih fun j m => h j (by simp [m])]
  induction l with
  | nil => exact ext_E fun f => by simp [stepD, retry, pure]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    refine ext_E fun f => ?_
    simp only [List.length_cons, retry, E_bind, E_map, ← ih hl.2]
    rw [E_updS i]
    refine E_congr _ fun d => ?_
    simp only [stepD, Function.update_self]
    split_ifs
    · simp only [E_map]
      refine E_congr _ fun F => ?_
      rw [c _ (fun i => att (F i)) l fun j m => by rw [Function.update_of_ne fun e : j = i => hl.1 (e ▸ m)]]
    · simp [pure]

theorem Pr_two {D : Type} [Finite I] [Finite D] [Nonempty D] {i j : I} (n : j ≠ i) (p : D → D → Prop) {ν : ℝ}
    (h : ∀ e, ((unif D).Pr fun d => p d e) ≤ ν) : ((unif (I → D)).Pr fun F => p (F i) (F j)) ≤ ν := by
  unfold Pr at *
  rw [E_updS i, E_comm]
  simp only [Function.update_self, Function.update_of_ne n]
  exact E_le _ fun F => h _

theorem w_dec {α : Type} (μ : Law α) (p : α → Prop) : (μ.map fun a => decide (p a)).w true = μ.Pr p := by
  rw [w_map]; simp
end NodeHiding
