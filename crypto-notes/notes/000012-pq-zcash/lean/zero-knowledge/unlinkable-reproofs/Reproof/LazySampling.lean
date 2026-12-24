import Reproof.Indicators
import Reproof.TreeSaltTools
/-! Tools for hedged attempts (Theorem 8(b)): a coefficient bound and lazy sampling. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret
variable {Req Ans P T : Type} (A : Adversary Req Ans) (p : Req → P) (rc : Req → T → Ans)

theorem ind_nonneg (q : Prop) : 0 ≤ ind q := by unfold ind; split_ifs <;> norm_num

theorem hcoef [Finite T] (μ ν : Law (P → T)) (c : ℝ) (OK : List Req → Prop)
    (hA : ∀ hist q, (A.ask hist).w (some q) ≠ 0 → OK (q :: hist.map Prod.fst))
    (base : ∀ l (L : List (P × T)), OK l → L.map Prod.fst = l.map p →
      c * (ν.E fun f => ind (∀ e ∈ L, f e.1 = e.2)) ≤ μ.E fun f => ind (∀ e ∈ L, f e.1 = e.2))
    (g : Bool → ℝ) (g0 : ∀ b, 0 ≤ g b) (n : ℕ) : ∀ hist (L : List (P × T)), OK (hist.map Prod.fst) →
    L.map Prod.fst = (hist.map Prod.fst).map p →
    c * (ν.E fun f => ind (∀ e ∈ L, f e.1 = e.2) * (A.play (fun q => ret (rc q (f (p q)))) n hist).E g)
      ≤ μ.E fun f => ind (∀ e ∈ L, f e.1 = e.2) * (A.play (fun q => ret (rc q (f (p q)))) n hist).E g := by
  have := Fintype.ofFinite T
  have z : ∀ hist (L : List (P × T)), OK (hist.map Prod.fst) →
      L.map Prod.fst = (hist.map Prod.fst).map p →
      c * (ν.E fun f => ind (∀ e ∈ L, f e.1 = e.2) * (A.guess hist).E g)
        ≤ μ.E fun f => ind (∀ e ∈ L, f e.1 = e.2) * (A.guess hist).E g := fun hist L ok hL => by
    rw [E_mul', E_mul', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (base _ L ok hL) (E_nonneg _ g0)
  induction n with
  | zero => exact z
  | succ n ih =>
    intro hist L ok hL
    simp only [Adversary.play, E_bind, ← (A.ask hist).E_mul]
    rw [E_comm ν, E_comm μ, ← E_mul]
    refine E_mono' _ fun o ho => ?_
    cases o with
    | none => simp only [Option.elim_none]; exact z hist L ok hL
    | some q =>
      simp only [Option.elim_some, ret_bind]
      have e : ∀ f : P → T, ind (∀ e ∈ L, f e.1 = e.2) *
          (A.play (fun q => ret (rc q (f (p q)))) n ((q, rc q (f (p q))) :: hist)).E g
          = ∑ t, ind (∀ e ∈ (p q, t) :: L, f e.1 = e.2) *
            (A.play (fun q => ret (rc q (f (p q)))) n ((q, rc q t) :: hist)).E g := fun f => by
        rw [sum_eq_single (f (p q))]
        · simp only [List.forall_mem_cons, true_and]
        · intro t _ ht; simp only [List.forall_mem_cons, ht.symm, false_and, ind, ite_false, zero_mul]
        · simp
      simp only [e, E_sum, mul_sum]
      exact sum_le_sum fun t _ => ih _ _ (hA hist q ho) (by simp [hL])

def memo (O : Req → Law Ans) : ℕ → List (Req × Ans) → Law Bool
  | 0, hist => A.guess hist
  | n + 1, hist => (A.ask hist).bind fun o => o.elim (A.guess hist) fun q =>
      ((hist.find? fun e => p e.1 = p q).elim (O q) fun e => ret e.2).bind fun a =>
        memo O n ((q, a) :: hist)

theorem memo_dv {O O' : Req → Law Ans} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ q, DV (O q) (O' q) ε)
    (p' : Req → P) (hA : ∀ hist q, (A.ask hist).w (some q) ≠ 0 → ∀ e ∈ hist, p e.1 = p q ↔ p' e.1 = p' q)
    (n : ℕ) : ∀ hist, DV (memo A p O n hist) (memo A p' O' n hist) (n * ε) := by
  induction n with
  | zero => intro hist; simpa [memo] using DV.refl _
  | succ n ih =>
    intro hist
    simp only [memo]
    refine (DV.bindR _ (e := fun _ => ((n + 1 : ℕ) : ℝ) * ε) fun o ho => ?_).mono (by simp)
    cases o with
    | none => simp only [Option.elim_none]; exact (DV.refl _).mono (by positivity)
    | some q =>
      simp only [Option.elim_some]
      rw [show (hist.find? fun e => p e.1 = p q) = hist.find? fun e => p' e.1 = p' q from
        List.find?_congr fun e he => by simp [hA hist q ho e he]]
      refine (DV.bind (a := ε) (e := fun _ => n * ε) ?_ fun a _ => ih _).mono (by simp; linarith)
      cases hist.find? fun e => p' e.1 = p' q with
      | none => exact h q
      | some e => exact (DV.refl _).mono hε

theorem E_update [Finite P] [Finite T] [Nonempty T] (a : P) (X : (P → T) → ℝ) : (unif (P → T)).E X
    = (unif T).E fun z => (unif (P → T)).E fun G => X (Function.update G a z) := by
  have := Fintype.ofFinite P
  rw [← pi_unif (A := fun _ => T), resample _ (· = a), ← E_pi_coord (fun _ => unif T) a]
  refine E_congr _ fun x => E_congr _ fun y => congrArg X (funext fun i => ?_)
  by_cases h : i = a <;> simp [h]

theorem lazy [Finite P] [Finite T] [Nonempty T] (hrc : ∀ q q', p q = p q' → rc q = rc q')
    (g : Bool → ℝ) (n : ℕ) : ∀ hist (y : P → T), (∀ e ∈ hist, e.2 = rc e.1 (y (p e.1))) →
    ((unif (P → T)).E fun G => (A.play (fun q => ret (rc q
      (if ∃ e ∈ hist, p e.1 = p q then y (p q) else G (p q)))) n hist).E g)
      = (memo A p (fun q => (unif T).map (rc q)) n hist).E g := by
  induction n with
  | zero => intro hist y _; simp only [Adversary.play, memo, E_const]
  | succ n ih =>
    intro hist y hy
    simp only [Adversary.play, memo, E_bind]
    rw [E_comm]
    refine E_congr _ fun o => ?_
    cases o with
    | none => simp only [Option.elim_none, E_const]
    | some q =>
      simp only [Option.elim_some, ret_bind, E_bind]
      cases h : hist.find? fun e => p e.1 = p q with
      | none =>
        have h : ∀ e ∈ hist, p e.1 ≠ p q := by simpa using List.find?_eq_none.mp h
        have h' : ¬ ∃ e ∈ hist, p e.1 = p q := fun ⟨e, a, b⟩ => h e a b
        simp only [Option.elim_none, E_map, h', ite_false]
        rw [E_update (p q)]
        refine E_congr _ fun z => ?_
        rw [← ih _ (Function.update y (p q) z) (List.forall_mem_cons.mpr ⟨by simp, fun e he => by
          rw [Function.update_of_ne (h e he)]; exact hy e he⟩)]
        refine E_congr _ fun G => ?_
        rw [Function.update_self]
        congr 2; funext q'; congr 2
        by_cases c : p q' = p q
        · simp only [c, h', ite_false, Function.update_self, List.exists_mem_cons_iff, true_or, ite_true]
        · simp only [Function.update_of_ne c, List.exists_mem_cons_iff, Ne.symm c, false_or]
      | some e =>
        have m := List.mem_of_find?_eq_some h
        have c : p e.1 = p q := by simpa using List.find?_some h
        have h' : ∃ e ∈ hist, p e.1 = p q := ⟨e, m, c⟩
        have e2 : e.2 = rc q (y (p q)) := by rw [hy e m, c, hrc _ _ c]
        simp only [Option.elim_some, E_ret, h', ite_true, e2]
        rw [← ih _ y (List.forall_mem_cons.mpr ⟨rfl, hy⟩)]
        refine E_congr _ fun G => ?_
        congr 2; funext q'; congr 2
        refine if_congr ?_ rfl rfl
        rw [List.exists_mem_cons_iff]
        exact ⟨Or.inr, fun o => o.elim (fun d => d ▸ h') id⟩
end Reproofs
