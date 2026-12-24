import NodeHiding.ProverStops
import NodeHiding.IdenticalUntilBad
import NodeHiding.SmallJoins
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
theorem trace_chal {Msg C : Type} (Ps) (Pv : List C → Msg) (Γ : List Msg → C) (n : ℕ) :
    (trace Ps Pv Γ n).2 = chal Γ (trace Ps Pv Γ n).1 ∧ (trace Ps Pv Γ n).2.length ≤ n := by
  obtain ⟨m, l, e, -⟩ := trace_run Ps Pv Γ n
  rw [e]
  exact ⟨((run_eq_iff Pv Γ m _).mp rfl).1.2.symm, (run_len ..).trans_le l⟩

variable {K F Z : Type} [Field K] [Field F] [Algebra K F] [Finite K] [Finite F] (S : Setup K F) {e : ℕ}
  (P : Circ F) (h : Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) (x : Fin 8 → K)
theorem full_cut {W} (μ : Mask K F) (Γ : List (Option (Vw K F)) → Coin F)
    (l : (trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) 43).2.length = 43) :
    let cs := (run ((iop S P).msg x W μ) Γ 43).2.tail
    cs = (trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) 43).2.tail ∧ cs.length = 42 ∧ InCut S cs := by
  have a := (run_cut S (P := P) (x := x) (W := W) μ Γ 42).2
  have b := (trace_chal (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) 42).2
  have c := run_len ((iop S P).msg x W μ) Γ 42
  rw [trace] at l ⊢
  rw [run]
  simp only [List.tail_cons]
  by_cases g : InCut S (trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) 42).2
  · have a := (a.resolve_right fun n => n.2 g).2
    simp only [g, if_true, List.tail_cons]
    exact ⟨a, c, a ▸ g⟩
  · simp only [g, if_false] at l; omega

theorem wire_eq {W W' d d'} (q : prec (iop S P) h x W d = prec (iop S P) h x W' d') :
    wire S P h x W d = wire S P h x W' d' := by
  obtain ⟨μ, κ, s⟩ := d
  obtain ⟨μ', κ', s'⟩ := d'
  simp only [prec, Prod.mk.injEq] at q
  obtain ⟨rfl, q2, q3, q4⟩ := q
  have q2' : (fun t : Fin n0 => h.H t (s t) (S.col (colU S (put μ.1 W) (nat μ.2) t) + hankel κ (s t)))
    = fun t : Fin n0 => h.H t (s' t) (S.col (colU S (put μ'.1 W') (nat μ'.2) t) + hankel κ (s' t)) := q2
  have n : (iop S P).n = 43 := rfl
  have lf : (fun t => h.H t (s' t) ((iop S P).leaf x W' μ' [] t + hankel κ (s' t)))
    = fun t : Fin n0 => h.H t (s' t) (S.col (colU S (put μ'.1 W') (nat μ'.2) t) + hankel κ (s' t)) := rfl
  simp only [q2, n, lf] at q3 q4
  simp only [wire, q2']
  generalize h.Γ x κ _ = Γ at q3 q4 ⊢
  have v1 := (run_cut S (P := P) (x := x) (W := W) μ Γ 43).1
  rw [q3, (run_cut S (P := P) (x := x) (W := W') μ' Γ 43).1] at v1
  have v : trace (InCut S) (prover S P W' μ') (fun ms => Γ (ms.map some)) 43
      = trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) 43 :=
    Prod.ext v1 (by rw [(trace_chal ..).1, v1, ← (trace_chal ..).1])
  obtain ⟨a, b⟩ := stops_fixed S (prover S P W μ) fun ms => Γ (ms.map some)
  obtain ⟨a', b'⟩ := stops_fixed S (prover S P W' μ') fun ms => Γ (ms.map some)
  have f := full_cut S P x (W := W') μ' Γ
  rw [v] at a' b' f
  rw [q3] at q4
  generalize trace (InLive S) (prover S P W μ) _ 43 = w at *
  generalize trace (InLive S) (prover S P W' μ') _ 43 = w' at *
  generalize trace (InCut S) (prover S P W μ) _ 43 = u at *
  have l : w'.2.length = w.2.length := a'.trans a.symm
  by_cases c : 41 < w.2.length
  · obtain rfl := b.resolve_right (by omega)
    obtain rfl := b'.resolve_right (by omega)
    simp only [Prod.mk.injEq, true_and]
    split_ifs with c'
    · obtain ⟨f1, f2, f3⟩ := f c'
      rw [← f1]
      rcases ht : (feed (run ((iop S P).msg x W' μ') Γ 43).2.tail 41).t with _ | t
      · rfl
      · refine congrArg some (funext fun j => ?_)
        have := congrFun q4 (t j)
        have o : (iop S P).opened x (run ((iop S P).msg x W' μ') Γ 43).1 (run ((iop S P).msg x W' μ') Γ 43).2.tail (t j) :=
          ⟨f2, f3, j, by rw [ht]; rfl⟩
        simpa only [o, if_true, Option.some.injEq] using this
    · rfl
  · simp only [l, c, if_false, show ¬ w.2.length = 43 by omega]

theorem retry_none {ρ Ob : Type} (att : Law ρ) (res : ρ → Option Ob) (cap : ℕ) :
    ((retry att res cap).Pr fun o => o.2 = none) = (att.Pr fun r => res r = none) ^ cap := by
  induction cap with
  | zero => simp [retry, Pr]
  | succ cap ih =>
    rw [pow_succ, ← ih]
    simp only [retry, Pr, E_bind, pure_eq]
    rw [← E_mul]
    refine E_congr _ fun r => ?_
    by_cases c : res r = none <;> simp [c]

theorem releases_safe {Req In Rc Ob Ans : Type} (A : Adversary Req Ans) (inp : Req → In) (bad : Req → Law Ans)
    (att : Req → In → Law Rc) (res : Req → Rc → Option Ob) (rel : Req → List Rc × Option Ob → Law Ans) (cap N Q : ℕ) :
    ((releases A (fun q => ret (some (inp q))) bad att res rel cap N Q).Pr fun o => o.2.2 = true) = 0 := by
  refine playS_keep A (bad := fun s : ℕ × Bool => s.2 = false) (fun s q a b e => ?_) (fun a b => by simp [b]) N _ _ rfl
  obtain ⟨o, e', e⟩ := supp_bind e
  cases supp_ret e'
  obtain ⟨r, -, e⟩ := supp_bind e
  obtain ⟨y, -, rfl⟩ := supp_map e
  exact b
end NodeHiding
