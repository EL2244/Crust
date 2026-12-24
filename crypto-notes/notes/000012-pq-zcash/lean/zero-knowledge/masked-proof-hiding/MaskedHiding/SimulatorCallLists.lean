import MaskedHiding.CallCounts
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv
theorem calls_list {Pt Val : Type} : ∀ l : List Pt, OAlg (Val := Val) l.length fun _ => ret ((), l)
  | [] => .done 0 ()
  | x :: l => by
    convert OAlg.call _ x _ fun _ => calls_list l using 2 with H
    exact ext_E fun f => by simp

theorem playS_len {Pt Val Rq Rc Out σ : Type} (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (m : σ → ℕ)
    (n : ℕ) (h : ∀ s q a, (O s q).w a ≠ 0 → m a.2 ≤ m s + n) (A : Adv Pt Val Rq Rc Out) :
    ∀ N s r, A.Reqs N → (A.playS rd O s).w r ≠ 0 → m r.2 ≤ m s + N * n := by
  induction A with
  | done o => intro N s r _ i; rw [← supp_ret i]; exact Nat.le_add_right _ _
  | call x k ih => intro N s r b i; exact ih _ N s r (b _) i
  | req q k ih =>
    intro N s r b i
    obtain ⟨a, m1, m2⟩ := supp_bind i
    have := ih _ _ _ r (b.2 _) m2
    have := h s q a m1
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.1; omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_mul] at *; omega

variable {X P0 Pf Id Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)

theorem simL_len [Finite Val] (H : Pts P0 St Wd Sn Nn → Val) (s : Log X Val Nn Sn St Wd) (x : X) (a)
    (m : (simL I K H s x).w a ≠ 0) : a.2.1.2.length ≤ s.1.2.length + (I x).n := by
  obtain ⟨y, -, m1⟩ := supp_bind m
  obtain ⟨b, m2, rfl⟩ := supp_map m1
  obtain ⟨T, -, m3⟩ := supp_bind m2
  obtain ⟨ω, -, m4⟩ := supp_bind m3
  obtain ⟨sl, -, rfl⟩ := supp_map m4
  clear m m1 m2 m3 m4
  simp only [det, exe]
  refine loop_invS (τ := (St × Wd × Sn → Option (Nn × Val)) × List ((St × Wd × Sn) × Nn))
    (An := Nn × Val) _ _ (I x).n (fun t as => t.2.length ≤ s.1.2.length + as.length ∧ as.length ≤ (I x).n)
    (fun t => t.2.length ≤ s.1.2.length + (I x).n) (fun t as h => by omega)
    (fun t as lt h => ?_) (I x).n s.1 [] (by simp) (by simp)
  generalize (I x).simG y t.1 as _ _ = r
  rcases r with ⟨L, _ | r⟩ <;> simp <;> omega
end MaskedHiding
