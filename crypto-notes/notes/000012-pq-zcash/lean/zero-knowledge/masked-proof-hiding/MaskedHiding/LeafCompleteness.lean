import MaskedHiding.LeafProtocolDefs
import MaskedHiding.LeafStepTotals
import MaskedHiding.LeafBlockShifts
import MaskedHiding.MonicOnto
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds.Prog
open Top (two0)
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)
open Reproofs Law
variable {L : Type} [Field L] [Algebra F L] {J : Type} (pF : J → F) (x : Fin 8 → K) (ξ : Fin P.ϱ → L × L)
  (h s : ℕ → Ans K)

theorem lc3 : P.lc h 3 = fun j => h (P.q + j) := funext fun j => by rw [lc, P.hq]

theorem complete [IsScalarTower (ZMod 2) F K] {u : P.Tb} (hv : P.Valid x (P.wit u))
    (hn : ∀ I, eqQ (xs (P.lc h 0) 0) I ≠ 0) : Complete (P.fed pF x ξ h) u := fun m => by
  have t := P.total h u (hi (P.fed pF x ξ h) u m) hv (fun r p k => if_pos k) (fun I y hy => by
    funext j
    unfold wit bits
    refine sum_congr rfl fun r _ => sum_congr rfl fun p _ => ?_
    by_cases e : r.1.2 = y ∧ callOf r.1.1 p = I
    · rw [if_pos e, if_pos e]
      have : ¬ 8 * P.na ≤ yv r.1.2 := by rw [e.1]; omega
      by_cases k : p.val < 32 <;> simp [hi, tab, k, this, fed]
    · rw [if_neg e, if_neg e]) hn (LeafRounds.idle m) fun i => m.2.1 (P.pd (.inl i))
  refine t.trans ?_
  rw [v0, dot_lam, Fintype.sum_sum_type (α₁ := Wi)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases k : p.val < 32
  · rw [P.al_low _ _ k, (P.fed pF x ξ h).α0 p k, zero_mul, zero_mul]
  · simp only [hi, if_neg k]; rfl

theorem fac_bit (r : K) (b : Bool) : 1 + r + bit b = if b then r else 1 - r := by
  cases b <;> simp [bit]
  · linear_combination r * two0 (K := K)
  · linear_combination two0 (K := K)

theorem eq_link (c : Fin 6 → Bool) (u : Fin 2) : eqQ (xs s 0)
    ![(decide (u = 1), c 5), (c 4, c 3), (c 2, c 1), (c 0, false), (false, false), (false, false)]
    = Leaf.eqI s c u := by
  simp only [Leaf.eqI, eqv, Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← fac_bit]
  simp [eqQ, wQ, xs, Fin.prod_univ_succ, Leaf.r5]
  ac_rfl

theorem call_ex : ∀ a b c d e f : Bool, callOf 0 (32 + (32 * a.toNat + 16 * b.toNat + 8 * c.toNat + 4 * d.toNat
    + 2 * e.toNat + f.toNat)) = ![(false, f), (e, d), (c, b), (a, false), (false, false), (false, false)] := by
  decide +kernel
theorem call32 : ∀ u : Fin 2, callOf u 32
    = ![(decide (u = 1), false), (false, false), (false, false), (false, false), (false, false), (false, false)] := by
  decide +kernel

def mkY (a : Fin 5) (b c d : Fin 4) : Y
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem rho_link (y : Y) : ∏ t, P.wS mY t (xs s 13 t) (y t) = P.ρ s (y 0) (y 1) (y 2) (y 3) :=
  Fin.prod_univ_four _

theorem al_link : P.al s 32 = P.α32 s := by
  refine sum_congr rfl fun u _ => congrArg _ ?_
  refine (fold_succ _ _ _ _ (3 : Fin 4)).trans (sum_congr rfl fun d _ => congrArg₂ (· * ·) rfl ?_)
  refine (fold_succ _ _ _ _ (2 : Fin 4)).trans (sum_congr rfl fun c _ => congrArg₂ (· * ·) rfl ?_)
  refine (fold_succ _ _ _ _ (1 : Fin 4)).trans (sum_congr rfl fun b _ => congrArg₂ (· * ·) rfl ?_)
  refine (fold_succ _ _ _ _ (0 : Fin 4)).trans (sum_congr rfl fun a _ => congrArg₂ (· * ·) rfl ?_)
  refine (fold_zero _ _ _ _).trans ?_
  simp only [w6, frob, wt, lt_irrefl, if_false, rho_link, call32]
  rw [show eqQ (xs s 0) _ = _ from eq_link s (fun _ => false) u]
  simp [Leaf.w0]

theorem good_eq (g : P.Good (P.q + 24) h) (I) : eqQ (xs (P.lc h 0) 0) I ≠ 0 := by
  have := P.hq
  have k : ∀ (t : Fin 6) l b, 1 + P.lc h 0 (0 + t) l + bit b ≠ 0 := fun t l b => by
    have := g.2.2.2.1 1 (fun _ => ⟨P.q0 + 1 + 13 * 0 + (0 + t), by omega⟩) (fun _ => l) fun _ => b
    rw [fac_bit]; simpa [eqv, lc] using this
  exact prod_ne_zero_iff.mpr fun t _ => mul_ne_zero (k t _ _) (k t _ _)

theorem good_fed [Finite K] (hK : Nat.card K = 2 ^ 128) (g : P.Good (P.q + 24) h) :
    Good (P.fed pF x ξ h) := by
  obtain ⟨g1, g2, g3, -, g5, g6⟩ := g
  rw [← P.lc3] at g2 g5 g6
  have := P.hq; have := P.ha; have := P.hk
  refine ⟨by show P.lc h 3 23 0 ≠ 0; rw [lc3]; exact g1, by rw [← al_link] at g2; exact g2, fun n => ?_, ?_,
    eq_top_iff.mpr ?_, eq_top_iff.mpr ?_⟩
  · have := g3 (P.q0 + 1 + 13 * n.val + 6) (by omega)
    simp only [add_assoc (P.q0 + 1 + 13 * n.val)] at this
    exact this
  · have e : P.shape.p31 = P.pd (.inl (.inl 0)) := Fin.ext P.pdEq.symm
    rw [e]
    simp only [lam, EmbeddingLike.apply_eq_iff_eq, sum_ite_eq', mem_univ, if_true]
    simpa [fed, fac, Mv] using M_ne hK _
  · rw [← g5 ⟨P.na / 8, by omega⟩ ⟨P.na % 8 / 2, by omega⟩ ⟨P.na % 2 * 2, by omega⟩]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨d, c⟩, rfl⟩
    have b := fun i => Bool.toNat_le (c i)
    have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5
    have y : yv (mkY ⟨P.na / 8, by omega⟩ ⟨P.na % 8 / 2, by omega⟩ ⟨P.na % 2 * 2, by omega⟩ d) = 8 * P.na + d := by
      simp only [yv, mkY]; omega
    refine ⟨⟨(⟨(0, mkY ⟨P.na / 8, by omega⟩ ⟨P.na % 8 / 2, by omega⟩ ⟨P.na % 2 * 2, by omega⟩ d),
      .inr ⟨rfl, by rw [y]; omega⟩⟩, ⟨32 + (32 * (c 0).toNat + 16 * (c 1).toNat + 8 * (c 2).toNat
      + 4 * (c 3).toNat + 2 * (c 4).toNat + (c 5).toNat), by omega⟩), by show _ ≤ yv _; rw [y]; omega,
      by simp⟩, ?_⟩
    simp only [fed, wt, call_ex, rho_link]
    rw [if_neg (by omega), ← eq_link]; rfl
  · rw [← g6]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨c, d⟩, rfl⟩
    exact ⟨⟨(0, mkY 0 0 c d), .inl (by show 64 * 0 + 16 * 0 + 4 * c.val + d.val < _; omega)⟩,
      congrArg (· * _) (Fin.prod_univ_four _)⟩

theorem interp_fed {T : Type} [Fintype T] (hT : Fintype.card T ≤ 31) (pt : T → J)
    (hp : Function.Injective fun t => pF (pt t)) : Interp (P.fed pF x ξ h) pt := fun a => by
  have := P.hk
  let e := Fintype.equivFin T
  obtain ⟨g, hg⟩ := interp (ι := {p : Fin P.k // p.val < 31}) P.X (fun c => (P.hX c).1) (fun c => (P.hX c).2)
    (fun i => pF (pt (e.symm i))) (hp.comp e.symm.injective) (fun p => p.1.val)
    (fun n l => ⟨⟨⟨n, by omega⟩, by simp; omega⟩, rfl⟩) fun i => a (e.symm i)
  refine ⟨fun p => if k : p.val < 31 then g ⟨p, k⟩ else 0, fun p n => ?_, fun t => ?_⟩
  · have k : p.val < 31 := by by_contra k; exact n (dif_neg k)
    exact ⟨by show p.val < 32; omega, fun e => by rw [e] at k; simp at k⟩
  · have := hg (e t)
    rw [e.symm_apply_apply] at this
    rw [← this, ← Fintype.sum_subtype_add_sum_subtype fun p : Fin P.k => p.val < 31,
      sum_eq_zero (s := (univ : Finset {p : Fin P.k // ¬ _})), add_zero]
    · exact sum_congr (by congr) fun p _ => by simp only [dif_pos p.2]; exact mul_comm _ _
    · intro p _; simp only [dif_neg p.2, mul_zero]

theorem col_unif [Finite F] [Finite L] [Finite K] (u j) :
    (unif (Mask P.shape F L K)).map (fun m => col (P.fed pF x ξ h) u m j) = unif _ := by
  have := P.hk; have := P.hϱ
  have x0 : P.X 0 = 1 := (P.hX 0).1.natDegree_eq_zero.mp (P.hX 0).2
  refine unif_of_shift _ fun τ => ⟨(fun r => Pi.single ⟨0, by omega⟩ (τ.1 r), Pi.single ⟨0, by omega⟩ τ.2.1,
    Pi.single ⟨0, by omega⟩ τ.2.2.1, Pi.single ⟨0, by omega⟩ τ.2.2.2), fun m => ?_⟩
  rw [col_add _ _ _ fun r p n => by
    by_contra k; exact n (Pi.single_eq_of_ne (by rintro rfl; simp at k) _)]
  simp [fed, Pi.single_apply, x0]
end MaskedHiding.LeafRounds.Prog
