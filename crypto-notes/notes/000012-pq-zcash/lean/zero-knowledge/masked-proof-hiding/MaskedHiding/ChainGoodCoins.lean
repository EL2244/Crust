import MaskedHiding.ChainStopChance
import MaskedHiding.LeafChainTheorems
import MaskedHiding.SpanStatements
/-! The leaf under good coins; the stop chance on the chain. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds
variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] [Finite F] [Finite L] [Finite K] [IsScalarTower (ZMod 2) F K] (P : Prog F K)

/-- good coins -/
structure CoinsGood (h : ℕ → Ans K) : Prop where
  β : P.lc h 3 23 0 ≠ 0
  α : P.al (P.lc h 3) 32 ≠ 0
  ν : ∀ n : Fin 4, P.nu (P.lc h n) istar ≠ 0
  div : ∀ I, Prog.eqQ (Prog.xs (P.lc h 0) 0) I ≠ 0
  R1 : Submodule.span (ZMod 2) {w | ∃ y, ∃ c < 64, 8 * P.na ≤ yv y ∧ yv y < 8 * P.na + 4 ∧
    w = P.wt (P.lc h 3) 0 y (32 + c)} = ⊤
  R2 : Submodule.span F {w | ∃ r : Rw P.na, r.1.1 = 0 ∧ yv r.1.2 < 16 ∧ w = P.ga (P.lc h 3) r} = ⊤

theorem fed_coins {J T : Type} [Fintype T] (pF : J ↪ F) (x : Fin 8 → K) (ξ : Fin P.ϱ → L × L) (h : ℕ → Ans K)
    (hT : Fintype.card T ≤ 31) (pt : T ↪ J) (hK : Nat.card K = 2 ^ 128) (g : CoinsGood P h) :
    let c := P.fed pF x ξ h
    (∀ md u, (unif _).map (blocks c pt md u) = @unif (Blk P.shape F L K T) _ ⟨0⟩) ∧
    ∀ u, P.Valid x (P.wit u) → (∀ m, view c pt none u m = fill c pt (blocks c pt none u m)) ∧
      (unif _).map (view c pt (some c.β) 0) = (unif _).map (view c pt none u) := by
  intro c
  have := P.hk
  have G : Good c := by
    refine ⟨g.β, g.α, g.ν, ?_, eq_top_iff.mpr ?_, eq_top_iff.mpr ?_⟩
    · have e : P.shape.p31 = P.pd (.inl (.inl 0)) := Fin.ext P.pdEq.symm
      rw [e]
      simp only [LeafRounds.lam, EmbeddingLike.apply_eq_iff_eq, sum_ite_eq', mem_univ, if_true]
      simpa [c, Prog.fed, Prog.fac, Prog.Mv] using M_ne hK _
    · rw [← g.R1]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, i, l, a, b, rfl⟩
      exact ⟨⟨(⟨(0, y), .inr ⟨rfl, b⟩⟩, ⟨32 + i, by omega⟩), a, by simp⟩, rfl⟩
    · rw [← g.R2]
      refine Submodule.span_mono ?_
      rintro _ ⟨r, -, -, rfl⟩
      exact ⟨r, rfl⟩
  obtain ⟨a, b, d, e, -⟩ := leaf_view_model c pt G (P.interp_fed _ _ _ _ hT _ (pF.injective.comp pt.injective))
  exact ⟨a, fun u v => have k := P.complete pF x ξ h v g.div
    ⟨b u k, (e 0).trans (d u k).symm⟩⟩

variable {P} {Val Co M T Nn Sn St Wd Dg Rc J Sp V : Type} [AddCommGroup V] [Fintype J] [LinearOrder Nn] [Fintype Nn]
  [Finite Val] [Nonempty Val] [Finite St] [Finite Wd] [Finite Sn]
  (Z : Sched P L J Co M T Nn Sn St V) (c : Chunk Val Co Nn Sn St Sp)

/-- an answer holds κ ground bits and eight coins; caps as in the nonce rule; no test but the rule -/
structure Reads : Prop where
  ans : ∀ i, ∃ gb : Co → Fin (P.κ i) → Bool, (unif Val).map (fun y => (gb (c.dec y), Z.co (c.dec y))) = unif _ ∧
    ∀ y, Z.grd (i + 1) y ↔ gb y = fun _ => false
  cap : ∀ i, #{ν | Z.cap (i + 1) ν} = P.cap i
  first : (∀ y, Z.grd 0 y) ∧ ∃ ν, Z.cap 0 ν
  other : ∀ j, ∃ ν, c.cap j ν
  xt : ∀ cs y, Z.xt cs y
  n : Z.n ≤ 80

/-- On the chain: on a uniform table an attempt, on any input, makes all its calls but with
chance below 2^-165.  The record is the number of answers. -/
theorem stop_chance_chain (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) (x : Fin 8 → K)
    (fit : c.Fits (Z.iop x)) (r : Reads Z c) (H : Hsh (Z.Msg × Sp) Val Nn St Wd J _ V Dg Rc) (u : P.Tb) :
    (((unif _).bind fun O => prv (c.iop (Z.iop x)) ⟨H.h, H.init, H.ab, fun a => a.2.2.2.1.length⟩ O u).Pr
      fun a => a.1 < c.n) < 1 / 2 ^ 165 := by
  have key : ∀ k cs i, cs.length = i + 1 →
      stopP ((unif Val).map c.dec) (Z.iop x) k cs = P.rest k i (Z.hOf cs) := fun k => by
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      intro cs i e
      obtain ⟨gb, a, b⟩ := r.ans i
      have p : (Z.iop x).pass cs = fun y => (gb y = fun _ => false) ∧ P.Ok i (Z.hOf cs) (Z.co y) := by
        funext y; simp [Sched.iop, e, b, r.xt]
      have up : ∀ y, Z.hOf (y :: cs) = Function.update (Z.hOf cs) i (Z.co y) := fun y => funext fun j => by
        rcases lt_trichotomy j i with l | rfl | l
        · rw [Function.update_of_ne l.ne, Z.hOf_cons _ _ _ (by omega)]
        · rw [Function.update_self, Z.hOf_new _ _ _ e]
        · rw [Function.update_of_ne l.ne']
          simp only [Sched.hOf]
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      rw [stopP, Leaf.rest, ← a, p, e, ← r.cap i, ← Reproofs.map_map (unif Val) c.dec fun y => (gb y, Z.co y),
        ← search_map ((unif Val).map c.dec)]
      refine E_congr _ fun o => ?_
      rcases o with _ | y
      · rfl
      · exact (if_pos trivial).trans ((ih _ (i + 1) (by simp [e])).trans (by rw [up]; rfl))
  have := Z.htp
  obtain ⟨n, hn⟩ : ∃ n, Z.n = n + 1 := ⟨Z.n - 1, by omega⟩
  have z : stopP ((unif Val).map c.dec) (Z.iop x) (n + 1) [] = P.rest n 0 0 := by
    obtain ⟨ν, h⟩ := r.first.2
    obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr
      (⟨ν, by simpa⟩ : (univ.filter ((Z.iop x).cap 0)).Nonempty))
    have p : ∀ y, (Z.iop x).pass [] y := fun y => ⟨r.first.1 y, fun _ e => (by cases e), fun _ => r.xt _ _⟩
    rw [stopP, List.length_nil, e, search, E_bind, ← E_const ((unif Val).map c.dec) (P.rest n 0 0)]
    refine E_congr _ fun y => ?_
    rw [if_pos (p y), E_ret]
    exact (if_pos trivial).trans ((key _ _ 0 rfl).trans (congrArg _ (funext fun j => by simp [Sched.hOf])))
  have l6 := (passing_coins_good hF hK P.toLeaf (n := n) (by omega) (by have := r.n; omega)).2.2.1
  have rr := P.run_rest n 0
  rw [zero_add, Leaf.run, E_ret] at rr
  have cs := c.stop (Z.iop x) (unif Val) r.other c.n []
  rw [List.length_nil, zero_add, fit.n, show c.cnt 0 = 0 from rfl, Nat.sub_zero, show (Z.iop x).n = n + 1 from hn] at cs
  refine lt_of_le_of_lt ?_ (l6.trans_eq' (cs.trans (z.trans rr.symm)).symm)
  simp only [Pr, prv, attempt, E_bind, E_map]
  rw [E_comm]
  refine E_le _ fun T => ?_
  rw [E_comm]
  refine E_le _ fun ω => ?_
  rw [E_comm]
  refine E_le _ fun s => le_of_eq ?_
  have := loop_stop (c.iop (Z.iop x)) fit.num (fun as => pt (c.iop (Z.iop x)) H T
    (fun j => H.h j (((c.iop (Z.iop x)).P u).col ω j + T (s j), s j))
    (fun ms j => ((c.iop (Z.iop x)).opens ms j).map fun _ => s j)
    (((c.iop (Z.iop x)).P u).view ω (as.map Prod.snd)) as) (fun _ => rfl) c.n [] (zero_add _)
  refine Eq.trans (E_congr _ fun O => ?_) this
  exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
end MaskedHiding.HidingStatements
