import MaskedHiding.LeafProtocolDefs
import MaskedHiding.LeafFoldPhases
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds.Prog
open Top (two0)
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)
variable {h h' : ℕ → Ans K} {N : ℕ} (E : ∀ j < N, h j = h' j)

theorem h_congr {n : ℕ} {D : Fin n → Type} [∀ t, Fintype (D t)] (Q : Phase K D) {val} {x x' : Fin n → K × K}
    (t : Fin n) (hv : ∀ j (x x' : Fin n → K × K), (∀ u : Fin n, u.val < j → x u = x' u) → val j x = val j x')
    (e : ∀ u : Fin n, u.val < t → x u = x' u) : Q.h val x t = Q.h val x' t := funext fun y => by
  unfold Phase.h
  rw [hv (t + 1) _ (Function.update x' t y) fun u l => ?_]
  by_cases k : u = t
  · subst k; simp
  · have := Fin.val_ne_of_ne k
    rw [Function.update_of_ne k, Function.update_of_ne k, e u (by omega)]

include E
theorem lc_c (n j : ℕ) (l : P.q0 + 1 + 13 * n + j < N) : P.lc h n j = P.lc h' n j := E _ l
theorem xs_t (n b : ℕ) {m : ℕ} (t : Fin m) (l : P.q0 + 1 + 13 * n + (b + t) < N) :
    xs (P.lc h n) b t = xs (P.lc h' n) b t := by unfold xs; rw [P.lc_c E _ _ l]
theorem xs_c (n b m : ℕ) (l : P.q0 + 1 + 13 * n + (b + m) ≤ N) :
    (xs (P.lc h n) b : Fin m → _) = xs (P.lc h' n) b := funext fun t => P.xs_t E n b t (by omega)
theorem eta_c (l : P.q0 < N) : P.eta h = P.eta h' := by unfold eta; rw [E _ l]
theorem h0_c (l : P.q0 ≤ N) : (fun i : Fin P.q0 => h i) = fun i : Fin P.q0 => h' i :=
  funext fun i => E _ (by omega)
theorem rr_c : ∀ n, P.q0 + 13 * n ≤ N → P.rr h n = P.rr h' n
  | 0, l => by simp only [rr, P.h0_c E l]
  | n + 1, l => P.xs_c E n 0 6 (by omega)
theorem nu_c (n) (l : P.q0 + 1 + 13 * n + 12 ≤ N) : P.nu (P.lc h n) = P.nu (P.lc h' n) := by
  unfold nu; rw [P.xs_c E n 6 6 l]
theorem tA_c (W) (n : Fin 4) (l : P.q0 + 1 + 13 * n + 12 ≤ N) : P.tA h W n = P.tA h' W n := by
  unfold tA; rw [P.nu_c E n l, P.xs_c E n 0 6 (by omega), P.eta_c E (by omega)]
theorem pc_c (n) (l : P.q0 + 1 + 13 * n + 12 < N) : pc (P.lc h n) = pc (P.lc h' n) := by
  unfold pc; rw [P.lc_c E n 12 l]
theorem st_c {a a' : Fin 4 → K} : ∀ n, n ≤ 4 → P.q0 + 1 + 13 * n ≤ N → (∀ m : Fin 4, m.val < n → a m = a' m) →
    P.st h a n = P.st h' a' n
  | 0, _, l, _ => by simp only [st, P.h0_c E (by omega)]
  | n + 1, k, l, e => by
    rw [st, st, st_c n (by omega) (by omega) fun m k => e m (by omega), e _ (by simp; omega),
      P.eta_c E (by omega)]
    unfold next om uu
    rw [P.nu_c E n (by omega), P.pc_c E n (by omega), P.lc_c E n 12 (by omega), P.xs_c E n 0 6 (by omega),
      P.xs_c E n 6 6 (by omega)]
theorem wt_c (l : P.q0 + 57 ≤ N) : P.wt (P.lc h 3) = P.wt (P.lc h' 3) := by
  unfold wt; rw [P.xs_c E 3 13 4 (by omega), P.xs_c E 3 0 6 (by omega)]
theorem frob_c (l : P.q0 + 58 ≤ N) : frob (P.lc h 3) = frob (P.lc h' 3) := by
  unfold frob; rw [P.lc_c E 3 17 (by omega)]
theorem w6_c (l : P.q0 + 58 ≤ N) : P.w6 (P.lc h 3) = P.w6 (P.lc h' 3) := by
  unfold w6; rw [P.wt_c E (by omega), P.frob_c E l]
theorem w7_c (l : P.q0 + 62 ≤ N) : P.w7 (P.lc h 3) = P.w7 (P.lc h' 3) := by
  unfold w7; rw [P.w6_c E (by omega), P.xs_c E 3 18 4 (by omega)]

theorem tv_c (u f id) (i : Wi) (l : P.time i ≤ N) : P.tv h u f id i = P.tv h' u f id i := by
  have q := P.hq
  have S : ∀ n, n ≤ 4 → P.q0 + 1 + 13 * n ≤ N →
      P.st h (fun n => P.tA h (P.wit u) n + P.nu (P.lc h n) istar * id n) n
      = P.st h' (fun n => P.tA h' (P.wit u) n + P.nu (P.lc h' n) istar * id n) n := fun n k l =>
    P.st_c E n k l fun m k => by rw [P.tA_c E _ m (by omega), P.nu_c E m (by omega)]
  rcases i with i | ⟨⟨n, t⟩ | ⟨n, t⟩ | t | t | t, e⟩ <;> simp only [time] at l <;> simp only [tv, poly]
  · rw [P.rr_c E 0 l, P.h0_c E l]
  · rw [S n (by omega) (by omega), P.rr_c E n (by omega), P.eta_c E (by omega),
      h_congr _ t (fun j x x' e => by unfold valQ; rw [fold_congr _ x e]) fun v k => P.xs_t E n 0 v (by omega)]
  · rw [S n (by omega) (by omega), P.xs_c E n 0 6 (by omega), P.eta_c E (by omega),
      h_congr _ t (fun j x x' e => by unfold valR; rw [fold_congr _ x e, fold_congr _ x e])
        fun v k => P.xs_t E n 6 v (by omega)]
  · rw [S 4 (by omega) (by omega), P.xs_c E 3 0 6 (by omega),
      h_congr _ t (fun j x x' e => by unfold val5; rw [fold_congr _ x e, fold_congr _ x e])
        fun v k => P.xs_t E 3 13 v (by omega)]
  · rw [show P.val6 (P.lc h 3) = P.val6 (P.lc h' 3) by unfold val6; rw [P.w6_c E (by omega)],
      h_congr _ t (fun j x x' e => by unfold val6; rw [fold_congr _ x e, fold_congr _ x e])
        fun v k => P.xs_t E 3 18 v (by omega)]
  · rw [show P.val7 (P.lc h 3) = P.val7 (P.lc h' 3) by
        unfold val7; rw [P.w7_c E (by omega), P.xs_c E 3 18 4 (by omega)],
      h_congr _ t (fun j x x' e => by unfold val7; rw [fold_congr _ x e, fold_congr _ x e])
        fun v k => P.xs_t E 3 22 v (by omega)]

omit E in
theorem time_lt (i : Wi) : P.time i < P.q + 23 := by
  have q := P.hq
  rcases i with i | ⟨⟨n, t⟩ | ⟨n, t⟩ | t | t | t, e⟩ <;> simp only [time] <;> omega

theorem fac_c (l : P.q0 + 63 ≤ N) : P.fac h = P.fac h' := by
  funext i
  rcases i with (i | ⟨⟨n, t⟩ | ⟨n, t⟩ | t | t | t, e⟩) | n <;> simp only [fac, facR]
  · rw [P.eta_c E (by omega)]
  · rw [P.rr_c E n (by omega), P.xs_c E n 0 6 (by omega)]
  · rw [P.xs_c E n 6 6 (by omega)]
  · rw [P.xs_c E 3 13 4 (by omega)]
  · rw [P.xs_c E 3 18 4 (by omega)]
  · rw [P.xs_c E 3 22 1 (by omega)]
  · rw [P.nu_c E n (by omega), P.lc_c E n 12 (by omega)]

variable {L : Type} [Field L] [Algebra F L] {J : Type} (pF : J → F) (x : Fin 8 → K) (ξ : Fin P.ϱ → L × L)
theorem fed_c (l : P.q + 23 ≤ N) : P.fed pF x ξ h = {P.fed pF x ξ h' with β := P.lc h 3 23 0} := by
  have q := P.hq
  have a : P.al (P.lc h 3) = P.al (P.lc h' 3) := by
    unfold al; rw [P.w7_c E (by omega), P.lc_c E 3 22 (by omega)]
  have g : P.ga (P.lc h 3) = P.ga (P.lc h' 3) := by
    unfold ga; rw [P.xs_c E 3 18 4 (by omega), P.lc_c E 3 22 (by omega)]
  have t : P.tv h = P.tv h' := funext₃ fun u f id => funext fun i =>
    P.tv_c E u f id i (by have := P.time_lt i; omega)
  have A : P.tA h = P.tA h' := funext₂ fun W n => P.tA_c E W n (by omega)
  have n : ∀ n : Fin 4, P.nu (P.lc h n) = P.nu (P.lc h' n) := fun n => P.nu_c E n (by omega)
  have v : P.vv h = P.vv h' := by
    funext x pb; unfold vv
    rw [P.fac_c E (by omega), P.pc_c E 0 (by omega), P.xs_c E 3 13 4 (by omega), P.frob_c E (by omega),
      P.st_c E 4 le_rfl (by omega) fun _ _ => rfl,
      sum_congr rfl fun (n : Fin 4) _ => by rw [P.lc_c E n 12 (by omega)]]
  simp only [fed, a, g, t, A, n, v, P.fac_c E (by omega), P.wt_c E (by omega)]

theorem sel_c {T T' : Type} (pt : T → J) (pt' : T' → J) (md u m) :
    P.sel N (view (P.fed pF x ξ h) pt md u m).1 = P.sel N (view (P.fed pF x ξ h') pt' md u m).1 := by
  have q := P.hq
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ (funext fun n => ?_)) (funext fun i => ?_)) rfl) ?_
  all_goals refine if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl
  · funext b
    show ∑ r : Rw P.na, ∑ p : Fin P.k, P.b.repr (hi (P.fed pF x ξ h') u m r p) b • P.wt (P.lc h 3) r.1.1 r.1.2 p = _
    rw [P.wt_c E (by omega)]; rfl
  · show P.tA h _ n + P.nu (P.lc h n) _ * _ = _
    rw [P.tA_c E _ n (by omega), P.nu_c E n (by omega)]; rfl
  · show P.tv h _ _ _ i + _ = _
    rw [P.tv_c E _ _ _ i (by omega)]; rfl
  · rw [P.fed_c E pF x ξ (by omega)]; rfl
end MaskedHiding.LeafRounds.Prog
