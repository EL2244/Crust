import WrittenTop.FrontCore
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
/-- a step table: a below 128, b from 128 on -/
theorem slp_step {R R' : ℕ → ℕ → K} {q} {a b : K} (e : ∀ ρ, R' q ρ = R q ρ + if ρ < 128 then a else b) (l : (N.L0.eta η q).length = 8 + N.L0.nv) :
    (∀ rs : List K, rs.length < 7 → slp N η R' rs q = slp N η R rs q) ∧ (∀ rs : List K, rs.length = 7 → slp N η R' rs q = slp N η R rs q + (b - a)) ∧
    mle ((N.L0.eta η q).take 8) (R' q) = mle ((N.L0.eta η q).take 8) (R q) + (a + (N.L0.eta η q).getD 7 0 * (b - a)) := by
  have k : ∀ rs : List K, rs.length ≤ 7 → ∀ j, folds rs (R' q) j = folds rs (R q) j + if j < 2 ^ (7 - rs.length) then a else b := fun rs n j => by
    simp only [folds_eq, e, mul_add, sum_add_distrib]; congr 1
    rw [sum_congr rfl (g := fun i => eqT rs i * if j < 2 ^ (7 - rs.length) then a else b) fun i m => ?_, ← sum_mul, sum_eq1, one_mul]
    have := mem_range.mp m
    generalize rs.length = s at *
    congr 1; interval_cases s <;> exact if_congr (by omega) rfl rfl
  refine ⟨fun rs n => ?_, fun rs n => ?_, ?_⟩
  · unfold slp; congr 1; funext i
    rw [k rs n.le, k rs n.le, if_congr (P := 2 * i + 1 < 2 ^ (7 - rs.length)) (Q := 2 * i < 2 ^ (7 - rs.length)) (by generalize rs.length = s at *; interval_cases s <;> omega) rfl rfl]; ring
  · unfold slp; rw [List.drop_of_length_le (by simp [n])]
    simp only [mle, folds_nil, k rs n.le, n]; simp; ring
  · have : (N.L0.eta η q).take 8 = (N.L0.eta η q).take 7 ++ [(N.L0.eta η q).getD 7 0] := by
      rw [List.take_add_one, List.getD, List.getElem?_eq_getElem (by omega)]; rfl
    have n : ((N.L0.eta η q).take 7).length = 7 := by simp; omega
    simp only [this, mle, folds_snoc, fold, k _ n.le, n]; simp; ring
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include z h
/-- a shift on low columns that keeps the values at the pins keeps all words before d' and the public state -/
theorem low_keep (r : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) (r' : Z.RunU N dX pre Y x enc η f' p' cs W1 W2 o1 b1' o2 F') (yE : Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits f) j))
    {g t : ℕ → K} (sg : ∀ c, ¬ Mc c → g c = 0 ∧ t c = 0) (ef : ∀ i, f' i = f i + g (i / 128)) (ep : ∀ c, p' c = p c + t c)
    (ev : ∀ q < N.L0.np, prw N η q g + (N.L0.eta η q).getD 7 0 * (prw N η q t - prw N η q g) = 0) :
    pinm N η (PR N η f' p') = pinm N η (PR N η f p) ∧ W1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f')))) = X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ∧
    W2.map (·.map (ap (pa N.L0.nv Z.sq p'))) = X2.map (·.map (ap (pa N.L0.nv Z.sq p))) ∧ F' = F ∧
    (∀ c, folds o2.2.2 f' c = folds o2.2.2 f c + g c) ∧ (∀ c, Mc c → folds o2.2.2 o2.2.1.1 c = 0) ∧
    ∀ q < N.L0.np, slp N η (PR N η f' p') o2.2.2 q = slp N η (PR N η f p) o2.2.2 q + (prw N η q t - prw N η q g) := by
  have st := fun q (l : q < N.L0.np) => slp_step (η := η) (R := PR N η f p) (R' := PR N η f' p') (q := q) (a := prw N η q g) (b := prw N η q t) (fun ρ => by
    unfold PR; split_ifs with a
    · simp only [prw, mle, ← mle_add, ef, show ∀ c, (ρ + 128 * c) / 128 = c from fun c => by omega]
    · simp only [prw, mle, ← mle_add, ← ep]) (z.len η q l)
  have off : ∀ i, ¬ Mc (i / 128) → f' i = f i := fun i n => by rw [ef, (sg _ n).1, add_zero]
  have en := env_eq (dX := dX) (x := x) (f := f') (f' := f) z fun i n => off i fun k => n (.inl k)
  obtain ⟨⟨a1, t1⟩, ⟨-, -, l3, so⟩, a2, t2⟩ := pairB z h.2 r' r
  have pm : pinm N η (PR N η f' p') = pinm N η (PR N η f p) := by
    unfold pinm; rw [vec_congr fun q l => (st q l).1 [] (by simp), vec_congr fun q l => by rw [(st q l).2.2, ev q l, add_zero]]
  have k1 : W1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f')))) = X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) :=
    map_eq a1 (pads_eq t1 (t1.2.2.2 trivial) fun j => by rw [t1.2.2.1 ⟨en.2, by rw [en.1]; exact yE⟩]; unfold d1; rw [en.1])
  have k2 : W2.map (·.map (ap (pa N.L0.nv Z.sq p'))) = X2.map (·.map (ap (pa N.L0.nv Z.sq p))) :=
    map_eq a2 (pads_eq t2 (t2.2.2.2 ⟨fun i _ => by unfold Slot.fenv; rw [en.1], fun c _ => by
        unfold sW ip; refine sum_congr rfl fun i _ => ?_
        by_cases k : Mc (i / 128)
        · rw [(so i (.inl k)).2, zero_mul, zero_mul]
        · beta_reduce; rw [off i k], fun rs n q l => (st q l).1 rs n⟩) fun j => by
      rw [t2.2.2.1 ⟨join_det _ _ _ _ _ _ _ r'.b r.b (by rw [k1]), fun i n => off i fun k => n (.inl k)⟩]
      have := (z.sq (List.range' 0 (Z.k4 + 14))[j] (by simpa using j.2)).1
      simp only [pa, trunc, ep, (sg _ fun k => (z.cols _).2 ⟨k, this⟩).2, add_zero])
  refine ⟨pm, k1, k2, ?_, fun c => ?_, fun c m => ?_, fun q l => (st q l).2.1 _ l3⟩
  · obtain ⟨s, a, c⟩ := r.d; obtain ⟨s', a', c'⟩ := r'.d
    unfold JJoinU at c c'; rw [pm] at c'
    rw [← a, ← a', show s = s' from join_det _ _ _ _ _ _ _ c c' (by rw [k1, k2])]
  · have := sum_eq1 o2.2.2; rw [l3] at this
    simp only [folds7 l3, ef, mul_add, sum_add_distrib]; congr 1
    rw [sum_congr rfl (s₁ := range 128) (g := fun ρ => eqT o2.2.2 ρ * g c) fun ρ m => by rw [show (ρ + 128 * c) / 128 = c by have := mem_range.mp m; omega], ← sum_mul]
    rw [show ∑ i ∈ range 128, eqT o2.2.2 i = 1 from this, one_mul]
  · rw [folds7 l3]; exact sum_eq_zero fun ρ n => by rw [(so _ (.inl (by rwa [show (ρ + 128 * c) / 128 = c by have := mem_range.mp n; omega]))).1, mul_zero]
include hd H
theorem dmove {D} (B : Z.Bd N dX Rel Y x Fq p0 D) (e : N.L0.pin (cs 1) = some η) (r0 : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) {w} (g4 : T4L N Fq Mc η w)
    (n4 : 4 ≤ N.L0.np) :
    let tr := fun ω : Z.Om N Y Fq => trace (fx cs) (Z.front N dX pre Y x enc none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) []
    ∃ ψ : Z.Om N Y Fq → Fin 4 → K, (∀ ω, tr ω = (tr ω).dropLast ++ [List.ofFn (ψ ω)]) ∧ ∀ τ, ∃ σ, ∀ ω, (tr (ω + σ)).dropLast = (tr ω).dropLast ∧ ψ (ω + σ) = ψ ω + τ := by
  choose X1 X2 b F r using fun ω : Z.Om N Y Fq => run_syncU (f := Z.fO N Y Fq Mc Ac Rc D ω) z h hd H r0 (ex0 ω.2.2)
  simp only [trace_play _ _ _ _ (front_run e (r _)), List.dropLast_concat]
  have sh : ∀ (g : ℕ → Fq) (t : ℕ → K), (∀ c, ¬ Mc c → (g c : K) = 0 ∧ t c = 0) → ∃ σ : Z.Om N Y Fq, ∀ ω, (∀ i, Z.fO N Y Fq Mc Ac Rc D (ω + σ) i = Z.fO N Y Fq Mc Ac Rc D ω i + g (i / 128)) ∧
      ∀ c, ex0 (ω + σ).2.2 c = ex0 ω.2.2 c + t c := fun g t sg => ⟨(0, fun i => g (i / 128), fun c => t c), fun ω =>
    ⟨congrFun (fO_add (D := D) z (fun i => g (i / 128)) (fun i n => .inl (by by_contra k; exact n (Subtype.ext (sg _ k).1))) ω), fun c => by
      unfold ex0; split_ifs with k
      · rfl
      · rw [(sg c fun m => k ((z.cols c).1 (.inl m))).2, add_zero]⟩⟩
  have yE := fun ω : Z.Om N Y Fq => (B.fix ω.1 ω.1).2
  simp only [← (fO_env (D := D) z _).1] at yE
  have ex : ∀ b : ℕ → K, ∃ g : ℕ → Fq, (∀ c, ¬ Mc c → (g c : K) = 0) ∧ ∀ q < N.L0.np, prw N η q (g ·) = b q := fun b => by
    obtain ⟨g, a, -, c⟩ := g4.1 0 b
    exact ⟨g, fun c n => by by_contra k; exact n (a c fun y => k (by rw [y]; rfl)), c⟩
  have A0 : ∀ (A t : ℕ → K), (∀ c, Mc c → A c = 0) → (∀ c, ¬ Mc c → t c = 0) → ip N.L0.nv A t = 0 := fun A t a b => sum_eq_zero fun c _ => by
    by_cases k : Mc c; exacts [by rw [a c k, zero_mul], by rw [b c k, mul_zero]]
  have lam : ∀ ω (t : ℕ → K), (∀ c, ¬ Mc c → t c = 0) → ip N.L0.nv (cf (F ω)) t = 0 := fun ω t st => by
    obtain ⟨g, sg, eg⟩ := ex fun q => prw N η q t * (N.L0.eta η q).getD 7 0 / ((N.L0.eta η q).getD 7 0 - 1)
    obtain ⟨σ, s⟩ := sh g t fun c n => ⟨sg c n, st c n⟩
    obtain ⟨-, -, -, kF, d, a, -⟩ := low_keep z h (r ω) (r (ω + σ)) (yE ω) (fun c n => ⟨sg c n, st c n⟩) (s ω).1 (s ω).2 fun q l => by
      have := sub_ne_zero.mpr (g4.2 q l); rw [eg q l]; field_simp; ring
    have e1 := run_eU z h hd (fO_hon z B ω) (r ω); have e2 := run_eU z h hd (fO_hon z B (ω + σ)) (r (ω + σ))
    have := A0 _ _ a sg
    simp only [kF, ip, d, (s ω).2, mul_add, sum_add_distrib] at e1 e2 this ⊢
    linear_combination e1 - e2 - this
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' n4
  have sp : ∀ (a b : K) (s : ℕ → K), ([a, b] ++ vec N.L0.np s).take (N.L0.np - 2) = [a, b] ++ vec m s ∧ ([a, b] ++ vec N.L0.np s).drop (N.L0.np - 2) = List.ofFn fun i : Fin 4 => s (m + i) := fun a b s => by
    have : [a, b] ++ vec N.L0.np s = ([a, b] ++ vec m s) ++ List.ofFn fun i : Fin 4 => s (m + i) := by simp [hm, vec, List.range_succ, List.ofFn_succ]
    rw [this]; exact ⟨List.take_left' (by simp [vec, hm]), List.drop_left' (by simp [vec, hm])⟩
  simp only [m8M, Option.elim, m8, sp]
  refine ⟨_, fun _ => rfl, fun τ => ?_⟩
  let τ' := fun q => if m ≤ q then ex0 τ (q - m) else 0
  obtain ⟨g, sg, eg⟩ := ex fun q => - (τ' q * (N.L0.eta η q).getD 7 0)
  obtain ⟨t, st, et⟩ := ex fun q => τ' q * (1 - (N.L0.eta η q).getD 7 0)
  obtain ⟨σ, s⟩ := sh g (t ·) fun c n => ⟨sg c n, st c n⟩
  refine ⟨σ, fun ω => ?_⟩
  obtain ⟨k0, k1, k2, kF, d, a, sl⟩ := low_keep z h (r ω) (r (ω + σ)) (yE ω) (fun c n => ⟨sg c n, st c n⟩) (s ω).1 (s ω).2 fun q l => by rw [eg q l, et q l]; ring
  replace sl : ∀ q < N.L0.np, _ = _ + τ' q := fun q l => (sl q l).trans (by rw [eg q l, et q l]; ring)
  refine ⟨?_, funext fun i => by rw [sl _ (by omega)]; simp [τ', ex0]⟩
  have a1 := A0 _ _ a sg; have a2 := A0 _ _ a st; have a3 := lam ω _ sg; have a4 := lam ω _ st
  rw [k0, k1, k2, kF, vec_congr (n := m) fun q l => by rw [sl q (by omega), show τ' q = 0 from if_neg (by omega), add_zero]]
  congr 4
  · simp only [ip, d, mul_add, sum_add_distrib] at a1 ⊢; rw [a1, add_zero]
  · congr 1
    simp only [ip, d, (s ω).2, mul_add, mul_sub, sub_mul, sum_add_distrib, sum_sub_distrib] at a1 a2 a3 a4 ⊢
    linear_combination a1 - a2 - a3 + a4
end MkG
end TowerProofs
