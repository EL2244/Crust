import MaskedHiding.LeafFedDefs
import MaskedHiding.TopUniformWords
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace LeafRounds
variable {s : Shape} {F L K In : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K]
  [Algebra F L] [Algebra (ZMod 2) K]
variable {J T : Type} (c : Fed s F L K In J) (pt : T → J) (md : Option K) (u : In)
  (x σ : Mask s F L K)
open Top (two0)

theorem dot_add (a b d : s.Pl → K) : dot a (b + d) = dot a b + dot a d := by
  simp [dot, mul_add, sum_add_distrib]
theorem ψ_add (f g : Tb s F) : ψ c (f + g) = ψ c f + ψ c g := by
  funext l; simp [ψ, add_smul, sum_add_distrib]
theorem ψ_zero : ψ c 0 = 0 := by funext l; simp [ψ]
theorem dot_zero (a : s.Pl → K) : dot a 0 = 0 := by simp [dot]
theorem dot_single (a : s.Pl → K) (p) (y : K) : dot a (Pi.single p y) = a p * y := by
  simp [dot, Pi.single_apply]
theorem lam_off (p) (h : ∀ i, s.pd i ≠ p) : lam c p = 0 := by simp [lam, h]
theorem lam32 : lam c s.p32 = 0 := lam_off c _ s.pd32
theorem dot_lam (π : s.Pl → K) : dot (lam c) π = ∑ i, c.fac i * π (s.pd i) := by
  simp only [dot, lam, sum_mul]; rw [sum_comm]; simp
theorem tab_add (h : ∀ r p, σ.1 r p ≠ 0 → s.low p ∨ s.ring r) : tab c u (x + σ) = tab c u x + σ.1 := by
  funext r p; simp only [tab, Pi.add_apply, Prod.fst_add]; split_ifs with k
  · rfl
  · rw [show σ.1 r p = 0 by by_contra n; exact k (h r p n), add_zero]

/-- shifts on low places of rows and off the pads of π -/
structure Late (σ : Mask s F L K) : Prop where
  f : ∀ r p, σ.1 r p ≠ 0 → s.low p
  π : ∀ i, σ.2.1 (s.pd i) = 0
variable {σ}
theorem hi_low (h : ∀ r p, σ.1 r p ≠ 0 → s.low p) : hi c u (x + σ) = hi c u x := by
  funext r p; simp only [hi, tab_add c u x σ fun r p n => .inl (h r p n), Pi.add_apply]; split_ifs with k
  · rfl
  · rw [show σ.1 r p = 0 by by_contra n; exact k (h r p n), add_zero]
theorem Late.tab (h : Late σ) : tab c u (x + σ) = tab c u x + σ.1 := tab_add c u x σ fun r p n => .inl (h.f r p n)
theorem Late.pub (h : Late σ) : pub c u (x + σ) = pub c u x := by
  have i : idle (x + σ) = idle x := funext fun l => by simp [idle, h.π]
  unfold LeafRounds.pub av wv
  simp only [hi_low c u x h.f, i, Prod.snd_add, Prod.fst_add, Pi.add_apply, h.π, add_zero]
theorem Late.v0 (h : Late σ) : v0 c u (x + σ) = v0 c u x := by
  have a : dot c.α (ψ c σ.1) = 0 := sum_eq_zero fun p _ => by
    by_cases k : s.low p
    · rw [c.α0 p k, zero_mul]
    · rw [ψ, sum_eq_zero, mul_zero]; intro r _
      rw [show σ.1 r p = 0 by by_contra n; exact k (h.f r p n), zero_smul]
  have b : dot (lam c) σ.2.1 = 0 := by simp [dot_lam, h.π]
  simp only [LeafRounds.v0, h.tab, ψ_add, dot_add, Prod.snd_add, Prod.fst_add, a, b, add_zero]
theorem Late.e2 (h : Late σ) : e2 c u (x + σ) = e2 c u x + dot (lam c) (ψ c σ.1) := by
  simp only [LeafRounds.e2, h.tab, ψ_add, dot_add]
theorem Late.e1 (h : Late σ) : e1 c md u (x + σ) = e1 c md u x + (dot c.α σ.2.1 + dot (lam c) σ.2.2.1) := by
  simp only [LeafRounds.e1, h.pub, h.v0, Prod.snd_add, Prod.fst_add, dot_add]; ring
theorem e3_add : e3 c (x + σ) = e3 c x + dot c.α σ.2.2.1 := by simp only [e3, Prod.snd_add, Prod.fst_add, dot_add]
theorem Late.χ (h : Late σ) (p) : χ c u (x + σ) p
    = χ c u x p + (ψ c σ.1 p + c.β * σ.2.1 p + c.β ^ 2 * σ.2.2.1 p) := by
  simp only [LeafRounds.χ, h.tab, ψ_add, Prod.snd_add, Prod.fst_add, Pi.add_apply]; ring
theorem Late.gv (h : Late σ) : gv c u (x + σ) = gv c u x + c.G σ := by
  simp only [LeafRounds.gv, h.tab, ← map_add]; rfl
theorem col_add (h : ∀ r p, σ.1 r p ≠ 0 → s.low p) (j) : col c u (x + σ) j = col c u x j +
    (fun r => ∑ p, c.ev j p * σ.1 r p, ∑ p, c.ev j p • σ.2.1 p, ∑ p, c.ev j p • σ.2.2.1 p,
      ∑ p, c.ev0 j p * σ.2.2.2 p) := by
  simp only [col, tab_add c u x σ fun r p n => .inl (h r p n), Pi.add_apply, Prod.snd_add, Prod.fst_add,
    mul_add, smul_add, sum_add_distrib]; rfl

variable [Finite F] [Finite L] [Finite K] [Finite T]
theorem pub_unif (h : Good c) : (unif (Mask s F L K)).map (pub c u) = unif _ := by
  refine UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_)
    (unif_of_shift _ fun τ => ?_))
  · refine ⟨(0, Function.extend s.pd (Sum.elim τ 0) 0, 0), fun x => ?_⟩
    have i : idle (x + ((0, Function.extend s.pd (Sum.elim τ 0) 0, 0) : Mask s F L K)) = idle x :=
      funext fun l => by simp [idle, s.pd.injective.extend_apply]
    unfold av wv
    rw [hi_low c u x (by simp), i]
    exact ⟨rfl, funext fun k => by simp [s.pd.injective.extend_apply, add_assoc]⟩
  · refine ⟨(0, Function.extend s.pd (Sum.elim 0 fun l => τ l / c.ν l) 0, 0), fun x => ?_⟩
    unfold av
    rw [hi_low c u x (by simp)]
    exact ⟨rfl, funext fun k => by
      simp [idle, s.pd.injective.extend_apply, add_assoc, mul_add, mul_div_cancel₀ _ (h.ν k)]⟩
  · have : ∀ j, ∃ b : {q : s.Rw × s.Pl // s.ring q.1 ∧ ¬ s.low q.2} → ZMod 2,
        ∑ q, b q • c.wt q.1.1 q.1.2 = τ j :=
      fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (by rw [h.R1]; trivial)
    choose b hb using this
    let f : Tb s F := fun r p => if k : s.ring r ∧ ¬ s.low p then ∑ j, b j ⟨(r, p), k⟩ • c.b j else 0
    refine ⟨(f, 0), fun x => funext fun j => ?_⟩
    have e : hi c u (x + (f, 0)) = hi c u x + f := by
      funext r p
      simp only [hi, tab_add c u x (f, 0) fun r p n => .inr (by by_contra k; simp [f, k] at n), Pi.add_apply]
      split_ifs with k <;> simp [f, k]
    simp only [e, Sv, Pi.add_apply, map_add, Finsupp.add_apply, add_smul, sum_add_distrib, ← hb j]
    congr 1
    rw [← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype fun q : s.Rw × s.Pl =>
      s.ring q.1 ∧ ¬ s.low q.2, sum_eq_zero (s := (univ : Finset {q : s.Rw × s.Pl // ¬ _})), add_zero]
    · exact sum_congr rfl fun q _ => by simp [f, dif_pos q.2, Finsupp.single_apply]
    · intro q _; simp only [f, dif_neg q.2]; simp

theorem e_mv (h : Good c) (τ : K × K × K) : ∃ σ : Mask s F L K, Late σ ∧ c.G σ = 0 ∧
    dot (lam c) (ψ c σ.1) = τ.1 ∧ dot c.α σ.2.1 + dot (lam c) σ.2.2.1 = τ.2.1 ∧ dot c.α σ.2.2.1 = τ.2.2 := by
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (show τ.1 / lam c s.p31 ∈ _ by rw [h.R2]; trivial)
  let f : Tb s F := fun r => Pi.single s.p31 (b r)
  let π : s.Pl → K := Pi.single s.p32 (τ.2.1 / c.α s.p32)
  let μ : s.Pl → K := Pi.single s.p32 (τ.2.2 / c.α s.p32)
  obtain ⟨f0, h0⟩ := c.G0 (-c.G (f, π, μ, 0))
  refine ⟨(f, π, μ, f0), ⟨fun r p n => ?_, fun i => Pi.single_eq_of_ne (s.pd32 i) _⟩, ?_, ?_, ?_, ?_⟩
  · by_cases k : p = s.p31
    · exact k ▸ s.l31
    · exact (n (Pi.single_eq_of_ne k _)).elim
  · rw [show ((f, π, μ, f0) : Mask s F L K) = (f, π, μ, 0) + (0, 0, 0, f0) by simp, map_add, h0]; simp
  · have : ψ c f = Pi.single s.p31 (τ.1 / lam c s.p31) := funext fun p => by
      by_cases k : p = s.p31 <;> simp [ψ, f, k, hb]
    rw [this, dot_single, mul_div_cancel₀ _ h.lam]
  · simp [π, μ, dot_single, lam32, mul_div_cancel₀ _ h.α]
  · simp [μ, dot_single, mul_div_cancel₀ _ h.α]

theorem e_given (h : Good c) : UnifGiven (unif (Mask s F L K)) (fun x => (pub c u x, gv c u x))
    fun x => (e2 c u x, e1 c md u x, e3 c x) :=
  given_of_shift _ _ fun τ => by
    obtain ⟨σ, l, a, b, d, e⟩ := e_mv c h τ
    exact ⟨σ, fun x => by simp only [l.pub, l.gv, l.e2, l.e1, e3_add, a, b, d, e, add_zero, true_and]; rfl⟩

theorem interpK (hI : Interp c pt) (a : T → K) : ∃ h : s.Pl → K,
    (∀ p, h p ≠ 0 → s.low p ∧ p ≠ s.p31) ∧ ∀ t, ∑ p, c.ev (pt t) p • h p = a t := by
  have := Fintype.ofFinite T
  choose g h1 h2 using fun t => hI (Pi.single t 1)
  refine ⟨fun p => ∑ t, g t p • a t, fun p n => ?_, fun t => ?_⟩
  · obtain ⟨t, -, k⟩ := exists_ne_zero_of_sum_ne_zero n
    exact h1 t p fun e => k (by rw [e, zero_smul])
  · simp only [smul_sum, smul_smul]; rw [sum_comm]
    simp [← sum_smul, h2, Pi.single_apply]

theorem blocks_unif (h : Good c) (hI : Interp c pt) :
    (unif (Mask s F L K)).map (blocks c pt md u) = unif _ := by
  have : Nonempty K := ⟨0⟩
  have : Nonempty F := ⟨0⟩
  have : Nonempty L := ⟨0⟩
  have n2 : s.p32 ≠ s.p31 := fun e => s.l32 (e ▸ s.l31)
  have hβ := h.β; have hα := h.α; have hl := h.lam
  refine UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_)
    (UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_)
    (UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (UnifGiven.unif (given_of_shift _ _ fun τ => ?_)
    (pub_unif c u h))))))
  · obtain ⟨f0, h0⟩ := c.G0 τ
    have l : Late ((0, 0, 0, f0) : Mask s F L K) := ⟨by simp, by simp⟩
    refine ⟨_, fun x => ⟨?_, by rw [l.gv, h0]⟩⟩
    simp [l.pub, l.e2, l.e1, e3_add, l.χ, col_add c u x l.f, ψ_zero, dot_zero]
    exact funext fun t => Prod.ext (funext fun r => by simp) rfl
  · choose f f1 f2 using fun r => hI fun t => (τ t).1 r
    obtain ⟨π, p1, p2⟩ := interpK c pt hI fun t => (τ t).2
    have z : ∀ g : s.Pl → K, (∀ p, ¬ (s.low p ∧ p ≠ s.p31) → g p = 0) → dot c.α g = 0 ∧ dot (lam c) g = 0 :=
      fun g k => ⟨sum_eq_zero fun p _ => by
        by_cases m : s.low p
        · rw [c.α0 p m, zero_mul]
        · rw [k p fun a => m a.1, mul_zero], by
        rw [dot_lam]; exact sum_eq_zero fun i _ => by rw [k _ fun a => a.2 (s.pdl i a.1), mul_zero]⟩
    have zπ : ∀ p, ¬ (s.low p ∧ p ≠ s.p31) → π p = 0 := fun p k => by by_contra n; exact k (p1 p n)
    have zψ : ∀ p, ¬ (s.low p ∧ p ≠ s.p31) → ψ c f p = 0 := fun p k => sum_eq_zero fun r _ => by
      rw [show f r p = 0 by by_contra n; exact k (f1 r p n), zero_smul]
    have zμ := z (fun p => -(ψ c f p + c.β * π p) / c.β ^ 2) fun p k => by simp [zπ p k, zψ p k]
    have l : Late ((f, π, fun p => -(ψ c f p + c.β * π p) / c.β ^ 2, 0) : Mask s F L K) :=
      ⟨fun r p n => (f1 r p n).1, fun i => zπ _ fun a => a.2 (s.pdl i a.1)⟩
    refine ⟨(f, π, fun p => -(ψ c f p + c.β * π p) / c.β ^ 2, 0), fun x => ⟨?_, funext fun t => by
      simp only [col_add c u x l.f, f2, p2]; rfl⟩⟩
    simp only [l.pub, l.e2, l.e1, e3_add, l.χ, z _ zπ, z _ zψ, zμ, add_zero,
      mul_div_cancel₀ _ (pow_ne_zero 2 hβ), add_neg_cancel]
  · let m0 : s.Pl → K := fun p => if k : p ≠ s.p31 then τ ⟨p, k⟩ / c.β ^ 2 else 0
    let a := -dot c.α m0 / c.α s.p32
    let μ : s.Pl → K := m0 + Pi.single s.p32 a
      + Pi.single s.p31 ((c.α s.p32 * (c.β * a) - dot (lam c) m0) / lam c s.p31)
    have l : Late ((0, Pi.single s.p32 (-(c.β * a)), μ, 0) : Mask s F L K) :=
      ⟨by simp, fun i => Pi.single_eq_of_ne (s.pd32 i) _⟩
    refine ⟨(0, Pi.single s.p32 (-(c.β * a)), μ, 0), fun x => ⟨?_, funext fun p => ?_⟩⟩
    · simp only [l.pub, l.e2, l.e1, e3_add, ψ_zero, dot_zero, μ, dot_add, dot_single, lam32, c.α0 _ s.l31,
        mul_div_cancel₀ _ hl, a, mul_div_cancel₀ _ hα]
      simp
    · simp only [l.χ, ψ_zero, μ, Pi.add_apply, Pi.single_eq_of_ne p.2, m0, dif_pos p.2, Pi.single_apply]
      split_ifs <;> simp <;> field_simp
      ring
  · obtain ⟨σ, l, a, b, d, e⟩ := e_mv c h (0, 0, τ)
    exact ⟨σ, fun x => by simp only [l.pub, l.e2, l.e1, e3_add, b, d, e, add_zero, true_and]⟩
  · obtain ⟨σ, l, a, b, d, e⟩ := e_mv c h (0, τ, 0)
    exact ⟨σ, fun x => by simp only [l.pub, l.e2, l.e1, b, d, add_zero, true_and]⟩
  · obtain ⟨σ, l, a, b, d, e⟩ := e_mv c h (τ, 0, 0)
    exact ⟨σ, fun x => by simp only [l.pub, l.e2, b, true_and]⟩

def Ok : Prop := md.elim (Complete c u) fun β0 => c.β = β0

theorem vprime (hβ : c.β ≠ 0 ∨ md = none) (ho : Ok c md u) : e2 c u x + c.β * c.v (pub c u x)
    + c.β ^ 2 * e1 c md u x + c.β ^ 3 * e3 c x = ∑ p, (lam c p + c.β * c.α p) * χ c u x p := by
  have : ∑ p, (lam c p + c.β * c.α p) * χ c u x p = e2 c u x + c.β * v0 c u x
      + c.β ^ 2 * (dot c.α x.2.1 + dot (lam c) x.2.2.1) + c.β ^ 3 * e3 c x := by
    simp only [e2, v0, e3, dot, χ, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [this]
  rcases md with _ | b
  · rw [show c.v _ = _ from ho x]; simp [e1]
  · cases (show c.β = b from ho)
    have := hβ.resolve_right (by simp)
    simp only [e1, Option.elim]; field_simp
    linear_combination (c.β * c.v (pub c u x)) * two0 (K := K)

theorem view_fill (h : Good c) (ho : Ok c md u) : view c pt md u x = fill c pt (blocks c pt md u x) := by
  have hβ := h.β
  have e : (fill c pt (blocks c pt md u x)).2.1 = χ c u x := funext fun p => by
    simp only [fill, blocks]
    split_ifs with k
    · rfl
    · rw [not_not.mp k, vprime c md u x (.inl hβ) ho, div_eq_iff h.lam, Fintype.sum_eq_add_sum_subtype_ne _ s.p31,
        c.α0 _ s.l31]
      linear_combination (∑ q : {p // p ≠ s.p31}, (lam c q.1 + c.β * c.α q.1) * χ c u x q.1) * two0 (K := K)
  refine Prod.ext rfl (Prod.ext e.symm (funext fun t => ?_))
  have m : (∑ p, c.ev (pt t) p • (fill c pt (blocks c pt md u x)).2.1 p + ∑ r, (col c u x (pt t)).1 r • c.γ r
      + c.β * (col c u x (pt t)).2.1) / c.β ^ 2 = (col c u x (pt t)).2.2.1 := by
    rw [e, div_eq_iff (pow_ne_zero 2 hβ)]
    simp only [col, sum_smul]
    rw [sum_comm (s := (univ : Finset s.Rw))]
    simp only [χ, ψ, mul_sum, sum_mul, ← sum_add_distrib, mul_smul, ← smul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [Algebra.smul_def (c.ev _ _)]
    linear_combination (algebraMap F K (c.ev (pt t) p) * (∑ r, tab c u x r p • c.γ r + c.β * x.2.1 p))
      * two0 (K := K)
  show col c u x (pt t) = ((col c u x (pt t)).1, (col c u x (pt t)).2.1, _, c.back _ _ _ _ _)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext m.symm ?_))
  exact (c.hback _ _ _ _ _).trans (congrArg _ m.symm)

theorem view_law (h : Good c) (hI : Interp c pt) (ho : Ok c md u) :
    (unif (Mask s F L K)).map (view c pt md u) = sim c pt := by
  rw [sim, ← blocks_unif c pt md u h hI]
  exact ext_E fun f => by simp only [E_map, view_fill c pt md u _ h ho]
end LeafRounds
end MaskedHiding
