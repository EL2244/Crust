import MaskedHiding.TopSimulation
import MaskedHiding.EarlyProverDefs
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)
variable [Finite E] [Finite K] [Finite T] (u : In)

def Md (md : Option K) : Prop := ∀ z, md = some z → z ≠ 0 ∧ z ≠ 1

theorem cw_sh {md : Option K} (hm : Md md) (x lo) (π : Pl s → K) (h : ∀ p, π (.inr (.inl p)) = 0) :
    cw P c md u (x + sh lo 0 0 π) = cw P c md u x + dot (A1 c) π := by
  have a : ∀ pb, dot (lamf c pb) π = 0 := fun pb => by simp [dot, Fintype.sum_sum_type, lamf, h]
  have b : ∀ pb, dot (lamf c pb) (D1 c (t0 lo 0 0)) = 0 := fun pb => by
    simp [dot, Fintype.sum_sum_type, lamf, D1, t0]
  rcases md with _ | z
  · simp only [cw, Option.elim, c2, pub_sh P c u x lo 0 π h, tab_sh, D1_add, piR_sh, dot_add, add_dot,
      a, b, c0_t0]
    ring
  · obtain ⟨h0, h1⟩ := hm z rfl
    simp only [cw, Option.elim, c2star, pub_sh P c u x lo 0 π h, D2_sh, c0_sh, dot_add]
    have : dot (A2 c z (pub P c u x)) (fun p => (1 + z) * D1 c (t0 lo 0 0) p + z * π p)
        = (1 + z) ^ 2 * dot (A1 c) (D1 c (t0 lo 0 0)) + (z + z ^ 2) * dot (A1 c) π
          + (z + z ^ 2) * dot (lamf c (pub P c u x)) (D1 c (t0 lo 0 0))
          + z ^ 2 * dot (lamf c (pub P c u x)) π := by
      simp only [dot, A2, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [this, a, b, c0_t0, div_add' _ _ _ (zz_ne h0 h1)]
    congr 1; ring

theorem low_fix {md : Option K} (hm : Md md) (x lo) (h : s.Lo → K) :
    (pub P c u (x + sh lo 0 0 (Sum.elim h 0)), c0 P c u (x + sh lo 0 0 (Sum.elim h 0)),
      cw P c md u (x + sh lo 0 0 (Sum.elim h 0))) = (pub P c u x, c0 P c u x, cw P c md u x) := by
  rw [pub_sh _ _ _ _ _ _ _ (fun _ => rfl), c0_sh, cw_sh P c u hm _ _ _ fun _ => rfl]
  simp [dot, Fintype.sum_sum_type, A1_lo]

theorem low_mv (h4 : T4 c ev) {md : Option K} (hm : Md md) (τ : (Ro s → s.Jn → K) × (s.Jn → K)) :
    ∃ σ, ∀ x, (pub P c u (x + σ), c0 P c u (x + σ), cw P c md u (x + σ))
      = (pub P c u x, c0 P c u x, cw P c md u x) ∧
      (Rj c (tab P u (x + σ)), atPin c (piR (x + σ))) = (Rj c (tab P u x), atPin c (piR x)) + τ := by
  obtain ⟨lo, -, b⟩ := mv6 c ev h4 (0, τ.1)
  obtain ⟨h, hh⟩ := mvP c ev h4 τ.2
  refine ⟨sh lo 0 0 (Sum.elim h 0), fun x => ⟨low_fix P c u hm x lo h, ?_⟩⟩
  simp only [tab_sh, Rj_add, b, piR_sh, atPin_add, hh]; rfl

theorem low_given (h4 : T4 c ev) {md : Option K} (hm : Md md) : UnifGiven (unif (Mask s E K))
    (fun x => (pub P c u x, c0 P c u x, cw P c md u x))
    (fun x => (Rj c (tab P u x), atPin c (piR x))) := given_of_shift _ _ (low_mv P c ev u h4 hm)

theorem d1_given (h4 : T4 c ev) {md : Option K} (hm : Md md) : UnifGiven (unif (Mask s E K))
    (fun x => ((pub P c u x, c0 P c u x, cw P c md u x),
      pinTab c (Rj c (tab P u x)) (atPin c (piR x)))) (d1 P c u) := by
  refine given_of_shift _ _ fun τ => ?_
  obtain ⟨σ, h⟩ := low_mv P c ev u h4 hm (fun _ j => τ j * c.ηs j, fun j => τ j * (1 + c.ηs j))
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨a, b⟩ := h x
  obtain ⟨b, b'⟩ := Prod.ext_iff.mp b
  simp only [Prod.fst_add, Prod.snd_add] at b b'
  refine ⟨Prod.ext a (funext fun j => funext fun ρ => ?_), funext fun j => ?_⟩
  · simp only [pinTab, b, b', Pi.add_apply]
    linear_combination (τ j * c.ηs j * (1 + c.ηs j)) * two0 (K := K)
  · simp only [d1, atPin_D1, b, b', Pi.add_apply, mul_add, sum_add_distrib, ← sum_mul, eqw_sum]
    linear_combination (τ j * c.ηs j) * two0 (K := K)

theorem eqw_bit {m : ℕ} (r : Fin m → K) (k : Fin m) :
    ∑ i, eqw r i * (if i k then 1 else 0) = r k := by
  have : ∀ i : Fin m → Bool, eqw r i * (if i k then 1 else 0)
      = ∏ j, ((1 + r j + if i j then 1 else 0) * if j = k then (if i j then 1 else 0) else 1) := by
    intro i; rw [prod_mul_distrib, eqw]; simp
  simp only [this]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun j (b : Bool) =>
    (1 + r j + if b then 1 else 0) * if j = k then (if b then 1 else 0) else 1]
  rw [prod_eq_single k]
  · simp; linear_combination two0 (K := K)
  · intro j _ hj; simp [hj]; linear_combination (1 + r j) * two0 (K := K)
  · simp

theorem mle_aff (a : K) (b r : Fin s.m → K) :
    mle (s := s) (fun ρ => a + ∑ k, b k * if ρ k then 1 else 0) r = a + ∑ k, b k * r k := by
  simp only [mle, mul_add, sum_add_distrib, ← sum_mul, eqw_sum, one_mul, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← eqw_bit r k, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem pinWords_onto (τ : s.Jn → K × (Fin s.m → K)) : ∃ G, pinWords c G = τ := by
  refine ⟨fun j ρ => ((τ j).1 - ∑ k, (τ j).2 k * c.pr j k) + ∑ k, (τ j).2 k * if ρ k then 1 else 0,
    funext fun j => Prod.ext ?_ (funext fun i => ?_)⟩
  · simp only [pinWords, mle_aff]; ring
  · simp only [pinWords, mle_aff]
    have : ∑ k, (τ j).2 k * foldPt c j i 1 k = ∑ k, (τ j).2 k * foldPt c j i 0 k + (τ j).2 i := by
      have : ∀ k, (τ j).2 k * foldPt c j i 1 k
          = (τ j).2 k * foldPt c j i 0 k + if k = i then (τ j).2 k else 0 := by
        intro k; unfold foldPt
        by_cases h : k = i
        · simp [h]
        · simp [h]
      simp [this, sum_add_distrib]
    rw [this]
    linear_combination (((τ j).1 - ∑ k, (τ j).2 k * c.pr j k) + ∑ k, (τ j).2 k * foldPt c j i 0 k)
      * two0 (K := K)

theorem pinWords_add (G G' : s.Jn → Ro s → K) :
    pinWords c (G + G') = pinWords c G + pinWords c G' := by
  funext j
  refine Prod.ext ?_ (funext fun i => ?_) <;> simp [pinWords, mle, mul_add, sum_add_distrib]
  ring

theorem pins_given (h4 : T4 c ev) {md : Option K} (hm : Md md) : UnifGiven (unif (Mask s E K))
    (fun x => (pub P c u x, c0 P c u x, cw P c md u x)) (pins P c u) := by
  refine given_of_shift _ _ fun τ => ?_
  obtain ⟨G, rfl⟩ := pinWords_onto c τ
  obtain ⟨σ, h⟩ := low_mv P c ev u h4 hm (fun ρ j => G j ρ / (1 + c.ηs j), 0)
  refine ⟨σ, fun x => ⟨(h x).1, ?_⟩⟩
  obtain ⟨b, b'⟩ := Prod.ext_iff.mp (h x).2
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at b b'
  simp only [pins, b, b', ← pinWords_add]
  congr 1; funext j ρ
  simp only [pinTab, Pi.add_apply, mul_add, mul_div_cancel₀ _ (one_add_ne (h4.2 j))]; ring

theorem w2_given : UnifGiven (unif (Mask s E K))
    (fun x => ((w1 P c u x, ab P c u x), Sv P c (tab P u x), c0 P c u x)) (w2 P c u) :=
  given_of_shift _ _ fun τ => by
    obtain ⟨π, a⟩ := mv4 P c u τ
    exact ⟨sh 0 0 0 π, fun x => ⟨by simp [w1_sh, ab_sh, c0_sh, Sv_sh], a x⟩⟩

theorem cw_given (h2 : T2 c) {md : Option K} (hm : Md md) : UnifGiven (unif (Mask s E K))
    (fun x => (pub P c u x, c0 P c u x)) (cw P c md u) :=
  given_of_shift _ _ fun τ => by
    obtain ⟨p, hp⟩ := ring_ne c h2
    refine ⟨sh 0 0 0 (Pi.single (.inr (.inr (.inl p))) (τ / A1 c (.inr (.inr (.inl p))))), fun x => ?_⟩
    rw [pub_sh _ _ _ _ _ _ _ (fun _ => by simp), c0_sh, cw_sh P c u hm _ _ _ fun _ => by simp]
    simp [dot, Pi.single_apply, mul_div_cancel₀ _ hp]

theorem u123 (hR : P.Rd) (h1 : T1a P c) (h2 : T2 c) : (unif (Mask s E K)).map
    (fun x => ((w1 P c u x, ab P c u x), Sv P c (tab P u x), c0 P c u x)) = unif _ := by
  refine UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (u12 P c u hR h1)
  obtain ⟨ri, a, b⟩ := mv3 P c h2 τ
  refine ⟨sh 0 0 ri 0, fun x => ⟨by simp [w1_sh, ab_sh], ?_⟩⟩
  simp only [c0, tab_sh, Sv_add, D1_add, dot_add, a, b]; rfl

theorem u12S (hR : P.Rd) (h1 : T1a P c) (h2 : TX c) : (unif (Mask s E K)).map
    (fun x => ((w1 P c u x, ab P c u x), Sv P c (tab P u x))) = unif _ := by
  refine UnifGiven.unif (given_of_shift _ _ fun τ => ?_) (u12 P c u hR h1)
  obtain ⟨ri, a⟩ := mv3' P c h2 τ
  refine ⟨sh 0 0 ri 0, fun x => ⟨by simp [w1_sh, ab_sh], ?_⟩⟩
  simp only [tab_sh, Sv_add, a]
end Top
end MaskedHiding
