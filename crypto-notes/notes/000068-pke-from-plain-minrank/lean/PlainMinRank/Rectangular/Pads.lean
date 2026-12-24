import PlainMinRank.Region.Powers
import PlainMinRank.Region.TallInstance
import PlainMinRank.Rectangular.Problems

/-!
# Common-support pads from three rectangular problems (Propositions 17.3 and 17.4)

The first problem is blown up. The second makes the right factor of its noise uniform. The third is substituted for that factor,
and for the secret. The result has fewer public families than members, so it can be composed with itself.

The paper has a separate argument for the second step (Lemma 17.1). Since our hinting circuits have a number of gates that is
linear in the length of the labels, Lemma 16.7 does the same work, with the second problem as its short pad. We use two powers of
`n` fewer rows than the paper, so that no constant factor matters. Throughout, `n = q ^ a`.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Noise

namespace Tests
variable {J M₀ R κ C : Type} [Fintype J] [Fintype M₀] [Fintype R] [Fintype κ] [Fintype C] {𝒟 : Tests} {ε : ℝ} {m b K r : ℕ}

theorem Near.minRank_transpose (h : 𝒟.Near ε (minRank m b K r) (unif _)) : 𝒟.Near ε (minRank b m K r) (unif _) := by
  rw [near_minRank_iff_hides, hides_unif_iff] at h ⊢
  rw [← law_comp (law_of_onto (fun f : Mat m r × Mat r b => (f.2ᵀ, f.1ᵀ)) fun f => ⟨(f.2ᵀ, f.1ᵀ), rfl⟩)]
  simp only [← transpose_mul]
  exact h.image (transposeAddEquiv _ _ F2).toAddMonoidHom (AddEquiv.surjective _)

/-- An instance is a pad with a public part. -/
theorem HidesCode.hasPublicPad (hard : 𝒟.HidesCode ε K (uniformProduct R κ C)) : 𝒟.HasPublicPad ε R C K (Fintype.card κ) :=
  ⟨.uniform (Fin K → Matrix R C F2), fun A => A, .refl _, _, (unif (Fin K → F2)).prod (unif (Matrix R κ F2 × Matrix κ C F2)),
    fun A ω => codeword A ω.1 + ω.2.1 * ω.2.2, _, hides_unif_iff.2 hard,
    .of_left (fun ω => ω.2.1) (fun _ ω => ω.2.2) fun _ => .const _, fun _ ω => ⟨ω.1, (add_add_cancel_right _ _).symm⟩⟩

/-- A pad is a grid of one block. -/
theorem HasPublicPad.hasGridPad {shape : ℕ → ℕ → ℕ → Prop} (pad : 𝒟.HasPublicPad ε (Fin 1 × J) (Fin 1 × M₀) K r)
    (h : shape 1 K 1) : 𝒟.HasGridPad ε (Fin 1) J M₀ r 1 shape := by
  obtain ⟨π, P, hP, pad⟩ := pad
  obtain ⟨t, ht, eq⟩ :=
    KroneckerForm.exists_of_list (π := π) (shape := shape) (fun x k => members (P x k)) (by affine) (by simpa using h)
  refine ⟨π, fun x => {T | ∃ U, T = t.map x U}, .single t ht fun _ _ h => h,
    pad.submatrix le_rfl le_rfl (.refl _) (.refl _) ?_⟩
  rintro x _ ⟨s, rfl⟩
  exact (eq x s).imp fun _ => (map_codeword members.toAddMonoidHom (P x) s).trans

end Tests

variable {l : Filter Scale} [Regime l] {a k g h : ℕ}

/-- The blow-up of the third problem expresses `n ^ 350` tall matrices by `n ^ 75` square ones. -/
theorem ThreeProblems.secret (problems : ThreeProblems l a) (large : g < a) (smaller : Reaches l k g h (a * 75) h) :
    Reaches l k g (h + a * 298) (a * 350) (h + 0) := by
  refine .of_arrow (n := 1) {(0, a * 75, 0)} h h (by simpa using smaller) ?_
  filter_upwards [problems, Regime.large (l := l) 8] with s ⟨_, _, third⟩ hq
  have hard := third.minRank_on (Fin (s.q ^ (a * 298))) (Fin (s.q ^ (a * 297))) (Fin 1 × Fin (s.q ^ (a * 350)))
    (by power_bound hq) (by simp) (by power_bound hq)
  exact ⟨_, _, _, _, _, _, .of_instance hard ⟨(0, a * 75, 0), by simp⟩, by simp, by simp, by power_bound hq, by simp⟩

variable (hints : ∀ k, HasHints l (k + 3) k)
include hints

/-- **Proposition 17.3(b),** blown up: `n ^ 100` matrices are expressed by `n ^ 75` smaller ones. -/
theorem ThreeProblems.step (problems : ThreeProblems l a) (large : g + 20 ≤ a) (smaller : Reaches l k g h (a * 75) h) :
    Reaches l k g (h + a * 298) (a * 100) (h + a * 298) := by
  refine .of_arrow (n := 2) {(0, a * 75, 0), (a * 298, a * 350, 0)} h h
    (by simpa using ⟨smaller, problems.secret (by omega) smaller⟩) (Regime.absorb (1000 * a) ?_)
  filter_upwards [problems, hints (a * 36), Regime.hasTiling l (a * 228), Regime.pos l, Regime.small (l := l),
    Regime.large (l := l) 8] with s ⟨first, ⟨c, hc, r, wide, second⟩, third⟩ ⟨M, hM, g, hg, hint⟩ tiling pos small hq
  obtain ⟨tiling⟩ := tiling.tiling (Fin (s.q ^ (a * 228))) (Option (Fin (s.q ^ (a * 75)))) (Fin (s.q ^ (a * 228 + 1))) (by simp)
    (by power_bound hq) (by simp)
  -- The first problem is the pad that Lemma 16.7 blows up, the second is its short pad, and the third is its instance.
  have base := (first.minRank_on (Fin 1 × Fin (s.q ^ (a * 100))) (Fin (s.q ^ (a * 26))) (Fin 1 × Fin (s.q ^ (a * 298))) (by simp)
    (by simp) (by power_bound hq)).hasPublicPad.hasGridPad (shape := fun r k c => r = 1 ∧ k = s.q ^ (a * 350) ∧ c = 1)
    ⟨rfl, rfl, rfl⟩
  have short := (second.minRank_on (Fin (s.q ^ (a * 228)) × Fin 1 × Fin (s.q ^ (a * 100))) (Fin r) (Fin c)
    (by simp only [Fintype.card_prod, Fintype.card_fin, one_mul]; power_bound hq) (by simp) (by simp)).hasPublicPad
  have arrow := base.arrow (N := Fin (s.q ^ (a * 70))) (G := s.q ^ (a * 36 + 4)) (Z := s.q ^ (400 * a))
    (shape' := shapesIn s.q {(0, a * 75, 0), (a * 298, a * 350, 0)}) tiling short hint (by power_bound hq) third.minRank_transpose
    (by omega) small (by simp only [Fintype.card_fin]; exact le_trans (Nat.add_le_add_right (by power_bound hq) r) wide)
    (by power_bound hq) (by power_bound hq) (by power_bound hq) (by power_bound hq)
    (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨(a * 298, a * 350, 0), by simp [← pow_add, ← Nat.mul_add]⟩) ⟨(0, a * 75, 0), by simp⟩
  exact ⟨_, _, _, _, _, _, arrow.mono (loss_le pos (8 * (s.q ^ (400 * a) * s.q ^ (400 * a))) (by power_bound hq)),
    by simp [← pow_add, ← Nat.mul_add], by simp, by simp, by power_bound hq⟩

/-- **Proposition 17.4.** The step is repeated with smaller and smaller `n`, until the entries are few enough to be the secret. -/
theorem pads_of_three_problems (problems : ∀ a, 0 < a → ThreeProblems l a) : HasPadsOfAllShapes l 2000 20 21 := by
  intro p d g hg hd hp
  have recursion (p a : ℕ) (large : 2 * g ≤ a) (room : a = 2 * g ∨ 1500 * a ≤ p) :
      Reaches l (2000 * g - 1) (g + 1) p (a * 100) p := by
    induction p using Nat.strong_induction_on generalizing a with | _ p ih => ?_
    rcases lt_or_ge p (a * 298) with small | fits
    · exact .of_entries (by omega)
    have smaller := ih (p - a * 298) (by omega) (max (2 * g) (3 * a / 4 + 1)) (by omega) (by omega)
    exact ((problems a (by omega)).step (h := p - a * 298) hints (by omega) smaller.mono).mono
  have pad := ((recursion p (d / 100 + 1) (by omega) (by omega)).mono (p' := p) (d' := d) (m' := p)).familyPad
  rwa [Nat.sub_add_cancel (by omega)] at pad

end PlainMinRank
