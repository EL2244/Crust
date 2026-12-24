import OneHardCode.Stretch.RankPad
import OneHardCode.Stretch.Combine
import OneHardCode.Rules.Draws
import PlainMinRank.OnePoint.Recursion
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.GrowthTactic

/-!
# Common-support pads (Lemma 16.1)

The note on plain MinRank builds pads on families from support learning, against any class of attackers (its Proposition 9.4). This
file applies that result to circuits of AND gates. Our paper quotes Proposition 8.10 instead, which starts from MinRank alone.
Step 1 already gives support learning, so the easier result is enough.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Filter Matrix

/-- Circuits, each scaled down by its number of AND gates plus one. -/
def andTests : PlainMinRank.Tests where
  attackers := {a | ∃ (n : ℕ) (D : (ℕ → F2) → F2), Ands D n ∧ a = fun x => (if D x = 1 then 1 else 0) / (n + 1 : ℝ)}
  nonempty := ⟨_, 0, fun _ => 0, .of_affine (.const 0), rfl⟩
  bounded := by
    rintro _ ⟨n, D, -, rfl⟩ x
    exact ⟨div_nonneg (by split_ifs <;> simp) (by positivity),
      (div_le_one (by positivity)).2 (by split_ifs <;> linarith [n.cast_nonneg (α := ℝ)])⟩

/-- For this class, the two papers' notions of indistinguishability agree. -/
theorem andTests_near {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] {ε : ℝ} {μ ν : Law V} :
    andTests.Near ε μ ν ↔ μ ∼[ε] ν := by
  have scale (n : ℕ) (D : V → F2) :
      |(μ.ex fun x => (if D x = 1 then 1 else 0) / (n + 1 : ℝ)) - ν.ex fun x => (if D x = 1 then 1 else 0) / (n + 1 : ℝ)| ≤ ε ↔
        |(μ.pr fun x => D x = 1) - ν.pr fun x => D x = 1| ≤ (n + 1) * ε := by
    have pos : (0 : ℝ) < n + 1 := by positivity
    rw [Law.ex_div_const, Law.ex_div_const, ← Law.pr_eq, ← Law.pr_eq, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀' pos]
  constructor
  · intro h n D circuit
    let write (x : V) (i : ℕ) : F2 := ∑ j : Fin (dim V), if j.1 = i then coords V x j else 0
    have linear : Affine write := by simp only [write]; affine
    simpa [write, Fin.val_inj] using (scale n _).1
      (h _ ⟨n, _, circuit.pre fun y : ℕ → F2 => (coords V).symm fun i => y i, rfl⟩ write linear)
  · rintro h _ ⟨n, D, circuit, rfl⟩ a linear
    exact (scale n _).2 (h n _ (circuit.pre a linear))

/-- So do their definitions of support learning. -/
theorem near_supportLearning {m b K r v : ℕ} {ε : ℝ} (h : SupportLearning (Fin m) (Fin b) (Fin K) (Fin r) (Fin v) ε) :
    PlainMinRank.supportLearning m b K r v ∼[ε] unif _ := by
  refine ((pseudorandom_iff_near_unif (Law.prod_map_fst _ _)).1 h).congr ?_ rfl
  simp only [← unif_prod_unif]
  rfl

/-- A pseudorandom family is a one-time pad for any family. -/
theorem rankPad_of_familyPad {l Q Q' K a r : ℕ} {ε : ℝ} (h : andTests.FamilyPad ε (2 ^ l) Q' (2 ^ l) K a a)
    (fewer : Q ≤ Q') (sum : a + a ≤ r) : RankPad Q l K r ε := by
  obtain ⟨Ω, μ, A, s, E, noise, hidden⟩ := h
  have hidden : Pseudorandom ε μ A fun ω => codeword (A ω) (s ω) + E ω := andTests_near.1 hidden
  refine hidden.hides.map (fun U q => if h : q.1 < Q then U ⟨q, h⟩ else 0)
    (fun P => (fun k q => P.1 k (q.castLE fewer), fun q => P.2 (q.castLE fewer))) fun U P ⟨ω, _, same, eq⟩ => ⟨s ω, fun q => ?_⟩
  obtain ⟨L, R, Y, X, compression⟩ := noise ω
  have member := (dite_eq_left q.2).symm.trans (congrFun eq (q.castLE fewer))
  refine le_of_eq_of_le (congrArg rank (Eq.trans ?_ (compression (q.castLE fewer)))) ((rank_add_le _ _).trans
    ((Nat.add_le_add (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩) (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩)).trans sum))
  rw [show U q = _ from member]
  simp only [same, codeword_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, add_add_cancel_middle]

/-- **Lemma 16.1,** keeping only the rank of each member of the noise. -/
theorem rankPads (hard : MinRankIsHard) : RankPads := by
  obtain ⟨e, pos, hard⟩ := hard
  obtain ⟨u₀, hard⟩ := eventually_atTop.1 (hard 7)
  refine ⟨84, fun C => ⟨56 * (C + 4), ?_⟩⟩
  filter_upwards [eventually_gt_atTop u₀, (by growth : ∀ᶠ g : ℕ in atTop, 5 * (Nat.sqrt (g * Nat.log 2 g ^ 4) + 2) ≤ 2 * g),
    (by growth : ∀ᶠ g : ℕ in atTop, ((3 * (g * Nat.log 2 g ^ 4) + g * Nat.log 2 g ^ 8 : ℕ) : ℝ) ≤ (g : ℝ) ^ (1 + e))]
    with g large root secure l lower upper
  generalize g * Nat.log 2 g ^ 8 = k at *
  have instances (u : ℕ) (low : 2 * (2 * g) ≤ u) : andTests.HasInstance (1 / 2 ^ (3 * l + k)) 2 7 2 u := by
    refine ⟨6 * u, 3 * u, 0, by omega, by omega, andTests_near.2 ((near_supportLearning (ε := beyondPolynomial e u) ?_).mono ?_)⟩
    · apply hard u (by omega) <;> simp only [card_fin, ← pow_mul, ← pow_add, ← pow_succ'] <;>
        exact Nat.pow_le_pow_right two_pos (by omega)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (((Nat.cast_le.2 (by omega)).trans secure).trans
      (Real.rpow_le_rpow g.cast_nonneg (Nat.cast_le.2 (by omega)) (by linarith))))
  have pad := PlainMinRank.Tests.familyPad_of_instances_two (A := 7) (V := 2) (g := 2 * g) (d := (C + 4) * g) (l := l) le_rfl
    (by have := Nat.zero_le (Nat.sqrt (g * Nat.log 2 g ^ 4)); omega) (by linarith [(C * g).zero_le]) (by linarith)
    (by have := Nat.sqrt_le_sqrt upper; omega) fun u low _ => instances u low
  rw [show 6 * 7 * (2 * g) = 84 * g by omega] at pad
  have : 2 * g ≤ l := by linarith [(C * g).zero_le, g.zero_le]
  exact Hides.mono (rankPad_of_familyPad pad (Nat.pow_le_pow_right two_pos (by linarith [g.zero_le]))
    ((Nat.two_pow_succ _).ge.trans (Nat.pow_le_pow_right two_pos (by omega))))
    (le_of_eq (by rw [pow_add, Nat.cast_pow, Nat.cast_ofNat]; field_simp))

end OneHardCode.Stretch
