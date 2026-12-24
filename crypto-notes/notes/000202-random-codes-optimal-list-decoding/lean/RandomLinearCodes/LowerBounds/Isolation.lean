import RandomLinearCodes.LowerBounds.Center

/-!
# A codeword has few neighbors even a little beyond the radius

This is the first half of the proof of `AlphabetMustBeExponential`. Suppose that many codewords lie just outside the
radius around a codeword `c₀`. Then `L` of them differ from `c₀` in many common positions. Sharing out these positions among them
gives a word that is within the radius of all `L`, and still within the radius of `c₀`.
-/

open Finset Filter Topology

namespace RandomLinearCodes

variable {A : Type} [DecidableEq A] {n r L a M : ℕ} {C : Finset (Fin n → A)}

/-- Every codeword is within distance `s` of at most `B` codewords. -/
def Isolated (C : Finset (Fin n → A)) (s B : ℕ) : Prop := ∀ c₀ ∈ C, #{c ∈ C | hammingDist c₀ c ≤ s} ≤ B

/-- If on average more than `L` words of `N` differ from `c₀` in a position, and `m` is small against the surplus, then `L` of
the words differ from `c₀` in `m` common positions. -/
theorem exists_common_differences {m : ℕ} {c₀ : Fin n → A} {N : Finset (Fin n → A)} (far : ∀ c ∈ N, r ≤ hammingDist c₀ c)
    (many : n * L + (#N).choose L * m * #N < #N * r) : ∃ T ∈ N.powersetCard L, m ≤ #{i | ∀ c ∈ T, c₀ i ≠ c i} := by
  contrapose! many
  -- The positions in which `L` of the words differ from `c₀`.
  let heavy := (N.powersetCard L).biUnion fun T => {i ∈ univ | ∀ c ∈ T, c₀ i ≠ c i}
  have few : #heavy ≤ (#N).choose L * m := card_powersetCard L N ▸ card_biUnion_le_card_mul _ _ _ fun T hT => (many T hT).le
  have each (i : Fin n) : #{c ∈ N | c₀ i ≠ c i} ≤ L + if i ∈ heavy then #N else 0 := by
    split_ifs with hi
    · exact le_add_left (card_filter_le _ _)
    · contrapose! hi
      obtain ⟨T, hT, size⟩ := exists_subset_card_eq hi.le
      exact mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨hT.trans (filter_subset _ _), size⟩,
        mem_filter.2 ⟨mem_univ i, fun c hc => (mem_filter.1 (hT hc)).2⟩⟩
  calc #N * r ≤ ∑ c ∈ N, hammingDist c₀ c := card_nsmul_le_sum _ _ _ far
    _ = ∑ i, #{c ∈ N | c₀ i ≠ c i} := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (c : Fin n → A) i => c₀ i ≠ c i
    _ ≤ ∑ i, (L + if i ∈ heavy then #N else 0) := sum_le_sum fun i _ => each i
    _ = n * L + #heavy * #N := by simp [sum_add_distrib]
    _ ≤ _ := by gcongr

/-- Around a codeword, the radius `r + a` admits at most `L + M` codewords, if `M` is more than `L n / r` and `a` is small enough. -/
theorem ShortLists.isolated [Fintype A] (short : ShortLists C r L) (room : L * a ≤ r)
    (many : n * L + M.choose L * (L * a) * M < M * r) : Isolated C (r + a) (L + M) := by
  intro c₀ h₀
  by_contra! crowded
  obtain ⟨N, hN, rfl⟩ : ∃ N ⊆ {c ∈ C | hammingDist c₀ c ≤ r + a} \ {c ∈ C | hammingDist c₀ c ≤ r}, #N = M :=
    exists_subset_card_eq (le_trans (by have := short c₀; omega) (le_card_sdiff _ _))
  have shell (c) (hc : c ∈ N) : c ∈ C ∧ r < hammingDist c₀ c ∧ hammingDist c₀ c ≤ r + a := by have := hN hc; grind
  obtain ⟨T, hT, common⟩ := exists_common_differences (fun c hc => (shell c hc).2.1.le) many
  obtain ⟨hT, size⟩ := mem_powersetCard.1 hT
  obtain ⟨J, differ, hJ⟩ := exists_subset_card_eq common
  -- The words of `T` have all their agreements with `c₀` outside `J`.
  have partners : T ⊆ {c ∈ C.erase c₀ | n - (r + a) ≤ agreement Jᶜ c₀ c} := fun c hc => by
    obtain ⟨codeword, far, near⟩ := shell c (hT hc)
    have inside : agreement J c₀ c = 0 := card_filter_eq_zero_iff.2 fun i hi => by have := differ hi; grind
    have total := agreement_add_hammingDist J c₀ c
    exact mem_filter.2 ⟨mem_erase.2 ⟨(hammingDist_pos.1 (by omega)).symm, codeword⟩, by omega⟩
  simpa [size] using (card_le_card partners).trans_lt (short.few_partners h₀ (d := 0) (b := a) (by omega) (by omega) (by omega))

/-- If the radius is at least a fraction `p` of the length, then a fraction `α` more admits only `B` neighbors, where `α` and `B`
depend only on `p` and the list size. -/
theorem exists_isolated (L : ℕ) {p : ℝ} (hp : 0 < p) : ∃ α > (0 : ℝ), ∃ B : ℕ,
    ∀ {A : Type} [Fintype A] [DecidableEq A] {n r a : ℕ} {C : Finset (Fin n → A)},
      0 < n → p * n ≤ r → a ≤ α * n → ShortLists C r L → Isolated C (r + a) B := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((L + 1) / p)
  rw [div_le_iff₀ hp] at hM
  have small (x : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ α in 𝓝 0, x * α < y :=
    (tendsto_id.const_mul x).eventually (gt_mem_nhds (by simpa))
  obtain ⟨α, pos, room, few⟩ := ((small L hp).and (small (M.choose L * L * M) one_pos)).exists_gt
  refine ⟨α, pos, L + M, fun {A _ _ n r a C} hn hr ha short => short.isolated ?_ ?_⟩ <;> rify
  · calc (L * a : ℝ) ≤ L * α * n := by grw [ha, mul_assoc]
      _ ≤ r := by grw [room.le, hr]
  · calc (n * L + M.choose L * (L * a) * M : ℝ) ≤ n * L + M.choose L * (L * (α * n)) * M := by gcongr
      _ = (L + M.choose L * L * M * α) * n := by ring
      _ < (L + 1) * n := by gcongr
      _ ≤ M * r := by grw [hM, mul_assoc, hr]

end RandomLinearCodes
