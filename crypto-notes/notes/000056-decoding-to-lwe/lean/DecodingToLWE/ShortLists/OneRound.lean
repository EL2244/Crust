import DecodingToLWE.ShortLists.PadsAsErrors

/-! # Increasing the number of rows (Lemma 10.6, second half)

By Lemma 7.8, A x plus one pad for each list is pseudorandom. The pads add up to M x', where M holds the selector matrices and x'
takes one column from each of their blocks. So this is again a subset sum, and M looks like a uniform matrix U even given x':

    (U, A, U x' + A x)  ≈  (M, A, M x' + A x)  ≈  (M, A, y)  ≈  (U, A, y). -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical
local prefix:max "#" => Fintype.card

section
variable {G C Block N Ω V H I J : Type} [AddCommGroup G] [Finite G] [Fintype Block] [Fintype N] [Fintype V] [Nonempty V]
  [Fintype H] [Fintype I] [Fintype J]

/-! ## The four distributions -/

variable (I) in
/-- All selector matrices, each with the columns that it selects for a random seed. The law of one of them is `one τ z`. -/
def allSelectors (𝒢 : Law (H → V → G)) (one : (V → G) → V → Law ((C → G) × (Block → C))) :
    Law (I → H → (C → G) × (Block → C)) := do
  let Γ ← 𝒢
  let seed ← unif (I → H → V)
  pi fun i => pi fun h => one (Γ h) (seed i h)

/-- The matrix (A | M). -/
def beside (A : I × J → G) (M : I → H → C → G) : I × J ⊕ I × H × C → G := Sum.elim A fun c => M c.1 c.2.1 c.2.2

theorem beside_uniform [Fintype C] (f : (I × J ⊕ I × H × C → G) → ℝ) :
    ((unif (I → H → C → G)).ex fun M => (unif (I × J → G)).ex fun A => f (beside A M)) = (unif _).ex f :=
  (ex_unif_pair _).symm.trans <| ex_unif_equiv ⟨fun p : (I → H → C → G) × (I × J → G) => beside p.2 p.1,
    fun B => (fun i h c => B (.inr (i, h, c)), B ∘ .inl), fun _ => rfl, fun _ => funext fun c => by cases c <;> rfl⟩ f

variable (J)

/-- From (M, x'), make (M, A, M x' + A x). -/
def withSum [Nonempty J] (s : I → H → (C → G) × (Block → C)) : Law ((I × J ⊕ I × H × C → G) × G) := do
  let old ← (subsetSumIn G I J).real
  pure (beside old.1 fun i h => (s i h).1, old.2 + ∑ i, ∑ h, ∑ b, (s i h).1 ((s i h).2 b))

/-- From (M, x'), make (M, A, y). -/
def withUniform (s : I → H → (C → G) × (Block → C)) : Law ((I × J ⊕ I × H × C → G) × G) := do
  let A ← unif (I × J → G)
  let y ← unif G
  pure (beside A fun i h => (s i h).1, y)

/-! ## The new lists -/

variable (G) in
/-- A subset sum with uniform columns. It takes the column `solution ω b` from the block `b`, for a random `ω`. -/
def chosenSum (𝒲 : Law Ω) (solution : Ω → Block → N) : Decision ((N → G) × G) := vsUniform do
  let ω ← 𝒲
  let B ← unif (N → G)
  pure (B, ∑ b, B (solution ω b))

variable {J}

/-- If every block fits into a list, then Lemma 7.2 makes the solution uniform. -/
theorem chosenSum_to_subsetSum [Layout G] [AddCommGroup J] {B : Prims} {c : ℕ} (𝒲 : Law Ω) (solution : Ω → Block → N)
    (slot : N ↪ Block × J) (own : ∀ ω b, (slot (solution ω b)).1 = b) (hG : Adds G B c) (hJ : Adds J B c) :
    Tight B (chosenSum G 𝒲 solution).adv (subsetSumIn G Block J).adv (20 * (#Block + 1) * (#J + 1) ^ 2 * (c + 1)) := by
  let x (ω : Ω) (j : N) : ℤ := if j ∈ Finset.univ.image (solution ω) then 1 else 0
  have selected ω j : x ω j = 1 ↔ ∃ b, solution ω b = j := by simp [x]
  have same : chosenSum G 𝒲 solution = knapsack G (x <$> 𝒲) := congrArg vsUniform <| ext_ex fun f => by
    simp only [ex_bind, ex_map, ex_pure]
    refine (ex_comm _ _ _).trans (ex_congr fun B => ex_congr fun ω => congrArg (fun y => f (B, y)) ?_)
    simp only [x, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    exact (Finset.sum_image fun b _ b' _ e => by rw [← own ω b, e, own]).symm
  rw [same]
  refine make_regular B G G N Block J (.id G) slot _ c Function.surjective_id slot.injective (Fn.id.le c.zero_le) hG hJ
    (Always.map fun ω _ => ⟨fun j => (ite_eq_or_eq ..).symm, ?_⟩)
    fun b => .inr (Always.map fun ω _ => ⟨_, (selected ω _).2 ⟨b, rfl⟩, own ω b⟩)
  simp only [selected]
  rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩ sameList
  rw [own, own] at sameList
  rw [sameList]

end

/-- The old lists and the blocks of all selectors fit into lists of one length. -/
theorem exists_slots (V Λ H I J I₀ J₀ : Type) [Fintype V] [Fintype J] [Fintype J₀] [Nonempty J₀] (fit : #J₀ * #V ≤ #J) :
    ∃ slot : I × J ⊕ I × H × Column V Λ I₀ J₀ ↪ (I ⊕ I × H × Option (Λ × I₀)) × J, (∀ i j, (slot (.inl (i, j))).1 = .inl i) ∧
      ∀ i h z choice b, (slot (.inr (i, h, selection z choice b))).1 = .inr (i, h, b) := by
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_prod J₀ V).trans_le fit)
  obtain ⟨j₀⟩ := ‹Nonempty J₀›
  refine ⟨⟨fun
    | .inl (i, j) => (.inl i, j)
    | .inr (i, h, .inl z) => (.inr (i, h, none), place (j₀, z))
    | .inr (i, h, .inr (b, c)) => (.inr (i, h, some b), place c), ?_⟩, fun _ _ => rfl, fun _ _ _ _ b => by cases b <;> rfl⟩
  rintro (⟨_, _⟩ | ⟨_, _, _ | ⟨_, _⟩⟩) (⟨_, _⟩ | ⟨_, _, _ | ⟨_, _⟩⟩) <;> simp +contextual [place.injective.eq_iff]

/-! ## The lemma -/

/-- **Lemma 10.6.** Given disguises and a pad, a hard subset sum gives one with the rows `u` and a few times as many lists. The
old one needs only a few times `#ρ` rows, where `#ρ` is the rank of the noise.

The old lists are indexed by `I` and their entries by `J`. For a disguise these types are `I₀` and `J₀`, and for the pad they are
`H` and `V`. -/
theorem more_rows [Subroutines] {R u ρ V Λ I₀ J₀ H I J : Type} [CommRing R] [Finite R] [Fintype u] [Fintype ρ] [Fintype V]
    [Nonempty V] [Fintype Λ] [Fintype I₀] [Fintype J₀] [Nonempty J₀] [Fintype H] [Fintype I] [Nonempty I] [AddCommGroup J]
    [Fintype J] {K a : ℕ} [Arith (gates (K ^ 4)) R] (bits : V ↪ (Λ → Bool)) {𝓛 : Law (Factors R u ρ V)} {𝒢 : Law (H → V → u → R)}
    (disguises : (Disguise.visible <$> Disguise.law I₀ J₀ 𝓛) ≈[K ^ (a + 1000)] unif _)
    (pad : ProgramHard (singlePad 𝒢).adv (K ^ (a + 500)))
    (old : ProgramHard (subsetSumIn (I × H × Option (Λ × Bool × I₀ × ρ) → R) I J).adv (K ^ (a + 400))) (fit : #J₀ * #V ≤ #J)
    (two : 2 ≤ K) (hu : #u ≤ K) (hρ : #ρ ≤ K) (hΛ : #Λ ≤ K) (hI₀ : #I₀ ≤ K) (hH : #H ≤ K) (hI : #I ≤ K) (hJ : #J ≤ K) :
    ProgramHard (subsetSumIn (u → R) (I ⊕ I × H × Option (Λ × I₀)) J).adv (K ^ a) := by
  have hV : #V ≤ K := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans (fit.trans hJ)
  have hJ₀ : #J₀ ≤ K := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (fit.trans hJ)
  have one τ z := Selector.pseudorandom (a := a + 700) bits disguises τ z two hu hV hΛ hI₀ hJ₀
  generalize Selector.law Λ I₀ J₀ 𝓛 = 𝒮 at one
  let M := allSelectors I 𝒢 fun τ z => 𝒮 >>= fun s => pure (s.matrix bits τ, s.select bits z)
  let U := allSelectors I 𝒢 fun _ z => 𝒮 >>= fun s => unif _ >>= fun U => pure (U, s.select bits z)
  -- The outer steps: Lemma 10.5, for one selector at a time.
  have outer : M ≈[K ^ (a + 300)] U := .mixture _ fun _ => .mixture _ fun _ =>
    .pi (fun _ => .pi (fun _ => one _ _) (by poly) (by sized)) (by poly) (by sized)
  -- The middle step: Lemma 7.8, of whose side information only M is shown.
  have middle : (M >>= withSum J) ≈[K ^ (a + 200)] (M >>= withUniform J) := by
    have codewords i := padError_pseudorandom (a := a + 400) bits 𝒮 pad i two hu hρ hV hΛ hI₀ hJ₀ hH hI
    have sum := noisySum_hard (a := a + 300) codewords old two (by poly) hI hJ (by sized) ((Adds.vec _ R u).le (by poly))
      (by simp only [combine_apply]; wire; sized) fun i => by unfold padError; wire; sized
    refine ((Alike.of_hard (a + 300) sum).bind (a := a + 200) (fun x => pure (beside x.2.1 x.1.1, x.2.2))
      (by unfold beside; wire; sized)).hard (fun f => ?_) fun f => ?_
    all_goals simp only [M, allSelectors, withSum, withUniform, noisySum, givenColumns, sideLaw, sideInfo, padError, knapsack,
      vsUniform, oneFromEach, iid, pi_bind, pi_pure, pi_unif, ex_bind, ex_map, ex_pure, ex_const, sum_pick_smul,
      Finset.sum_add_distrib, ex_comm _ 𝒢]
    exact ex_congr fun Γ => by simp only [ex_comm _ (unif (I → H → V))]
  have chain := Alike.hybrid (K := K) (a := a + 100) 3
    (fun | 0 => U >>= withSum J | 1 => M >>= withSum J | 2 => M >>= withUniform J | _ => U >>= withUniform J)
    (fun
      | 0 => outer.symm.bind (a := a + 200) (withSum J) (by unfold withSum beside; wire; sized)
      | 1 => middle
      | 2 => outer.bind (a := a + 200) (withUniform J) (by unfold withUniform beside; wire; sized)) (by poly)
  -- Its ends are the two cases of a subset sum with the solution (x, x').
  let solution (ω : (I → H → V) × (I → H → Selector R u ρ V Λ I₀ J₀) × (I → J)) :
      I ⊕ I × H × Option (Λ × I₀) → I × J ⊕ I × H × Column V Λ I₀ J₀ :=
    Sum.map (fun i => (i, ω.2.2 i)) fun (i, h, b) => (i, h, (ω.2.1 i h).select bits (ω.1 i h) b)
  have chosen :
      ProgramHard (chosenSum (u → R) (do pure (← unif _, ← iid (iid 𝒮 H) I, ← unif _)) solution).adv (K ^ (a + 100)) := by
    refine chain.hard (fun f => ?real) fun f => ?uniform
    all_goals simp only [U, allSelectors, withSum, withUniform, chosenSum, knapsack, vsUniform, oneFromEach, iid, pi_bind,
      pi_pure, pi_unif, ex_bind, ex_map, ex_pure, ex_const, ex_unif_pair, sum_pick_smul, ← beside_uniform]
    simp only [ex_comm _ (unif (I → J)), Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  -- Lemma 7.2 gives all blocks one length and makes the solution uniform.
  obtain ⟨slot, oldList, newList⟩ := exists_slots V Λ H I J I₀ J₀ fit
  refine chosen.reduces (chosenSum_to_subsetSum (B := gates (K ^ 4)) (c := K ^ 10) _ solution slot (fun ω b => ?_)
    ((Adds.vec _ R u).le (by poly)) (Gates.group _ (by poly) (by poly))) (by poly) (by poly) (by poly)
    (inv_le_inv_nat (by positivity) (by poly))
  obtain i | ⟨i, h, b⟩ := b
  exacts [oldList i _, newList i h _ _ b]

end DecodingToLWE.MoreRows
