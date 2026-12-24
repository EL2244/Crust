import GraphIsomorphism.Luks.Recognition
import GraphIsomorphism.Luks.Steps
import Shared.Complexity.PermGroups.Blocks
import Shared.Complexity.PermGroups.Homomorphisms

/-!
# Choosing among the steps of Algorithm 11.6

The group on the coarsest blocks is imprimitive, or small, or a Cameron group. This is where Cameron's theorem is used,
in the form `Tame`. Which case holds, and the data for the step, are found in polynomial time.
-/

noncomputable section

namespace GraphIsomorphism.Luks

open Complexity Equiv PermGroups Pointwise

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] {R : ∀ a, Run (Perm (V a)) (Ω a)} {G : ∀ a, Subgroup (Perm (V a))}
  {W : ∀ a, Finset (Ω a)} {f : ∀ a, Labels (Ω a)} {chain : ∀ a, List (Labels (Ω a))} {c : ℕ} {d : α → ℕ}

/-- A way to go on from a node: a branching within the budget, or a giant. -/
abbrev NextStep {A Ω : Type} [Group A] [MulAction A Ω] [Fintype Ω] [DecidableEq Ω] (R : Run A Ω) (c d : ℕ)
    (G : Subgroup A) (W : Finset Ω) (f : Labels Ω) (chain : List (Labels Ω)) :
    Subgroup A × List (Labels Ω) ⊕ Finset (Finset (Finset (Finset Ω))) → Prop :=
  Sum.elim (fun s => Branching R c d G W (f :: chain) s.1 s.2) (OneGiant d G (blocks W f))

variable (hΩ : Listed e Ω) (act : PAct e V Ω) (hG : PTime e G) (hW : PTime e W) (hf : PTime e f)
  (hchain : PTime e chain) (hd : PTime e d) (node : ∀ a, IsNode (R a) (G a) (W a) (f a :: chain a))
  (tame : ∀ a, Tame c (d a) (Fintype.card (Ω a)) (induced (G a) (blocks (W a) (f a))))

include hΩ act hG hW hf hchain hd node tame

/-- Steps 4 and 5, for a Cameron group. -/
theorem nextStep_of_cameron (cameron : ∀ a, ∃ k j r, k ≤ d a ∧ Nonempty (Naming (G a) (blocks (W a) (f a)) k j r)) :
    Finds O e (fun _ => 0) fun a => NextStep (R a) c (d a) (G a) (W a) (f a) (chain a) := by
  obtain ⟨F, hF, frame⟩ := exists_frame (e := e) act.finset hd hG (by polytime)
    (fun a => ((node a).proper _ _ rfl).trans card_blocks.ge) cameron
  have kernel : PTime e fun a => fixing (G a) (F a) :=
    .fixing_of_invariant act.finset.finset.finset hG hF fun a => (frame a).giant.invariant
  refine ⟨fun a => if (F a).card = 1 then .inr (F a) else .inl (fixing (G a) (F a),
    ((sorted (F a)).map fun Γ => merge (W a) (f a) fun β => Γ.filter fun X => β ∈ X) ++ f a :: chain a),
    PTime.computes (by polytime), fun a => ?_⟩
  dsimp only
  split
  next one => exact (node a).oneGiant (frame a) one
  have pos := Finset.card_pos.2 (frame a).nonempty
  refine (node a).product (frame a) (by omega) ?_ (fun _ => mem_sorted) (length_sorted _)
  -- The group on the `r` coordinates is a section of the group on the blocks, so it has order `d ^ O(r)`.
  have inv := (node a).invariant_blocks
  obtain ⟨q, -, two, size, -⟩ := (frame a).values
  have few : (F a).card ≤ Fintype.card (Ω a) := (Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two two)).trans <|
    size.trans <| (Nat.log_le_self ..).trans card_blocks_le
  have := (tame a).order _ (induced (G a) (F a)) (isSection_induced_induced le_rfl inv fun g hg Γ hΓ =>
    MulAction.mem_stabilizer_finset'.2 fun X hX => by rwa [smul_star_eq (frame a) hg hΓ hX])
  rw [Nat.card_eq_finsetCard] at this
  exact this few

/-- At every node with two or more blocks, the next step can be found without any recursive call. -/
theorem nextStep (two : ∀ a, 2 ≤ d a) (time : PBound e fun a => d a ^ lg (Fintype.card (Ω a))) :
    Finds O e (fun _ => 0) fun a => NextStep (R a) c (d a) (G a) (W a) (f a) (chain a) := by
  have hB : PTime e fun a => blocks (W a) (f a) := by polytime
  have respects (a) := (node a).respects _ List.mem_cons_self
  have inv (a) := (node a).invariant_blocks
  -- Step 2: look for a coarser invariant partition.
  obtain ⟨ℓ, hℓ, search⟩ := PTime.exists_blocks act.finset hG hB inv fun a =>
    Finset.forall_mem_image.2 fun p hp => Finset.forall_mem_image.2 fun q hq => by
      obtain ⟨g, hg, rfl⟩ := mem_orb.1 ((node a).eq_orb hp ▸ hq)
      exact ⟨g, hg, (respects a).smul_block (node a).invariant hg hp⟩
  refine .branch (fun a => ∃ β ∈ blocks (W a) (f a), ∃ β' ∈ blocks (W a) (f a), β ≠ β' ∧ ℓ a β = ℓ a β')
    (by polytime [PDec.bex]) ?_ ?_
  · refine ⟨fun p => .inl (G p.1, merge (W p.1) (f p.1) (fun β => ℓ p.1 β) :: f p.1 :: chain p.1),
      PTime.computes (by polytime), fun ⟨a, joins⟩ => ?_⟩
    obtain ⟨β, hβ, β', hβ', ne⟩ := (search a).proper (((node a).proper _ _ rfl).trans card_blocks.ge)
    exact (node a).imprimitive (Nat.zero_lt_of_lt (two a)) (search a).invariant
      (Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ hβ, _, Finset.mem_image_of_mem _ hβ', ne⟩) joins
  -- Step 3: test whether the group on the blocks is small.
  have group := PTime.induced act.finset hG hB inv
  have kernel := PTime.fixing_of_invariant act.finset hG hB inv
  have bound : PTime e fun a => d a ^ (c * Nat.log 2 (blocks (W a) (f a)).card) :=
    .powNat hd (by polytime) ((time.pow c).of_le fun a => by
      rw [← pow_mul']
      exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two a))
        (Nat.mul_le_mul_left c (Nat.le_succ_of_le (Nat.log_mono_right card_blocks_le))))
  refine .branch _ ((PDec.order_le group bound).pull _ ptree_sub) ?_ ?_
  · exact ⟨fun p => .inl (fixing (G p.1.1) (blocks (W p.1.1) (f p.1.1)), f p.1.1 :: chain p.1.1),
      PTime.computes (by polytime), fun p => (node _).small p.2⟩
  -- It is primitive and large, so it is a Cameron group.
  refine nextStep_of_cameron (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (fun p => node p.1.1) (fun p => tame p.1.1) fun ⟨⟨a, apart⟩, big⟩ => ?_
  have primitive := (search a).primitive fun β hβ β' hβ' eq => not_not.1 fun ne => apart ⟨β, hβ, β', hβ', ne, eq⟩
  have cameron := (tame a).primitive _ (induced (G a) (blocks (W a) (f a))) .refl
  rw [Nat.card_eq_finsetCard] at cameron
  obtain ⟨k, j, r, large, le, h⟩ := (cameron card_blocks_le primitive).resolve_left big
  exact ⟨k, j, r, le, h.nonempty_naming (inv a) large primitive⟩

end GraphIsomorphism.Luks
