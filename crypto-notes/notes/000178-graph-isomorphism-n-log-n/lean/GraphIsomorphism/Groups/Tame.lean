import GraphIsomorphism.Groups.Gamma
import GraphIsomorphism.Groups.Blocks
import GraphIsomorphism.Groups.CameronGroups

/-!
# The bounds on orders that Luks's recursion needs

They come from Cameron's theorem (Corollary 5.6(a)), or in `Γ_d` from the theorem of Grohe, Neuen and Schweitzer. The
bound `d ^ O(m)` for all groups of degree `m`, which the paper quotes as Theorem 13.2, follows from the bound for the
primitive ones.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset MulAction PermGroups Pointwise Nat

variable {G K : Type} [Group G] [Group K] {c d n : ℕ}

theorem IsSection.tame (s : IsSection K G) (h : Tame c d n G) : Tame c d n K :=
  ⟨fun Y _ P s' => h.order Y P (s'.trans s), fun Y _ P s' => h.primitive Y P (s'.trans s)⟩

theorem Tame.mono {c' d' n' : ℕ} (h : Tame c d n G) (hc : c ≤ c') (hd : d ≤ d') (pos : 0 < d') (hn : n' ≤ n) :
    Tame c' d' n' G :=
  have le (x : ℕ) : d ^ (c * x) ≤ d' ^ (c' * x) :=
    (Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right x hc))
  ⟨fun Y _ P s small => (h.order Y P s (small.trans hn)).trans (le _), fun Y _ P s small primitive =>
    (h.primitive Y P s (small.trans hn) primitive).imp (·.trans (le _))
      fun ⟨k, j, r, eight, le, cameron⟩ => ⟨k, j, r, eight, le.trans hd, cameron⟩⟩

/-- Passing to the kernel of a primitive action on `b` blocks costs a factor `D ^ (b - 1)` and gains `b - 1` orbits. -/
theorem card_le_of_primitive_sections {Y : Type} [Finite Y] (P : Subgroup (Perm Y)) {D : ℕ} (pos : 0 < D)
    (bound : ∀ (Z : Type) [Finite Z] (Q : Subgroup (Perm Z)), IsSection Q P → Nat.card Z ≤ Nat.card Y →
      IsPreprimitive Q Z → Nat.card Q ≤ D ^ (Nat.card Z - 1)) : Nat.card P ≤ D ^ (Nat.card Y - 1) := by
  classical
  have := Fintype.ofFinite Y
  have few {𝓒 : Finset (Finset Y)} (h : AreCells 𝓒) : #𝓒 ≤ Nat.card Y :=
    h.card_le.trans ((card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm)
  -- The more disjoint invariant sets a subgroup has, the better the bound.
  have key (H : Subgroup (Perm Y)) (le : H ≤ P) (𝓒 : Finset (Finset Y)) (cells : AreCells 𝓒)
      (inv : ∀ C ∈ 𝓒, Invariant H C) : Nat.card H ≤ D ^ (Nat.card Y - #𝓒) := by
    induction order : Nat.card H using Nat.strong_induction_on generalizing H 𝓒 with | _ n ih => ?_
    subst order
    by_cases trivial : ∀ p : Y, H ≤ stabilizer (Perm Y) p
    · exact (Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall H).2 fun g hg =>
        Equiv.ext fun p => trivial p hg)).trans_le (Nat.pow_pos pos)
    obtain ⟨p, moves⟩ := not_forall.1 trivial
    -- Replace the invariant set that contains `p` by the blocks of a primitive action on its orbit.
    obtain ⟨𝓑, blocks, covers, inv', proper, primitive⟩ := exists_primitive_cells moves
    have apart : Disjoint (ground (𝓒.filter (p ∉ ·))) (ground 𝓑) := disjoint_left.2 fun q hq hq' =>
      let ⟨C, hC, mem⟩ := mem_ground.1 hq
      (mem_filter.1 hC).2 ((inv C (mem_filter.1 hC).1).orb_subset mem (mem_orb_symm (covers.subset hq')))
    have others := cells.subset (filter_subset (p ∉ ·) 𝓒)
    have cells' := others.union blocks apart
    have kernel := ih _ (not_le.1 fun ge => proper (Subgroup.eq_of_le_of_card_ge fixing_le ge).ge) (fixing H 𝓑)
      (fixing_le.trans le) _ cells' (fun C hC => (mem_union.1 hC).elim
        (fun hC => (inv C (mem_filter.1 hC).1).mono fixing_le) invariant_of_fixing) rfl
    have top := bound _ _ ((isSection_induced H 𝓑).trans (isSection_of_le le))
      ((Nat.card_eq_finsetCard 𝓑).trans_le (few blocks)) primitive
    rw [← card_induced_mul_card_fixing inv']
    refine (Nat.mul_le_mul top kernel).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right pos ?_))
    have := few cells'
    have : #(𝓒.filter (p ∉ ·) ∪ 𝓑) = #(𝓒.filter (p ∉ ·)) + #𝓑 :=
      card_union_of_disjoint (others.disjoint_of_ground apart)
    have : #(𝓒.filter (p ∈ ·)) ≤ 1 := card_le_one.2 fun C hC C' hC' =>
      cells.disjoint C (mem_filter.1 hC).1 C' (mem_filter.1 hC').1 p (mem_filter.1 hC).2 (mem_filter.1 hC').2
    have : #(𝓒.filter (p ∈ ·)) + #(𝓒.filter (p ∉ ·)) = #𝓒 := card_filter_add_card_filter_not _
    have : 0 < #𝓑 := card_pos.2 ((mem_ground.1 (covers.symm.subset mem_orb_self)).imp fun _ => And.left)
    rw [Nat.card_eq_finsetCard]
    omega
  rcases isEmpty_or_nonempty Y with _ | _
  · exact (card_le_factorial P).trans (by simp)
  · exact key P le_rfl {univ} ⟨by simp, by simp⟩ (by simpa using invariant_univ)

theorem card_le_pow_of_subsingleton {Y : Type} [Finite Y] [Subsingleton Y] (P : Subgroup (Perm Y)) (pos : 0 < d)
    (x : ℕ) : Nat.card P ≤ d ^ x :=
  ((card_le_factorial P).trans (Nat.factorial_le (Finite.card_le_one_iff_subsingleton.2 ‹_›))).trans (Nat.pow_pos pos)

theorem factorial_pow_le (two : 2 ≤ d) {k : ℕ} (r : ℕ) (hk : 8 ≤ k → k ≤ d) : k ! ^ r ≤ d ^ (3 * (k * r)) := by
  have := Nat.pow_le_pow_left two 3
  have := Nat.le_self_pow (n := 3) (by decide) d
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left ((factorial_le_pow k).trans (Nat.pow_le_pow_left (by omega) k)) r

/-- What the two quoted theorems have in common: a primitive section of degree `m ≤ n` has order `d ^ O(log m)`, or is a
Cameron group with `k ≤ max d 7`. -/
def PrimitiveBound (c d n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (Y : Type) [Finite Y] [Nontrivial Y] (P : Subgroup (Perm Y)), IsSection P G → Nat.card Y ≤ n → IsPreprimitive P Y →
    Nat.card P ≤ d ^ (c * Nat.log 2 (Nat.card Y)) ∨ ∃ k j r, (8 ≤ k → k ≤ d) ∧ IsCameron k j r P

/-- **Theorem 13.2**, up to a constant in the exponent. -/
theorem PrimitiveBound.order (h : PrimitiveBound c d n G) (two : 2 ≤ d) {Y : Type} [Finite Y] (P : Subgroup (Perm Y))
    (s : IsSection P G) (small : Nat.card Y ≤ n) : Nat.card P ≤ d ^ ((c + 10) * (Nat.card Y - 1)) := by
  have pos : 0 < d := by omega
  rw [pow_mul]
  refine card_le_of_primitive_sections P (Nat.pow_pos pos) fun Z _ Q s' small' primitive => ?_
  rw [← pow_mul]
  rcases subsingleton_or_nontrivial Z with _ | _
  · exact card_le_pow_of_subsingleton Q pos _
  have : 1 < Nat.card Z := Finite.one_lt_card
  rcases h Z Q (s'.trans s) (small'.trans small) primitive with le | ⟨k, j, r, hk, cameron⟩
  · have := Nat.log_lt_self 2 (x := Nat.card Z) (by omega)
    exact le.trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul (by omega) (by omega)))
  -- A Cameron group has order at most `k! ^ r · r! ≤ d ^ (3 k r + r²)`, and degree at least `k ^ r`.
  obtain ⟨R, -, le⟩ := cameron.exists_top
  have top : Nat.card R ≤ d ^ (r * r) := (card_le_factorial R).trans <| by
    rw [Nat.card_fin, pow_mul]
    exact (factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.lt_pow_self two).le r)
  refine (le.trans (Nat.mul_le_mul (factorial_pow_le two r hk) top)).trans
    ((pow_add ..).ge.trans (Nat.pow_le_pow_right pos ?_))
  have := cameron.pow_le_degree
  have := Nat.pow_le_pow_left cameron.two_le r
  have := mul_self_le_two_pow r
  have := Nat.mul_le_pow (a := k) (Nat.ne_of_gt cameron.two_le) r
  rw [Nat.add_mul]
  omega

/-- It is enough to know the primitive sections. -/
theorem PrimitiveBound.tame (h : PrimitiveBound c d n G) (two : 2 ≤ d) : Tame (c + 31) d n G := by
  have pos : 0 < d := by omega
  refine ⟨fun Y _ P s small => (h.order two P s small).trans
    (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (by omega))), fun Y _ P s small primitive => ?_⟩
  rcases subsingleton_or_nontrivial Y with _ | _
  · exact .inl (card_le_pow_of_subsingleton P pos _)
  rcases h Y P s small primitive with le | ⟨k, j, r, hk, cameron⟩
  · exact .inl (le.trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (by omega))))
  by_cases eight : 8 ≤ k
  · exact .inr ⟨k, j, r, eight, hk eight, cameron⟩
  -- The Cameron groups with `k ≤ 7` are small, because `r ≤ log m`.
  obtain ⟨R, s', le⟩ := cameron.exists_top
  have few := Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.pow_le_pow_left cameron.two_le r).trans cameron.pow_le_degree)
  have top := h.order two R (s'.trans s) ((Nat.card_fin r).trans_le (few.trans ((Nat.log_le_self ..).trans small)))
  refine .inl ((le.trans (Nat.mul_le_mul (factorial_pow_le two r hk) top)).trans
    ((pow_add ..).ge.trans (Nat.pow_le_pow_right pos ?_)))
  have := Nat.mul_le_mul (by omega : k ≤ 7) few
  have := Nat.mul_le_mul_left c ((Nat.sub_le r 1).trans few)
  rw [Nat.card_fin, Nat.add_mul, Nat.add_mul]
  omega

/-- **Corollary 5.6(a).** Every group is tame, with `d = n`. -/
theorem Cameron.tame (h : Cameron) : ∃ c, ∀ n, 2 ≤ n → ∀ (G : Type) [Group G], Tame c n n G := by
  obtain ⟨c, h⟩ := h
  refine ⟨c + 31, fun n two G _ => PrimitiveBound.tame (fun Y _ _ P _ small primitive => ?_) two⟩
  refine (h Y P primitive).symm.imp (·.trans (Nat.pow_le_pow_left small _)) fun ⟨k, j, r, cameron⟩ => ?_
  have le : k ≤ n := (Nat.le_self_pow (Nat.ne_of_gt cameron.1) k).trans (cameron.pow_le_degree.trans small)
  exact ⟨k, j, r, fun _ => le, cameron⟩

/-- The groups in `Γ_d` are tame with this `d`, since `m ^ O(log d) = d ^ O(log m)`. -/
theorem GroheNeuenSchweitzer.tame (h : GroheNeuenSchweitzer) :
    ∃ c, ∀ d, 2 ≤ d → ∀ (G : Type) [Group G], InGamma d G → ∀ n, Tame c d n G := by
  obtain ⟨c, h⟩ := h
  refine ⟨2 * c + 31, fun d two G _ gamma n => PrimitiveBound.tame (fun Y _ _ P s _ primitive => ?_) two⟩
  refine (h d two Y P primitive (s.inGamma gamma)).symm.imp (·.trans ?_) fun ⟨k, j, r, cameron⟩ =>
    ⟨k, j, r, ?_, cameron⟩
  · have := Nat.log_pos Nat.one_lt_two (Finite.one_lt_card (α := Y))
    calc Nat.card Y ^ (c * Nat.log 2 d)
      _ ≤ (2 ^ (2 * Nat.log 2 (Nat.card Y))) ^ (c * Nat.log 2 d) := Nat.pow_le_pow_left
        ((Nat.lt_pow_succ_log_self Nat.one_lt_two _).le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))) _
      _ = (2 ^ Nat.log 2 d) ^ (2 * c * Nat.log 2 (Nat.card Y)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  · have := cameron.isSection_alt.le_thickness.trans (s.inGamma gamma).thickness_le
    omega

end GraphIsomorphism
