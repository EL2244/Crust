import Vrf.Math.Ideal.Proof.Rules
/-! # Committing: the bad answers of one call of the permutation -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
variable {A B K : Type} [AddCommGroup B] [AddCommGroup K] (i o : K →+ B)

/-- The entry differs from the pair `u` by a key. -/
def Near (u : B × B) (e : Unit × B × B) : Prop := ∃ δ, e.2.1 = u.1 + i δ ∧ e.2.2 = u.2 - o δ

/-- A forward call determines the key, and an inverse call determines it up to the kernel. -/
theorem near_few [Finite K] (hi : Injective i) (u : B × B) (z : B ⊕ B) :
    ∃ X : Finset B, X.card ≤ Nat.card o.ker ∧ ∀ b, Near i o u (entry ((), z) b) → b ∈ X := by
  have := Fintype.ofFinite o.ker
  by_cases h : ∃ b, Near i o u (entry ((), z) b)
  swap
  · exact ⟨∅, by simp, fun b hb => (h ⟨b, hb⟩).elim⟩
  obtain ⟨b₀, δ₀, h1, h2⟩ := h
  rcases z with x | y <;> simp only [entry] at h1 h2
  · refine ⟨{b₀}, (Finset.card_singleton _).le.trans Nat.card_pos, fun b ⟨δ, h3, h4⟩ => ?_⟩
    simp only [entry] at h3 h4
    obtain rfl : δ = δ₀ := hi (add_left_cancel (h3.symm.trans h1))
    exact Finset.mem_singleton.2 (h4.trans h2.symm)
  · refine ⟨Finset.univ.image fun κ : o.ker => u.1 + i (δ₀ + κ), Finset.card_image_le.trans Nat.card_eq_fintype_card.ge,
      fun b ⟨δ, h3, h4⟩ => ?_⟩
    simp only [entry] at h3 h4
    refine Finset.mem_image.2 ⟨⟨δ - δ₀, ?_⟩, Finset.mem_univ _, by simp [h3]⟩
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact sub_right_injective (h4.symm.trans h2)

/-- No two entries differ by a key other than zero, and each entry that fits a presented pair has the key of its label. -/
def ComGood (H : A → B) (lab : A × B → Option (Option K)) (T : Entries Unit B) : Prop :=
  (∀ x y δ, ((), x, y) ∈ T → ((), x + i δ, y - o δ) ∈ T → δ = 0) ∧
    ∀ a v u k, lab (a, v) = some u → ((), H a + i k, v - o k) ∈ T → u = some k
/-- The number of presented pairs. -/
def weight [Fintype A] [Fintype B] (lab : A × B → Option (Option K)) : ℕ := (Finset.univ.filter fun p => (lab p).isSome).card

variable {i o} {H : A → B} {lab : A × B → Option (Option K)} {T : Entries Unit B}
theorem ComGood.rep (g : ComGood i o H lab T) (e) (he : e ∈ T) : ComGood i o H lab (e :: T) := by
  have : ∀ x, x ∈ e :: T → x ∈ T := fun x hx => (List.mem_cons.1 hx).elim (· ▸ he) id
  exact ⟨fun x y δ a b => g.1 x y δ (this _ a) (this _ b), fun a v u k h b => g.2 a v u k h (this _ b)⟩
theorem ComGood.near (hi : Injective i) (g : ComGood i o H lab T) {e} (he : ¬ ComGood i o H lab (e :: T)) :
    (∃ d ∈ T, Near i o d.2 e) ∨ ∃ p, (lab p).isSome ∧ Near i o (H p.1, p.2) e := by
  by_contra c
  simp only [not_or, not_exists, not_and] at c
  refine he ⟨fun x y δ a b => ?_, fun a v u k h b => ?_⟩
  · rcases List.mem_cons.1 a with a | a <;> rcases List.mem_cons.1 b with b | b
    · have : x + i δ = x := congrArg (·.2.1) (b.trans a.symm)
      exact hi (by simpa using this)
    · exact (c.1 _ b ⟨-δ, by simp [← a], by simp [← a]⟩).elim
    · exact (c.1 _ a ⟨δ, by simp [← b], by simp [← b]⟩).elim
    · exact g.1 x y δ a b
  · rcases List.mem_cons.1 b with b | b
    · exact (c.2 (a, v) (by simp [h]) ⟨k, by simp [← b], by simp [← b]⟩).elim
    · exact g.2 a v u k h b

theorem ComGood.few [Fintype A] [Fintype B] (hi : Injective i) (g : ComGood i o H lab T) {q : ℕ}
    (hq : weight lab + T.length < q) (z : B ⊕ B) :
    Few (q * Nat.card o.ker) T ((), z) fun b => ¬ ComGood i o H lab (entry ((), z) b :: T) := by
  have := Finite.of_injective i hi
  choose X hX hb using fun u => near_few i o hi u z
  let U : Finset (B × B) := (T.map (·.2)).toFinset ∪ (Finset.univ.filter fun p => (lab p).isSome).image fun p => (H p.1, p.2)
  have hU : U.card ≤ q := by
    have h1 := List.toFinset_card_le (T.map (·.2))
    have h2 : ((Finset.univ.filter fun p => (lab p).isSome).image fun p : A × B => (H p.1, p.2)).card ≤ weight lab :=
      Finset.card_image_le
    rw [List.length_map] at h1
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨U.biUnion X, (Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hX u).trans (Nat.mul_le_mul_right _ hU),
    fun b _ h => Finset.mem_biUnion.2 ?_⟩
  rcases g.near hi h with ⟨d, hd, n⟩ | ⟨p, hp, n⟩
  · exact ⟨_, Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hd)), hb _ _ n⟩
  · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, by simpa using hp, rfl⟩), hb _ _ n⟩

variable (i o H)
/-- The label of a pair, read from the entries. -/
def labelOf (T : Entries Unit B) (p : A × B) : Option K :=
  if h : ∃ k, ((), H p.1 + i k, p.2 - o k) ∈ T then some h.choose else none
/-- Presents a pair. -/
def presentTo (p : A × B) (lab : A × B → Option (Option K)) (T : Entries Unit B) : A × B → Option (Option K) :=
  if (lab p).isSome then lab else update lab p (some (labelOf i o H T p))
variable {i o H}
theorem ComGood.present (g : ComGood i o H lab T) (p : A × B) : ComGood i o H (presentTo i o H p lab T) T := by
  unfold presentTo
  split
  · exact g
  refine ⟨g.1, fun a v u k h b => ?_⟩
  by_cases e : (a, v) = p
  · subst e
    have ex : ∃ k, ((), H a + i k, v - o k) ∈ T := ⟨k, b⟩
    rw [update_self, labelOf, dif_pos ex] at h
    cases h
    have := g.1 _ _ (ex.choose - k) b (by simpa [sub_sub] using ex.choose_spec)
    rw [sub_eq_zero.1 this]
  · exact g.2 a v u k (by rwa [update_of_ne e] at h) b
theorem weight_present [Fintype A] [Fintype B] (p : A × B) : weight (presentTo i o H p lab T) ≤ weight lab + 1 := by
  unfold presentTo
  split
  · omega
  refine (Finset.card_le_card (t := insert p _) fun x hx => ?_).trans (Finset.card_insert_le _ _)
  by_cases e : x = p
  · simp [e]
  · simpa [e, update_of_ne e] using hx
end Vrf.Ring
