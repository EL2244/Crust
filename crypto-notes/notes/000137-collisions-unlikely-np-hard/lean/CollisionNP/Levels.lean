import CollisionNP.Bounds
import CollisionNP.Lists

/-!
# Levels (Lemmas 9.1 and 10.2)

Let `f` be a function on which Merlin can prove lower bounds at every point, and upper bounds only on average. For Sam,
`f x` is `B log P(x)`. We get a certified sampler for a uniform `x` with a level that is close to `f x` from both sides.

After a first setup, `Λ x` is the best lower bound on `J · f x` that Merlin can prove, and the level is `Λ x / J`, rounded
with a random offset. The bound on the mean of `f` gives a bound on each share of the points above a level. After a second
setup these bounds have ordinary proofs, and the lists do the rest.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-! ## Rounding with a random offset -/

section Rounding

variable {X : Type} {J : ℕ} [NeZero J] {Λ : X → ℕ} {f : X → ℝ}

/-- The level of `x` with the offset `θ`: equation (10.2). -/
def level (J : ℕ) (Λ : X → ℕ) (z : X × Fin J) : ℕ := (Λ z.1 + z.2) / J

/-- Hermite's identity: on average, rounding with an offset loses nothing. -/
theorem sum_add_div (J : ℕ) [NeZero J] (v : ℕ) : ∑ θ ∈ range J, (v + θ) / J = v := by
  induction v with
  | zero => exact sum_eq_zero fun θ h => Nat.div_eq_of_lt (by simpa using h)
  | succ v ih =>
    have shift := (sum_range_succ' (fun θ => (v + θ) / J) J).symm.trans (sum_range_succ _ J)
    simp only [ih, Nat.add_div_right v (Nat.pos_of_neZero J), Nat.add_zero] at shift
    simp only [Nat.add_right_comm v 1, Nat.add_assoc v _ 1]
    omega

/-- Equation (10.3): the level determines `f` to within three. -/
theorem level_near (accurate : ∀ x, J * f x - 2 ≤ Λ x ∧ Λ x ≤ J * f x) (z : X × Fin J) :
    level J Λ z - 1 < f z.1 ∧ f z.1 ≤ level J Λ z + 2 := by
  have one : (1 : ℝ) ≤ J := by exact_mod_cast Nat.pos_of_neZero J
  have division : J * level J Λ z + (Λ z.1 + z.2) % J = Λ z.1 + z.2 := Nat.div_add_mod ..
  have remainder := Nat.mod_lt (Λ z.1 + z.2) (Nat.pos_of_neZero J)
  have below : (J * level J Λ z : ℝ) < Λ z.1 + J := by exact_mod_cast (by omega : J * level J Λ z < Λ z.1 + J)
  have above : (Λ z.1 + 1 : ℝ) ≤ J * level J Λ z + J := by exact_mod_cast (by omega : Λ z.1 + 1 ≤ J * level J Λ z + J)
  have pos : (0 : ℝ) < J := by linarith
  obtain ⟨low, high⟩ := accurate z.1
  exact ⟨lt_of_mul_lt_mul_left (by linarith) pos.le, le_of_mul_le_mul_left (by linarith) pos⟩

variable [Fintype X] [Nonempty X]

/-- **Lemma 10.2.** The mean level is within a small fraction of a level of the mean of `f`. -/
theorem mean_level (accurate : ∀ x, J * f x - 2 ≤ Λ x ∧ Λ x ≤ J * f x) :
    (unif X).ex f - 2 / J ≤ (unif (X × Fin J)).ex (level J Λ ·) ∧ (unif (X × Fin J)).ex (level J Λ ·) ≤ (unif X).ex f := by
  have pos : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_neZero J
  have offset (x : X) : ((unif (Fin J)).ex fun θ => level J Λ (x, θ)) = Λ x / J := by
    rw [ex_unif, Fintype.card_fin, ← Nat.cast_sum]
    exact congrArg (fun v : ℕ => (v / J : ℝ))
      ((Fin.sum_univ_eq_sum_range (fun θ => (Λ x + θ) / J) J).trans (sum_add_div J _))
  simp only [ex_unif_pair, offset]
  rw [← (unif X).ex_const (2 / J), ← Law.ex_sub]
  refine ⟨Law.ex_mono _ fun x => ?_, Law.ex_mono _ fun x => ?_⟩
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ pos]
    linarith [(accurate x).1]
  · rw [div_le_iff₀ pos]
    linarith [(accurate x).2]

/-- `D` is the law of a uniform point `x` together with a level that is close to `f x`. -/
structure Levelled {L : ℕ} (f : X → ℝ) (D : Law (X × Fin (L + 1))) : Prop where
  uniform : D.map Prod.fst = unif X
  near : ∀ z ∈ D.support, (z.2 : ℕ) - 1 ≤ f z.1 ∧ f z.1 ≤ (z.2 : ℕ) + 2

theorem levelled_level {L : ℕ} (accurate : ∀ x, J * f x - 2 ≤ Λ x ∧ Λ x ≤ J * f x) (top : ∀ z, level J Λ z < L + 1) :
    Levelled f (law fun z : X × Fin J => (z.1, (⟨level J Λ z, top z⟩ : Fin (L + 1)))) where
  uniform := (law_fst (Ξ := Fin J) fun x : X => x).trans law_id
  near y hy := by
    obtain ⟨z, rfl⟩ := mem_support_law.1 hy
    exact (level_near accurate z).imp_left le_of_lt

end Rounding

/-! ## One upper bound gives all the others -/

/-- The share `τₖ` of the points above level `k`, overstated by as much as `μ` overstates the mean level. -/
def shareBound {Ω : Type} [Fintype Ω] [Nonempty Ω] (K : Ω → ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  (unif Ω).pr (k < K ·) + (μ - (unif Ω).ex (K ·))

/-- For the levels above, that is a precise bound on the share. -/
theorem share_precision {X : Type} [Fintype X] [Nonempty X] {J k u : ℕ} [NeZero J] {Λ : X → ℕ} {f : X → ℝ}
    (accurate : ∀ x, J * f x - 2 ≤ Λ x ∧ Λ x ≤ J * f x)
    (bounds : J * shareBound (level J Λ) ((unif X).ex f) k ≤ u ∧ u ≤ J * shareBound (level J Λ) ((unif X).ex f) k + 2) :
    (unif (X × Fin J)).pr (k < level J Λ ·) ≤ u / J ∧ u / J ≤ (unif (X × Fin J)).pr (k < level J Λ ·) + 4 / J := by
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 (Nat.pos_of_neZero J)
  obtain ⟨low, high⟩ := mean_level accurate
  have ge := (le_div_iff₀' pos).2 bounds.1
  have le := div_le_div_of_nonneg_right bounds.2 pos.le
  rw [add_div, mul_div_cancel_left₀ _ pos.ne'] at le
  unfold shareBound at ge le
  rw [show (4 / J : ℝ) = 2 / J + 2 / J by ring]
  constructor <;> linarith

variable {α : Type} {e : α → Tree}

section Shares

variable {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)]

/-- **Lemma 9.1.** A share is the mean level less all the other shares, and on these Merlin can prove lower bounds. -/
theorem provableAbove_shareBound {K : ∀ a, X a → ℕ} {μ : α → ℝ} {k : α → ℕ} (hX : Domain e X)
    (hK : LowerCertified (ext e X) fun z => K z.1 z.2) (small : PBound (ext e X) fun z => K z.1 z.2) (hμ : ProvableAbove e μ)
    (hk : PTime e k) : ProvableAbove e fun a => shareBound (K a) (μ a) (k a) := by
  -- A point counts in one share for each `j ≠ k` below its level.
  let others (a : α) (z : X a) : ℕ := if k a < K a z then K a z - 1 else K a z
  have certified : LowerCertified (ext e X) fun z => others z.1 z.2 :=
    (hK.le (k := fun j : Σ _ : Σ a, X a, ℕ => if j.2 ≤ k j.1.1 then j.2 else j.2 + 1) Sigma.fst ptree_ext (by ptime)).congr
      fun j => by simp only [others]; split_ifs <;> omega
  have each := certified.provableBelow (small.of_le fun z => by simp only [others]; split_ifs <;> omega)
  refine ((each.mean (F := fun a z => others a z) hX).add hμ).congr fun a => ?_
  have count (z : X a) : (others a z : ℝ) = K a z - if k a < K a z then 1 else 0 := by
    simp only [others]
    split_ifs with h
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
    · rw [sub_zero]
  simp only [count, Law.ex_sub, shareBound, Law.pr_eq]
  ring

variable {Λ : ∀ a, X a → ℕ} {f : ∀ a, X a → ℝ} {J L E : α → ℕ} [∀ a, NeZero (J a)]

omit [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] in
theorem lowerCertified_level (hΛ : LowerCertified (ext e X) fun x => Λ x.1 x.2) (hJ : PTime e J) :
    LowerCertified (ext e fun a => X a × Fin (J a)) fun z => level (J z.1) (Λ z.1) z.2 :=
  (hΛ.le (e' := ext (ext e fun a => X a × Fin (J a)) fun _ => ℕ) (k := fun k => k.2 * J k.1.1 - k.1.2.2)
    (fun k => ⟨k.1.1, k.1.2.1⟩) (PTree.self.fst.fst.node PTree.self.fst.snd.fst) (by ptime)).congr fun _ =>
      (Nat.le_div_iff_mul_le (Nat.pos_of_neZero _)).trans Nat.sub_le_iff_le_add.symm

/-- The sampler, once both setups have been made. The lists have length `t = 2 (L + 1) E`, and `J = 8 t E`. -/
theorem hasSampler_levelled {u : ∀ a, Fin (L a + 1) → ℕ} (hX : Domain e X) (hL : PTime e L) (hE : PTime e E) (hJ : PTime e J)
    (hΛ : LowerCertified (ext e X) fun x => Λ x.1 x.2)
    (hu : UpperCertified (ext e fun a => Fin (L a + 1)) fun k => u k.1 k.2)
    (fine : ∀ a, J a = 8 * (2 * (L a + 1) * E a) * E a) (top : ∀ a z, level (J a) (Λ a) z < L a + 1)
    (accurate : ∀ a x, J a * f a x - 2 ≤ Λ a x ∧ Λ a x ≤ J a * f a x)
    (shares : ∀ a (k : Fin (L a + 1)), let τ := shareBound (level (J a) (Λ a)) ((unif (X a)).ex (f a)) k
      J a * τ ≤ u a k ∧ u a k ≤ J a * τ + 2) :
    ∃ D : ∀ a, Law (X a × Fin (L a + 1)), HasSampler e D (fun a => 1 / E a) ∧ ∀ a, Levelled (f a) (D a) := by
  let K (a : α) (z : X a × Fin (J a)) : Fin (L a + 1) := ⟨level (J a) (Λ a) z, top a z⟩
  have hΩ := hX.prod_fin hJ
  have one (a : α) : (1 : ℝ) ≤ E a := by
    exact_mod_cast Nat.pos_of_ne_zero fun h : E a = 0 => NeZero.ne (J a) (by simp [fine, h])
  have lists : HasSampler e (fun a => law fun z => (z, K a z)) fun a => 1 / E a := by
    refine hasSampler_level (t := fun a => 2 * (L a + 1) * E a) (G := J) (u := u) hΩ hL (by ptime) hJ
      (lowerCertified_level hΛ hJ) hu (fun _ => Nat.pos_of_neZero _) (fun a => div_le_one_of_le₀ (one a) (by positivity))
      (fun a => le_of_eq ?_) fun a k => ?_
    · have := one a
      push_cast
      field_simp
    · have precision : (1 / E a / (2 * (2 * (L a + 1) * E a : ℕ)) : ℝ) = 4 / J a := by
        have := one a
        rw [fine]
        push_cast
        field_simp
        norm_num
      rw [precision]
      exact share_precision (accurate a) (shares a k)
  have results := hΩ.prod_fin (hL.addNat (.const 1))
  have drop : PTime (ext e fun a => (X a × Fin (J a)) × Fin (L a + 1)) fun z => (z.2.1.1, z.2.2) := by ptime
  have sampler := lists.map (γ := fun a => X a × Fin (L a + 1)) (f := fun _ z => (z.1.1, z.2))
    results.short results.read drop
  exact ⟨_, sampler, fun a => levelled_level (accurate a) (top a)⟩

end Shares

/-- **A uniform point with its level.** There is one function `f` for each `s : σ a`, and the same setup serves them all. -/
theorem exists_levelled_sampler {σ : α → Type} [∀ a, Coded (σ a)] {X : (Σ a, σ a) → Type} [∀ s, Coded (X s)]
    [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)] {f : ∀ s, X s → ℝ} {L E : (Σ a, σ a) → ℕ} (short : Bounded e σ)
    (hX : Domain (ext e σ) X) (below : ProvableBelow (ext (ext e σ) X) fun x => f x.1 x.2)
    (above : ProvableAbove (ext e σ) fun s => (unif (X s)).ex (f s)) (hL : PTime (ext e σ) L) (hE : PTime (ext e σ) E)
    (range : ∀ s x, 0 ≤ f s x ∧ f s x ≤ L s) (pos : ∀ s, 0 < E s) :
    ∃ (W : Setup e) (D : ∀ s : Σ w, σ (W.input w), Law (X (W.forget s) × Fin (L (W.forget s) + 1))),
      HasSampler (ext W.code fun w => σ (W.input w)) D (fun s => 1 / E (W.forget s)) ∧
      ∀ s, Levelled (f (W.forget s)) (D s) := by
  obtain ⟨J, hJ, fine⟩ : ∃ J, PTime (ext e σ) J ∧ ∀ s, J s = 8 * (2 * (L s + 1) * E s) * E s :=
    ⟨fun s => 8 * (2 * (L s + 1) * E s) * E s, by ptime, fun _ => rfl⟩
  have nonzero (s) : NeZero (J s) := ⟨by simp [fine, (pos s).ne']⟩
  -- The first string fixes the levels.
  obtain ⟨W₁, Λ, hΛ, accurate⟩ := (below.nat_mul hJ.weaken).exists_lowerCertified₂ (F := fun s x => J s * f s x)
    short hX.short fun s x => mul_nonneg (Nat.cast_nonneg _) (range s x).1
  have top (s z) : level (J (W₁.forget s)) (Λ s) z < L (W₁.forget s) + 1 := by
    exact_mod_cast sub_lt_iff_lt_add.1 ((level_near (accurate s) z).1.trans_le (range _ _).2)
  replace hX := hX.pull _ (W₁.reads_forget σ)
  replace hJ := hJ.pull _ (W₁.reads_forget σ)
  replace hL := hL.pull _ (W₁.reads_forget σ)
  replace hE := hE.pull _ (W₁.reads_forget σ)
  -- The second string lets Merlin bound the shares.
  have shares := provableAbove_shareBound (e := ext (ext W₁.code fun w => σ (W₁.input w)) fun s => Fin (L (W₁.forget s) + 1))
    (K := fun k => level (J (W₁.forget k.1)) (Λ k.1)) (k := fun k => k.2) ((hX.prod_fin hJ).pull _ ptree_ext)
    ((lowerCertified_level hΛ hJ).pull _ (ptree_ext.ext_map _))
    (hL.weaken.weaken.pbound.of_le fun z => Nat.le_of_lt_succ (top _ _))
    ((above.pull _ (W₁.reads_forget σ)).pull _ ptree_ext) (by ptime)
  obtain ⟨W₂, u, hu, bounds⟩ := ProvableBelow.exists_upperCertified₂ (X := fun s => Fin (L (W₁.forget s) + 1))
    (F := fun s k => J (W₁.forget s) * shareBound (level (J (W₁.forget s)) (Λ s)) ((unif _).ex (f (W₁.forget s))) k)
    ((shares.nat_mul hJ.weaken).congr fun _ => (mul_neg _ _).symm) (short.pull _ W₁.reads) (by ptime) fun s k =>
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Law.pr_nonneg _ _) (sub_nonneg.2 (mean_level (accurate s)).2))
  have reads := W₂.reads_forget fun w => σ (W₁.input w)
  exact ⟨W₁.trans W₂, hasSampler_levelled (Λ := fun s => Λ (W₂.forget s)) (hX.pull _ reads) (hL.pull _ reads)
    (hE.pull _ reads) (hJ.pull _ reads) (hΛ.pull _ (reads.ext_map _)) hu (fun _ => fine _) (fun _ => top _)
    (fun _ => accurate _) bounds⟩

end CollisionNP
