import SumsOfProducts.Layers.SmallViews

/-!
# One layer of gates (Lemma 12.2)

First *gather*: the arguments of each gate come down to `H` shares, held by that gate's collectors. Then *split*: each
collector announces one digest for all its gates, after which its helpers hold shares of every function of its part of
the arguments. A gate is a sum of products of `H` such functions, so it is now shared among the `H`-tuples of helpers.
These tuples are the players of the next layer.
-/

noncomputable section

namespace SumsOfProducts

open Filter Set

/-! ## The protocol -/

/-- After each collector has split its lists, the tuples of helpers hold shares of every function of the `H` lists that
belong to a gate `τ`. -/
theorem split_at_collectors (H ρ Δ κ c : ℕ) : ∃ c', ∀ᶠ u : ℕ in atTop,
    ∀ (Ω : Type) [Finite Ω] (t : ℕ) (L : Fin H → Fin (u ^ ρ) → Space Ω) (helper : Fin H → Fin (u ^ ρ) → Fin t → Space Ω)
      (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ) (Γ : (Fin H → Fin (u ^ ρ)) → Fin H → Set (Ω → 𝔽₂)),
      u ≤ t ^ κ → (∀ h τ₀, IsShared Δ (L h τ₀) (helper h τ₀)) → 0 < m → m ≤ u ^ c →
      (∀ τ h, IsList m (computed c u m 𝒦 (L h (τ h))) (Γ τ h)) →
      ∃ 𝒦', Extends c' u (m * u ^ 2) (⋃ h, range (L h)) 𝒦 (H * u ^ ρ * (m * u)) 𝒦' ∧
        ∀ τ, ∀ f ∈ 𝒟 (𝒦 ∪ ⋃ h, Γ τ h),
          f ∈ shares c' u (m * u ^ 2) 𝒦' fun v : Fin H → Fin t => ⨆ h, helper h (τ h) (v h) := by
  obtain ⟨c', split⟩ := split_lists (c + ρ * H) Δ κ
  refine ⟨c' + 1, ?_⟩
  filter_upwards [split, eventually_gt_atTop H] with u split hu Ω _ t L helper 𝒦 m Γ enough shared m_pos hm lists
  have u_pos : 0 < u := by omega
  have square : m * u ^ 2 = u * (m * u) := by ring
  have fanIn : m * u ≤ m * u ^ 2 := square ▸ Nat.le_mul_of_pos_left _ u_pos
  choose 𝒦₁ talk splits using fun p : Fin H × Fin (u ^ ρ) =>
    split Ω (Fin t) {τ : Fin H → Fin (u ^ ρ) // τ p.1 = p.2} (L p.1 p.2) (helper p.1 p.2) 𝒦 m (fun τ => Γ τ p.1)
      (shared _ _) (by simpa using enough)
      ((Fintype.card_subtype_le _).trans (by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
        exact Nat.pow_le_pow_right u_pos (by omega)))
      m_pos (hm.trans (Nat.pow_le_pow_right u_pos (by omega)))
      fun τ => (lists τ p.1).mono le_rfl (computed_mono (by omega) le_rfl le_rfl (by rw [τ.2]))
  obtain ⟨𝒦', talk, heard⟩ := Extends.exists_common fun p => (talk p).mono (𝒲' := ⋃ h, range (L h)) c'.le_succ fanIn
    (fun W hW => ⟨L p.1 p.2, mem_iUnion.2 ⟨p.1, p.2, rfl⟩, le_of_eq hW⟩) le_rfl
  refine ⟨𝒦', by simpa using talk, fun τ f hf => ?_⟩
  choose Υ known splits using fun h => splits (h, τ h) ⟨τ, rfl⟩
  -- Multiply out the `H` inclusions.
  obtain ⟨share, mem, sum⟩ := mem_iSup_iff_shares.1 (determined_union_le_iSup 𝒦 (determined_iUnion_le_iSup splits) hf)
  refine ⟨share, fun v =>
    gates_subset_computed u_pos (by positivity) ⟨⋃ h, Υ h (v h), ?_, determined_mono ?_ (mem v)⟩, sum⟩
  · refine (IsList.iUnion fun h => (known h (v h)).mono le_rfl (computed_mono le_rfl fanIn (heard _) ?_)).mono ?_ le_rfl
    · exact inf_le_right.trans (le_iSup (fun h => helper h (τ h) (v h)) h)
    · rw [square, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hu.le
  · exact union_subset (talk.subset.trans subset_union_left)
      (iUnion_subset fun h => union_subset_union (heard _) (subset_iUnion (fun h => Υ h (v h)) h))

/-- If the players `U` hold shares of the arguments of `u ^ (ρ H)` gates, then after a few messages from speakers with
views in `𝒲` the players `U'` hold shares of the gates. The growth of the fan-in does not depend on `ρ`. -/
def CanEvaluate {X P P' : Type} [Fintype X] [Fintype P] [Fintype P'] (c c' u ρ H : ℕ) (𝒲 : Set (View X))
    (U : P → View X) (U' : P' → View X) : Prop :=
  ∀ (Y : Type) [Finite Y] (𝒦 𝒢 : Set (BoolFun (X ⊕ Y))) (m : ℕ), 0 < m → m ≤ u ^ c →
    IsList (u ^ (ρ * H)) (gates m 𝒦 (shares c u m 𝒦 fun v => seen Y (U v))) 𝒢 →
    ∃ 𝒦', Extends c' u (m * u ^ (5 * H + 2)) (seen Y '' 𝒲) 𝒦 (m * u ^ (5 * H + 2) * u ^ ρ) 𝒦' ∧
      𝒢 ⊆ shares c' u (m * u ^ (5 * H + 2)) 𝒦' fun v => seen Y (U' v)

/-- Gather, then split. -/
theorem canEvaluate_of_canGather (H ρ Δ κ c c₁ : ℕ) : ∃ c', ∀ᶠ u : ℕ in atTop,
    ∀ (X P P' : Type) [Fintype X] [Fintype P] [Fintype P'] (t : ℕ) (𝒲 : Set (View X)) (U : P → View X)
      (U' : P' → View X) (L : Fin H → Fin (u ^ ρ) → View X) (helper : Fin H → Fin (u ^ ρ) → Fin t → View X),
      t ≤ u → u ≤ t ^ κ → CanGather c c₁ u H 𝒲 U L → (∀ h τ₀, IsShared Δ (L h τ₀) (helper h τ₀)) →
      (∀ (τ : Fin H → Fin (u ^ ρ)) (v : Fin H → Fin t), ∃ p, ∀ h, helper h (τ h) (v h) ≤ U' p) →
      CanEvaluate c c' u ρ H (𝒲 ∪ ⋃ h, range (L h)) U U' := by
  obtain ⟨c₂, split⟩ := split_at_collectors H ρ Δ κ (c₁ + (c + 5 * H))
  refine ⟨c₁ + (H + c₂), ?_⟩
  filter_upwards [split, eventually_gt_atTop H] with u split hu
  intro X P P' _ _ _ t 𝒲 U U' L helper fewHelpers enough gather shared pooled Y _ 𝒦 𝒢 m m_pos hm layer
  have u_pos : 0 < u := by omega
  -- Number the gates with `H` digits, and number the arguments of each.
  obtain ⟨f, isGate, covers⟩ := layer.exists_tuple (mem_gates_of_mem_determined (zero_mem _))
  have number : (Fin H → Fin (u ^ ρ)) ≃ Fin (u ^ (ρ * H)) := Fintype.equivOfCardEq (by simp [pow_mul])
  choose Γ arguments depends using fun τ => isGate (number τ)
  choose arg held listed using fun τ => (arguments τ).exists_tuple zero_mem_shares
  obtain ⟨𝒦₁, talk₁, gathered⟩ := gather Y (Fin m) 𝒦 m (fun i τ => arg τ i) (by simp) m_pos hm fun i τ => held τ i
  choose part known isPublic using gathered
  obtain ⟨𝒦₂, talk₂, split⟩ := split _ t (fun h τ₀ => seen Y (L h τ₀)) (fun h τ₀ v => seen Y (helper h τ₀ v)) 𝒦₁
    (m * u ^ (5 * H)) (fun τ h => range fun i => part i τ h) enough (fun h τ₀ => isShared_seen (shared h τ₀))
    (by positivity) ((Nat.mul_le_mul_right _ hm).trans (pow_add u c _ ▸ Nat.pow_le_pow_right u_pos (by omega)))
    fun τ h => .range ((Fintype.card_fin m).trans_le (Nat.le_mul_of_pos_right m (by positivity)))
      fun i => computed_mono (by omega) le_rfl le_rfl le_rfl u_pos (by positivity) (known i τ h)
  rw [pow_add, ← mul_assoc]
  refine ⟨𝒦₂, ?_, fun g hg => ?_⟩
  · refine ((talk₁.mono (by omega) (Nat.le_mul_of_pos_right _ (by positivity)) (seen_speakers subset_union_left) le_rfl
      u_pos (by positivity)).trans (talk₂.mono (by omega) le_rfl (fun W hW => ?_) le_rfl)).mono_length ?_
    · obtain ⟨h, τ₀, rfl⟩ := mem_iUnion.1 hW
      exact ⟨_, mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨h, τ₀, rfl⟩)), le_rfl⟩
    · have rows : 0 < u ^ ρ := by positivity
      calc m * u ^ (5 * H + 1) + H * u ^ ρ * (m * u ^ (5 * H) * u) = m * u ^ (5 * H) * u * (1 + H * u ^ ρ) := by ring
        _ ≤ m * u ^ (5 * H) * u * (u * u ^ ρ) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = m * u ^ (5 * H) * u ^ 2 * u ^ ρ := by ring
  · obtain ⟨τ, rfl⟩ : ∃ τ, f (number τ) = g := number.surjective.exists.1 (covers hg)
    have ofParts : f (number τ) ∈ 𝒟 (𝒦₁ ∪ ⋃ h, range fun i => part i τ h) := by
      refine determined_le (union_subset (fun q hq => subset_determined (.inl (talk₁.subset hq)))
        ((listed τ).trans (range_subset_iff.2 fun i => ?_))) (depends τ)
      exact (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun h _ =>
        subset_determined (.inr (mem_iUnion.2 ⟨h, i, rfl⟩)))).1 (determined_mono subset_union_left (isPublic i τ))
    refine shares_mono (c := H + c₂) (by omega) le_rfl le_rfl u_pos (by positivity)
      (shares_subset_shares (by simpa using Nat.pow_le_pow_left fewHelpers H) (fun v => ?_) u_pos (by positivity)
        (split τ _ ofParts))
    obtain ⟨p, sees⟩ := pooled τ v
    exact ⟨p, iSup_le fun h => seen_mono (sees h)⟩

/-! ## The views -/

/-- The number `t` of helpers is a power of `u` that is small enough for Lemma 11.6, and adds few charts. -/
theorem exists_number_of_helpers (W H hi g η : ℕ) (hg : 0 < g) (hW : 0 < W) : ∃ κ, ∀ᶠ u : ℕ in atTop,
    ∃ t, t ≤ u ∧ u ≤ t ^ κ ∧ (H * t) ^ (2 * η) ≤ u ∧
      ∀ l, u ≤ (W ^ l) ^ hi → l ≤ 2 * g * (l / g) ∧ t ^ g ≤ 2 ^ (l / g) := by
  set k := W * (2 * g) * hi + 1 with hk
  have κ_pos : 0 < g * k + 4 * η := by positivity
  refine ⟨2 * (g * k + 4 * η), ?_⟩
  filter_upwards [eventually_exists_root κ_pos (eventually_gt_atTop H), eventually_gt_atTop ((W ^ g) ^ hi)]
  rintro u ⟨t, ht, -, lower, upper⟩ large
  have small {i : ℕ} (h : i ≤ g * k + 4 * η) : t ^ i ≤ u := (Nat.pow_le_pow_right (by omega) h).trans lower
  refine ⟨t, by simpa using small (i := 1) κ_pos, upper, ?_, fun l long => ?_⟩
  · calc (H * t) ^ (2 * η) ≤ (t * t) ^ (2 * η) := Nat.pow_le_pow_left (Nat.mul_le_mul_right t ht.le) _
      _ ≤ u := by rw [← pow_two, ← pow_mul]; exact small (by omega)
  have pos : 0 < l / g := Nat.div_pos (le_of_not_gt fun h =>
    large.not_ge (long.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right hW h.le) hi))) hg
  have twice : l ≤ 2 * g * (l / g) := by nlinarith [Nat.div_add_mod l g, Nat.mod_lt l hg]
  refine ⟨twice, (Nat.pow_le_pow_iff_left (n := k) (by omega)).1 ?_⟩
  calc (t ^ g) ^ k ≤ (W ^ l) ^ hi := by rw [← pow_mul]; exact (small (by omega)).trans long
    _ ≤ ((2 ^ W) ^ (2 * g * (l / g))) ^ hi :=
      Nat.pow_le_pow_left ((Nat.pow_le_pow_right hW twice).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) hi
    _ ≤ (2 ^ (l / g)) ^ k := by
      simp only [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by rw [hk]; nlinarith)

/-- **Lemma 12.2.** The next players form a tensor family again. Its order is smaller by about the factor `lo' + 1`, so
that they are few enough for the next layer. This is where the views grow. -/
theorem exists_next_players {a b ρ : ℕ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (H Λ : ℕ) :
    ∃ lo : ℕ, ∀ hi : ℕ, ∃ Λ' : ℕ, ∀ᶠ w : ℕ in atTop, ∀ lo' η c, ∃ c', ∀ᶠ u : ℕ in atTop,
      ∀ (X : Type) [Fintype X] (l E : ℕ) (F : TensorFamily X (w ^ a) l), 0 < E → (2 * (E * w ^ H)) ^ 8 ≤ w ^ a →
        F.Fits u Λ E (36 * b ^ 2) lo hi (2 * η + 8 * hi) →
        ∃ (l' : ℕ) (F' : TensorFamily X (w ^ a) l') (𝒲 : Set (View X)),
          F'.Fits u Λ' (E * w ^ H) b lo' (2 * (lo' + 1) * hi) η ∧
          IsList ((2 * H + 1) * u ^ ρ) (smallViews X (8 * hi) u) 𝒲 ∧ CanEvaluate c c' u ρ H 𝒲 F.view F'.view := by
  obtain ⟨lo, collectors⟩ := exists_collectors (b := 36 * b ^ 2) ha (by positivity) ρ H Λ
  refine ⟨lo + 1, fun hi => ?_⟩
  obtain ⟨Λ', collectors⟩ := collectors hi
  refine ⟨Λ' * H, ?_⟩
  filter_upwards [collectors, eventually_gt_atTop 0] with w collectors w_pos lo' η c
  have W_pos : 0 < w ^ a := by positivity
  generalize w ^ a = W at *
  obtain ⟨c₁, collectors⟩ := collectors c
  obtain ⟨κ, numbers⟩ := exists_number_of_helpers W H hi (lo' + 1) η (by omega) W_pos
  obtain ⟨c', evaluate⟩ := canEvaluate_of_canGather H ρ (lo' + 1) κ c c₁
  refine ⟨c', ?_⟩
  filter_upwards [collectors, numbers, evaluate, eventually_ge_atTop (2 ^ (8 * hi)), eventually_gt_atTop 0]
  rintro u collectors ⟨t, fewHelpers, enough, newCharts, orders⟩ evaluate large u_pos X _ l E F hE thin
    ⟨bounded, fewCharts, short, long⟩
  generalize Fintype.card F.Chart = Q at bounded fewCharts
  have charts {i : ℕ} (h : i ≤ 2 * η + 8 * hi) : Q ^ i ≤ u := pow_le_of_pow_le u_pos h fewCharts
  have shorter {i : ℕ} (h : i ≤ (lo + 1) * l) : W ^ i ≤ u := pow_le_of_pow_le u_pos h (by rwa [pow_mul])
  obtain ⟨twice, codes⟩ := orders l long
  have tolerance : 18 * b ^ 2 * (l / (36 * b ^ 2) + l / (36 * b ^ 2)) ≤ l := by
    nlinarith [Nat.mul_div_le l (36 * b ^ 2)]
  -- The collectors, their helpers, and the tuples of helpers.
  obtain ⟨L, 𝒲, families, speakers, gather⟩ := collectors X l Q E _ F bounded
    (by rw [← pow_mul]; exact shorter (by nlinarith)) long
  choose G boundedG collector isCollector using families
  choose G' boundedG' helper shared using fun h =>
    (boundedG h).exists_helpers lo'.succ_pos hb (Nat.mul_div_le _ _) twice codes tolerance
  obtain ⟨F', boundedF', pooled⟩ := TensorFamily.exists_pooled boundedG'
  rw [← pow_mul] at boundedF'
  refine ⟨_, F', 𝒲 ∪ ⋃ h, range (L h), boundedF'.fits ?_ ?_ ?_, ?_,
    evaluate X _ _ t 𝒲 F.view F'.view L (fun h τ₀ v => (G' h).view (helper h (collector h τ₀) v)) fewHelpers enough
      gather (fun h τ₀ => isCollector h τ₀ ▸ shared h _) fun τ v => pooled _⟩
  · refine (Nat.pow_le_pow_iff_left (n := 2) (by omega)).1 ?_
    calc ((H * (Q * t)) ^ η) ^ 2 = Q ^ (2 * η) * (H * t) ^ (2 * η) := by rw [← mul_pow, ← pow_mul', mul_left_comm]
      _ ≤ u ^ 2 := pow_two u ▸ Nat.mul_le_mul (charts (by omega)) newCharts
  · rw [← pow_mul]
    exact shorter ((Nat.mul_le_mul_right _ lo'.le_succ).trans
      ((Nat.mul_div_le _ _).trans (Nat.le_mul_of_pos_left l lo.succ_pos)))
  · rw [pow_mul _ _ hi, ← pow_mul' W]
    exact long.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right W_pos twice) hi)
  · have b_sq : 0 < b ^ 2 := by positivity
    have small {z : ℕ} (hz : z ≤ l / (36 * b ^ 2) + l / (36 * b ^ 2)) :=
      tensorViews_subset_smallViews (X := X) (z := z) (by positivity) thin
        ((Nat.mul_le_mul (by omega) hz).trans tolerance) long (charts (by omega)) large
    refine ((speakers.mono le_rfl (small (Nat.le_add_right _ _))).union (.iUnion fun h => .range le_rfl fun τ₀ =>
      small le_rfl ⟨G h, _, boundedG h, _, isCollector h τ₀⟩)).mono ?_ le_rfl
    simp only [Fintype.card_fin]
    nlinarith [Nat.le_self_pow hρ.ne' u]

end SumsOfProducts
