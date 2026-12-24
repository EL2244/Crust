import ThresholdCircuits.Regions.Chart

/-!
# A stage in the tower

We carry the stage over to the graphs of the tower. All new vertices get the same entries, as a function of the inputs
of the hosted vertices and of a few bits that say where the vertex is. There are three results: the new tiles are as
their statistics say (`isLayer_stage`), the new network refines the old one (`stage_refines`), and its terms are tame
(`stage_tame`).
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset Stage

variable (𝒯 : Tower) {Ω ι Label α : Type} {N : ℕ}

/-- The input of a new vertex: the inputs of the hosted vertices, and its place. -/
def stageInput (n : ℕ) (i : 𝒯.Colour) (y : 𝒯.V (n + 1) → Ω) (v : 𝒯.V n) : (𝒯.Fiber → Ω) × (𝒯.Spot → Bool) :=
  (fun c => y (𝒯.host n i (v, c)), 𝒯.spot n i v)

/-- The cells of the input of a new vertex. -/
def stageCells (cells : Ω → ι → ℕ) (ω : (𝒯.Fiber → Ω) × (𝒯.Spot → Bool)) : 𝒯.Fiber × ι ⊕ 𝒯.Spot → ℕ :=
  Sum.elim (fun p => cells (ω.1 p.1) p.2) fun s => (ω.2 s).toNat

/-- The labels of the old vertices, as their hosts report them. -/
def oldLabels (n : ℕ) (i : 𝒯.Colour) (d : 𝒯.V n → (𝒯.Fiber → Label) × α) (w : 𝒯.V (n + 1)) : Label :=
  (d ((𝒯.host n i).symm w).1).1 ((𝒯.host n i).symm w).2

theorem sum_oldLabels {M : Type} [AddCommMonoid M] (n : ℕ) (i : 𝒯.Colour) (d : 𝒯.V n → (𝒯.Fiber → Label) × α)
    (f : Label → M) : ∑ w, f (𝒯.oldLabels n i d w) = ∑ v, ∑ c, f ((d v).1 c) :=
  ((𝒯.host n i).symm.sum_comp fun p => f ((d p.1).1 p.2)).trans (Fintype.sum_prod_type _)

variable {𝒯} {i : 𝒯.Colour} (𝓡 : Router (𝒯.Cluster i) (Rest (𝒯.Keeps i)) N) (B : ℕ)
  (entry : Ω → Label → (𝒯.Gen × Bool → List (Bits N)) → ℤ)

/-- The entry of a new vertex whose place is `s`. -/
def entryAt (s : 𝒯.SpotFor i) (ω : 𝒯.Fiber → Ω) (d : (𝒯.Fiber → Label) × 𝓡.Outcome)
    (x : 𝒯.Gen × Bool → List (Bits N)) : ℤ :=
  ∑ z : Slot (𝒯.Cluster i) (𝒯.Sheet i) (𝒯.Keeps i) → Str (Bits N) B,
    merge (𝒯.step i) 𝓡 s.1 s.2.1 (fun c => entry (ω (𝒯.deal i c)) (d.1 (𝒯.deal i c))) d.2 x fun k => (z k).1

/-- The entry of any new vertex. It reads its place from its input. -/
def stageEntry (ω : (𝒯.Fiber → Ω) × (𝒯.Spot → Bool)) (d : (𝒯.Fiber → Label) × 𝓡.Outcome)
    (x : 𝒯.Gen × Bool → List (Bits N)) : ℤ :=
  ∑ s, (if (ω.2 ⟨i, s⟩).toNat = 1 then 1 else 0) * entryAt 𝓡 B entry s ω.1 d x

/-- The tiles of the new network, in coordinates. -/
def chartTiles (n B' : ℕ) : (𝒯.V n → Tile ((𝒯.Fiber → Label) × 𝓡.Outcome) 𝒯.Gen (Bits N) B') ≃
    (𝒯.Cluster i × (𝒯.chart n i).O → Tile ((𝒯.Cluster i × 𝒯.Sheet i → Label) × 𝓡.Outcome) 𝒯.Gen (Bits N) B') :=
  (𝒯.chart n i).down.symm.arrowCongr ((((𝒯.deal i).symm.arrowCongr (.refl _)).prodCongr (.refl _)).prodCongr (.refl _))

variable {𝓡 B entry} {n r a B' C₀ C c H H₁ H' Z s m count few : ℕ} {R : Rounds} {code : Code (Bits N)}
  {cells : Ω → ι → ℕ} {stats : Label → Stats 𝒯.Gen}

/-- In coordinates, this is the network of `Merge.lean`. -/
theorem tileValue_stage (y : 𝒯.V (n + 1) → Ω) (x) :
    tileValue 𝒯.act (fun v => stageEntry 𝓡 B entry (𝒯.stageInput n i y v)) x =
      tileValue (𝒯.chart n i).covering.act ((𝒯.chart n i).covering.entry B 𝓡 fun w => entry (y ((𝒯.chart n i).up w)))
        (chartTiles 𝓡 n B' x) := by
  refine tileValue_equiv (𝒯.chart n i).down (𝒯.chart n i).act_down (fun _ => rfl) fun v z => ?_
  rw [stageEntry, Fintype.sum_eq_single (𝒯.spotAt n i v) fun s ne => by simp [stageInput, spot, ne]]
  simp only [stageInput, spot, Equiv.symm_apply_apply, decide_true, Bool.toNat_true, ite_true, one_mul, entryAt,
    host_down]
  rfl

/-! ## The new tiles -/

/-- The strings of the hosted vertices are within the span. -/
theorem le_span_of_ne_zero (layer : IsLayer code cells H s m stats entry) (d : (𝒯.Fiber → Label) × 𝓡.Outcome) {ω c x}
    (h : entry ω (d.1 c) x ≠ 0) (k) : (x k).length ≤ Stats.span (fun c => stats (d.1 c)) (𝓡.volume d.2) :=
  (layer.short _ _ _ h k).trans (Stats.length_le_span (fun c => stats (d.1 c)) _ c k)

/-- The new entries have `H₁` more binary digits for each unit of work, for the router, and a few for the sums. -/
theorem abs_stageEntry_le (large : 𝒯.IsLarge C c) (layer : IsLayer code cells H s m stats entry)
    (node : ∀ p o b b' e, |𝓡.node p o b b' e| ≤ 2 ^ (H₁ * a * 𝓡.volume o ^ 2)) (hN : 0 < N) (ha : 0 < a) (ω d x) :
    |stageEntry 𝓡 B entry ω d x| ≤
      2 ^ ((H + H₁ + 3 * c * N) * (Stats.next r H' a 𝓡 (fun c => stats (d.1 c)) d.2).work) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Stats.span (fun c => stats (d.1 c)) (𝓡.volume d.2) = ℓ := ⟨_, rfl⟩
  have volume : 𝓡.volume d.2 ≤ ℓ := hℓ ▸ Stats.le_span ..
  have each (p : 𝒯.SpotFor i) : |entryAt 𝓡 B entry p ω.1 d x| ≤
      2 ^ (Fintype.card (Slot (𝒯.Cluster i) (𝒯.Sheet i) (𝒯.Keeps i)) * (2 * N) * ℓ) *
        2 ^ (∑ c, H * (stats (d.1 (𝒯.deal i c))).work + H₁ * a * 𝓡.volume d.2 ^ 2) :=
    (abs_sum_le_sum_abs _ _).trans <| sum_abs_strings_le (card_bits_lt hN)
      (fun z h => inside_short h (fun _ _ h => hℓ ▸ le_span_of_ne_zero layer d h) volume)
      fun z => abs_merge_le (fun _ => layer.abs_le _ _) (node _ _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => le_trans (by split_ifs <;> simp) (each p)).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  norm_cast
  refine (Nat.mul_le_mul_right _ ((large.spotFor i).trans c.lt_two_pow_self.le)).trans ?_
  simp only [← pow_add, Stats.next, hℓ, ← mul_sum, (𝒯.deal i).sum_comp fun c => (stats (d.1 c)).work]
  have square : ℓ ≤ a * ℓ ^ 2 := (Nat.le_self_pow two_ne_zero ℓ).trans (Nat.le_mul_of_pos_left _ ha)
  have pos : 0 < ℓ := hℓ ▸ Stats.span_pos ..
  refine Nat.pow_le_pow_right two_pos ?_
  linarith only [Nat.mul_le_mul (Nat.mul_le_mul_right (2 * N) (large.vertex i).slots) square,
    Nat.mul_le_mul_left (H₁ * a) (Nat.pow_le_pow_left volume 2),
    Nat.le_mul_of_pos_right c (Nat.mul_pos hN (pos.trans_le square)), Nat.zero_le (H * (a * ℓ ^ 2)),
    Nat.zero_le ((H₁ + 3 * c * N) * ∑ c, (stats (d.1 c)).work)]

/-- The new formula is larger by a power of `N`, and has the same degree for each unit of size. -/
theorem cheap_stageEntry (large : 𝒯.IsLarge C c) (layer : IsLayer code cells H s (c ^ 3 * m) stats entry)
    (costs : 𝓡.Costs code H₁ s m count few) (letter : code.CostsAtMost s m) (hB : B < N) (hN : c + 11 ≤ N)
    (d : (𝒯.Fiber → Label) × 𝓡.Outcome) (span : Stats.span (fun c => stats (d.1 c)) (𝓡.volume d.2) < N) :
    CheapOnStrings code (𝒯.stageCells cells) (N ^ (c + 6) * s)
      (c ^ 3 * m * (Stats.next r H' a 𝓡 (fun c => stats (d.1 c)) d.2).size) (stageEntry 𝓡 B entry · d) := by
  intro Ω₁ ι₁ cells₁ ψ z hψ hz
  have each (p : 𝒯.SpotFor i) := cheap_entry (step := 𝒯.step i) (p := p.1) (twist := p.2.1)
    (cells := 𝒯.stageCells cells) (T := fun ω c => entry (ω.1 (𝒯.deal i c)) (d.1 (𝒯.deal i c))) (large.vertex i) costs
    letter (fun c => (layer.cheap _).comp _ fun j => .inl ⟨.inl (𝒯.deal i c, j), fun _ => rfl⟩)
    (fun _ _ _ => le_span_of_ne_zero layer d) (Stats.le_span ..) (Stats.span_pos ..) span hB hN _ _ _ ψ z hψ hz
  have s0 := letter.size_pos
  have N0 : 0 < N := by omega
  refine (Cheap.sum univ fun p _ =>
    ((Cheap.test (𝒯.stageCells cells) (.inr ⟨i, p⟩) 1).comp ψ hψ).mul (each p)).mono ?_ ?_
  · have pos : 1 ≤ N ^ (c + 4) * s := Nat.succ_le_of_lt (by positivity)
    calc _ ≤ N * (3 * (N ^ (c + 4) * s)) + N * (N ^ (c + 4) * s) :=
          add_le_add (Nat.mul_le_mul ((large.spotFor i).trans (by omega)) (by omega)) (Nat.mul_pos N0 pos)
      _ = 4 * (N ^ (c + 5) * s) := by ring
      _ ≤ N * (N ^ (c + 5) * s) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · simp only [Stats.next, ← mul_sum, (𝒯.deal i).sum_comp fun c => (stats (d.1 c)).size]
    have pos := Stats.span_pos (fun c => stats (d.1 c)) (𝓡.volume d.2)
    generalize Stats.span (fun c => stats (d.1 c)) (𝓡.volume d.2) = ℓ at pos ⊢
    linarith only [large.dwarfs 2 (m * ℓ), Nat.mul_pos (pow_pos large.pos 2) (Nat.mul_pos letter.degree_pos pos)]

/-- **The new tiles are as their statistics say.** -/
theorem isLayer_stage (large : 𝒯.IsLarge C c) (layer : IsLayer code cells H s (c ^ 3 * m) stats entry)
    (costs : 𝓡.Costs code (H₁ * a) s m count few) (letter : code.CostsAtMost s m) (ha : 0 < a) (hB : B < N)
    (hN : c + 11 ≤ N) (span : ∀ (d : 𝒯.Fiber → Label) o, Stats.span (fun c => stats (d c)) (𝓡.volume o) < N) :
    IsLayer code (𝒯.stageCells cells) (H + H₁ + 3 * c * N) (N ^ (c + 6) * s) (c ^ 3 * m)
      (fun d => .next r H' a 𝓡 (fun c => stats (d.1 c)) d.2) (stageEntry 𝓡 B entry) where
  short ω d x h := by
    obtain ⟨p, -, term⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, -, nonzero⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul term)
    exact outside_short nonzero p.2.2
  abs_le := abs_stageEntry_le large layer costs.abs_le (by omega) ha
  cheap d := cheap_stageEntry large layer costs letter hB hN d (span ..)

/-! ## The new network -/

/-- **The new network refines the old one,** with a tiny mass. -/
theorem stage_refines [Fintype Label] (large : 𝒯.IsLarge C c) (layer : IsLayer code cells (B * N) s m stats entry)
    (small : ∀ d, (stats d).Small B Z) (works : 𝓡.Works (𝒯.step i ·) R C₀ C (c * B)) (pos : 0 < B) (hB : B < N)
    (labels : Fintype.card Label ≤ 2 ^ N) (y : 𝒯.V (n + 1) → Ω) (ok : (𝒯.V (n + 1) → Label) → ℤ)
    (hok : ∀ d, |ok d| ≤ 1) :
    Refines r R.count (fun x : 𝒯.V (n + 1) → Tile Label 𝒯.Gen (Bits N) B => ∑ w, (stats (x w).1).counters)
      (fun x => ok (fun w => (x w).1) * tileValue 𝒯.act (fun w => entry (y w)) x)
      (fun x : 𝒯.V n → Tile ((𝒯.Fiber → Label) × 𝓡.Outcome) 𝒯.Gen (Bits N) (c ^ 5 * B) =>
        ∑ v, (Stats.next r (c * B * N) a 𝓡 (fun c => stats ((x v).1.1 c)) (x v).1.2).counters)
      (fun x => ok (𝒯.oldLabels n i fun v => (x v).1) *
        tileValue 𝒯.act (fun v => stageEntry 𝓡 B entry (𝒯.stageInput n i y v)) x) (2 ^ N)⁻¹ := by
  let up := (𝒯.chart n i).up
  have discount : B * N + (Fintype.card (𝒯.Gen × Bool) + 2) * (2 * N) ≤ c * B * N := by
    have gen : 2 * Fintype.card (𝒯.Gen × Bool) + 5 ≤ c := by have := large.gen; have := large.absolute; omega
    linarith only [Nat.mul_le_mul_right (B * N) gen,
      Nat.le_mul_of_pos_right ((Fintype.card (𝒯.Gen × Bool) + 2) * N) pos]
  have mass (w) := sum_tiles_le (B := B) (entry := entry (y (up w))) (card_bits_lt (pos.trans hB))
    (labels.trans (Nat.pow_le_pow_right two_pos (by omega))) (fun d => (small d).work_pos)
    (fun d x h k => (layer.short _ d x h k).trans ((small d).length_le_work k)) (layer.abs_le _) discount
  have refines := (𝒯.chart n i).covering.refines (T := fun w => entry (y (up w))) works (large.room i pos hB) r
    (fun d => ok fun w => d (up.symm w)) (fun _ => hok _) (fun d => (stats d).counters)
    (fun d => c * B * N * (stats d).work) mass
  refine (refines.equiv (up.symm.arrowCongr (.refl _)) (fun x => (up.sum_comp _).symm) fun x => ?_).regroup ?_
    fun ψ _ => Fintype.sum_equiv (chartTiles 𝓡 n _) _ _ fun x => ?_
  · exact congrArg₂ _ (by simp) (tileValue_equiv up (𝒯.chart n i).act_up (fun _ => rfl) fun _ _ => rfl)
  · refine (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
      (Fintype.card_congr up ▸ Fintype.card_ne_zero)).trans ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  · rw [tileValue_stage, ← (𝒯.chart n i).down.sum_comp]
    refine congrArg (ψ · * _) (sum_congr rfl fun v _ => ?_)
    simp only [Stats.next, Stage.counters, ← (𝒯.deal i).sum_comp]
    rfl

/-- **The terms that are not zero are tame,** for a demand that is proportional to the traffic of the kept colour. -/
theorem stage_tame {B₁ : ℕ} (layer : IsLayer code cells H s m stats entry) (works : 𝓡.Works (𝒯.step i ·) R C₀ C B₁)
    {y : 𝒯.V (n + 1) → Ω} {x : 𝒯.V n → Tile ((𝒯.Fiber → Label) × 𝓡.Outcome) 𝒯.Gen (Bits N) B'}
    (h : tileValue 𝒯.act (fun v => stageEntry 𝓡 B entry (𝒯.stageInput n i y v)) x ≠ 0) :
    𝓡.Tame R C₀ C (128 * Fintype.card 𝒯.Fiber * ∑ v, ∑ c, (stats ((x v).1.1 c)).trafficOn (𝒯.Keeps i))
      fun v => (x v).1.2 := by
  rw [tileValue_stage] at h
  refine .of_equiv (𝒯.chart n i).down (((𝒯.chart n i).covering.tame works (fun w => layer.short _) h).mono ?_)
  simp only [← (𝒯.chart n i).down.sum_comp, ← (𝒯.deal i).sum_comp]
  refine Nat.mul_le_mul_right _ ?_
  simp only [← Fintype.card_congr (𝒯.deal i), Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype]
  linarith only [Nat.mul_le_mul_left (Fintype.card (𝒯.Cluster i) * Fintype.card (𝒯.Sheet i)) (𝒯.card_colour i)]

end ThresholdCircuits.Tower
