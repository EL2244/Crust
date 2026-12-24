import ThresholdCircuits.Regions.Merge

/-!
# The cost of a new vertex

A formula for a new vertex guesses the strings inside it, compares them, and multiplies the entries of the hosted
vertices and of the router. So its degree is that of the hosted vertices, plus a multiple of the length `ℓ` of the
strings that it handles. This is our form of the paper's count of the objects that a stage creates.
-/

noncomputable section

namespace ThresholdCircuits.Stage

open Finset

variable {Gen Γ X Ω ι : Type} [Fintype Γ] {keep : Gen → Prop} [DecidablePred keep] {N ℓ : ℕ}
  {𝓡 : Router Γ (Rest keep) N} {o : 𝓡.Outcome}

/-! ## The lengths of the strings -/

/-- A bound on the string on each edge of a new vertex. -/
def length (𝓡 : Router Γ (Rest keep) N) (o : 𝓡.Outcome) (k : Gen × Bool) : ℕ :=
  if h : keep k.1 then 𝓡.received o else 𝓡.edge o (⟨k.1, h⟩, k.2)

theorem length_le (k : Gen × Bool) : length 𝓡 o k ≤ 𝓡.volume o := by
  unfold length
  split_ifs
  exacts [𝓡.received_le o, 𝓡.edge_le o _]

variable [Fintype Gen]

theorem sum_length_sq :
    ∑ k, length 𝓡 o k ^ 2 = Fintype.card (Kept keep) * 𝓡.received o ^ 2 + ∑ k, 𝓡.edge o k ^ 2 := by
  rw [Fintype.sum_prod_type, ← Fintype.sum_subtype_add_sum_subtype keep, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  simp only [length, fun g : {g // keep g} => g.2, fun g : Rest keep => g.2, dite_true, dite_false, sum_const,
    card_univ, smul_eq_mul]

variable [Fintype X] {step : Gen → Γ → Γ} {p : Γ} {twist : Gen → Γ × X → Γ × X}

section

variable {T : Γ × X → (Gen × Bool → List (Bits N)) → ℤ} {x : Gen × Bool → List (Bits N)}
  {z : Slot Γ X keep → List (Bits N)}

/-- The strings that pass through a port have been received from the router. -/
theorem ports_le (h : merge step 𝓡 p twist T o x z ≠ 0) (k) : ∑ f, ((z (.inr (f, k))).length + 1) ≤ 𝓡.received o := by
  refine le_trans ?_ (𝓡.short _ _ _ _ _ (merge_ne_zero h).2.2).2
  simp only [bundle, length_pack, Fintype.sum_prod_type (α₁ := Γ), Fintype.sum_prod_type (α₁ := X)]
  exact sum_le_sum fun a _ => sum_le_sum fun c _ =>
    single_le_sum (f := fun k => (z (.inr ((a, c), k))).length + 1) (fun _ _ => Nat.zero_le _) (mem_univ k)

/-- The strings on the edges of a new vertex are as short as its outcome says. -/
theorem outside_short (h : merge step 𝓡 p twist T o x z ≠ 0) (bij : ∀ g, (twist g).Bijective) (k) :
    (x k).length ≤ length 𝓡 o k := by
  obtain ⟨fits, -, node⟩ := merge_ne_zero h
  obtain ⟨g, d⟩ := k
  unfold length
  split_ifs with hg
  · refine le_trans (le_of_eq ?_) (ports_le h (⟨g, hg⟩, d))
    rw [← fits.2 (⟨g, hg⟩, d), length_pack]
    cases d
    exacts [rfl, (bij g).sum_comp fun f => (z (.inr (f, ⟨g, hg⟩, true))).length + 1]
  · exact (𝓡.short _ _ _ _ _ node).1 (⟨g, hg⟩, d)

/-- The strings inside a new vertex are no longer than those of its hosted vertices and its router. -/
theorem inside_short (h : merge step 𝓡 p twist T o x z ≠ 0) (short : ∀ c s, T c s ≠ 0 → ∀ k, (s k).length ≤ ℓ)
    (volume : 𝓡.volume o ≤ ℓ) : ∀ k, (z k).length ≤ ℓ
  | .inl (c, k) => short c _ ((merge_ne_zero h).2.1 c) k
  | .inr (f, k) => Nat.le_of_succ_le <|
    ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ f)).trans (ports_le h k)).trans
      ((𝓡.received_le o).trans volume)

/-- The heights of the factors add up. -/
theorem abs_merge_le {H : Γ × X → ℕ} {H' : ℕ} (old : ∀ c s, |T c s| ≤ 2 ^ H c)
    (new : ∀ b b' e, |𝓡.node p o b b' e| ≤ 2 ^ H') : |merge step 𝓡 p twist T o x z| ≤ 2 ^ (∑ c, H c + H') := by
  rw [merge, abs_mul, abs_mul, abs_prod, pow_add, ← prod_pow_eq_pow_sum]
  exact (mul_le_of_le_one_left (by positivity) (by split_ifs <;> simp)).trans
    (mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => old c _) (new ..) (abs_nonneg _) (by positivity))

end

/-! ## The formula -/

/-- The constant `c` bounds the numbers of factors, of strings and of tests in a new vertex. -/
structure Bounds (Γ X : Type) [Fintype Γ] [Fintype X] (keep : Gen → Prop) [DecidablePred keep] (c : ℕ) : Prop where
  pos : 0 < c
  hosted : Fintype.card (Γ × X) ≤ c
  slots : Fintype.card (Slot Γ X keep) ≤ c
  inner : Fintype.card ((Γ × X) × Rest keep) ≤ c
  kept : Fintype.card (Kept keep) ≤ c

variable {code : Code (Bits N)} {cells : Ω → ι → ℕ} {T : Ω → Γ × X → (Gen × Bool → List (Bits N)) → ℤ}
  {degree : Γ × X → ℕ} {H s m count few c B : ℕ}

/-- The cost of an entry, when the strings inside the vertex are given and have at most `ℓ` tokens. -/
theorem cheap_merge (hc : Bounds Γ X keep c) (costs : 𝓡.Costs code H s m count few) (letter : code.CostsAtMost s m)
    (old : ∀ a, CheapOnStrings code cells s (degree a) (T · a)) (volume : 𝓡.volume o ≤ ℓ)
    {x : Gen × Bool → Ω → List (Bits N)} {z : Slot Γ X keep → Ω → List (Bits N)}
    (hx : ∀ k, ∃ n, IsString code cells n (x k)) (hz : ∀ k, ∃ n, IsString code cells n (z k))
    (short : ∀ k ω, (z k ω).length ≤ ℓ) :
    Cheap cells (9 * (c * (c * (ℓ + 1))) * s) (∑ a, degree a + 8 * (c * (c * (ℓ + 1))) * m)
      fun ω => merge step 𝓡 p twist (T ω) o (x · ω) (z · ω) := by
  have long : ℓ + 1 ≤ c * (ℓ + 1) := Nat.le_mul_of_pos_left _ hc.pos
  have inner := IsString.all_eq (ℓ := c * (ℓ + 1)) letter hc.inner (fun q => hz (.inl (q.1, q.2, false)))
    (fun q => hz (.inl ((step q.2 q.1.1, q.1.2), q.2, true)))
    (fun _ _ => (short _ _).trans (by omega)) hc.pos (by omega)
  have ports := IsString.all_eq (ℓ := c * (ℓ + 1)) letter hc.kept
    (fun k => IsString.pack fun f => hz (.inr (bif k.2 then twist k.1 f else f, k))) (fun k => hx (k.1, k.2))
    (fun _ ω => (length_pack_le fun _ => ⟨_, short _ ω⟩).trans (Nat.mul_le_mul_right _ hc.hosted)) hc.pos (by omega)
  have hosted := Cheap.prod univ fun a _ =>
    old a _ _ cells id (fun k => z (.inl (a, k))) (fun i => .inl ⟨i, fun _ => rfl⟩) fun _ => hz _
  have node := costs.cheap p o (fun a => IsString.pack fun q : X × Kept keep => hz (.inl ((a, q.1), q.2.1, q.2.2)))
    (fun a => IsString.pack fun q : X × Kept keep => hz (.inr ((a, q.1), q.2))) fun k => hx (k.1, k.2)
  have h₁ : c ≤ c * (c * (ℓ + 1)) := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : ℓ + 1 ≤ c * (c * (ℓ + 1)) := long.trans (Nat.le_mul_of_pos_left _ hc.pos)
  generalize c * (c * (ℓ + 1)) = W at *
  refine (((inner.mul ports).mul (hosted.mul node)).mono ?_ ?_).congr fun ω => congrArg (· * _) ?_
  · rw [sum_const, card_univ, smul_eq_mul]
    linarith only [Nat.mul_le_mul_right s (hc.hosted.trans h₁), letter.size_pos,
      Nat.le_mul_of_pos_left s (show 0 < W by omega)]
  · linarith only [Nat.mul_le_mul_left m volume, Nat.mul_le_mul_left m h₂, letter.degree_pos, Nat.zero_le (W * m)]
  · rw [Fintype.prod_boole, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
    congr

variable [DecidableEq Gen] [DecidableEq Γ] [DecidableEq X]

/-- **The cost of a new vertex.** Its size grows by a power of `N`, and its degree by a multiple of `ℓ`. -/
theorem cheap_entry (hc : Bounds Γ X keep c) (costs : 𝓡.Costs code H s m count few) (letter : code.CostsAtMost s m)
    (old : ∀ a, CheapOnStrings code cells s (degree a) (T · a)) (short : ∀ ω a s, T ω a s ≠ 0 → ∀ k, (s k).length ≤ ℓ)
    (volume : 𝓡.volume o ≤ ℓ) (pos : 0 < ℓ) (hℓ : ℓ < N) (hB : B < N) (hN : c + 11 ≤ N) :
    CheapOnStrings code cells (N ^ (c + 4) * s) (∑ a, degree a + 18 * c ^ 2 * m * ℓ)
      fun ω x => ∑ z : Slot Γ X keep → Str (Bits N) B, merge step 𝓡 p twist (T ω) o x fun k => (z k).1 := by
  intro Ω₁ ι₁ cells₁ φ x hφ hx
  have c0 := hc.pos
  have s0 := letter.size_pos
  have m0 := letter.degree_pos
  have summand : CheapOnStrings code cells₁ (9 * (c * (c * (ℓ + 1))) * s) (∑ a, degree a + 8 * (c * (c * (ℓ + 1))) * m)
      fun ω => merge step 𝓡 p twist (T (φ ω)) o (x · ω) := by
    intro Ω₂ ι₂ cells₂ ψ z hψ hz
    by_cases fits : ∀ k ω, (z k ω).length ≤ ℓ
    · exact cheap_merge hc costs letter (fun a => ((old a).comp φ hφ).comp ψ hψ) volume
        (fun k => (hx k).imp fun _ h => h.comp hψ) hz fits
    -- If a string is too long, then the entry is zero.
    refine (Cheap.const 0 (by simp) (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity))).congr
      fun ω => by_contra fun ne => fits fun k ω' => ?_
    obtain ⟨n, string⟩ := hz k
    rw [string.length, ← string.length ω]
    exact inside_short ne (short _) volume k
  have slots := hc.slots
  refine (summand.sum (fun ω z h => inside_short h (short _) volume) B).mono ?_ ?_
  · have N0 : 0 < N := by omega
    have cells := le_add_self.trans letter.size
    calc _ ≤ N ^ c * (9 * (N * (N * N)) * s + N * (N * N) * s) + N ^ c * (N ^ 3 * s) := by
          rw [mul_assoc _ code.length]
          have := N.le_mul_self
          gcongr <;> first | omega | exact Nat.succ_le_of_lt (by positivity)
      _ = 11 * (N ^ (c + 3) * s) := by ring
      _ ≤ N * (N ^ (c + 3) * s) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · have letters : Fintype.card (Slot Γ X keep) * ℓ * code.length ≤ c * c * ℓ * m := by
      have := letter.degree
      have := c.le_mul_self
      gcongr <;> omega
    linarith only [letters, Nat.le_mul_of_pos_right (c * c * m) pos, Nat.zero_le (c * c * ℓ * m)]

end ThresholdCircuits.Stage
