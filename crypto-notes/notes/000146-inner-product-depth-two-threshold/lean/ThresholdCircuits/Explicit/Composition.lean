import ThresholdCircuits.Explicit.Defs

/-!
# Composing explicit reductions

After one particular outcome of a scheme, we substitute a second scheme for some of the wires. The rest of the network
magnifies the small terms of the second scheme, which therefore needs a higher precision, that is, lower prices. These
are the paper's lemmas on substitution, composition and games.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Finset Shared Counters

variable {V ι : Type} {S : Finset V} {σ β τ : Load V}

/-- A network can sit out any number of rounds. Its mass is its largest value. -/
theorem Net.expandsInto_self {loc : ι → V} {c G} {n H s : ℕ} {Q} (net : Net S loc β c G)
    (hH : β.card + #S * c.height ≤ H) (hs : 1 ≤ s) (hQ : Q 0 G) : ExpandsInto n G (2 ^ H * 1) s Q := by
  refine (ExpandsInto.refl (fun x => ?_) hQ).mono le_rfl hs fun _ _ => id
  rw [mul_one]
  exact_mod_cast (net.abs_le x).trans (pow_le_pow_right₀ one_le_two hH)

/-- **Substitution.** A scheme can be applied to a bundle of wires inside a network. -/
theorem IsScheme.substitute {B γ R b} {K N H : ℕ} (h : IsScheme S β B γ R b K N) {loc : ι → V} {c T}
    (net : Net S loc (N • β + τ) c T) (hS : Within (N • β + τ) S) (hH : 2 * (N * β.card) + τ.card + #S * c.height ≤ H) :
    ExpandsInto R.count T (2 ^ H * 1) (b.size N) fun κ G => κ.Bounded (b.size N) ∧ ∃ o ∈ B,
      Net S loc (τ + N • o.1) (c + b.cost K N + .bits (3 * (N * β.card) + τ.card + 1)) G ∧
        (o.2 - γ) * (K * N) ≤ R.excess κ := by
  classical
  obtain ⟨W, _, ends, e⟩ := exists_loadOf (N • β)
  have card : Fintype.card W = N * β.card := by rw [← card_loadOf ends, e, Multiset.card_nsmul]
  rw [← e] at net hS
  obtain ⟨F, hF, eT⟩ := net.cut hS
  rw [funext eT]
  refine (h W ends e).linear (fun x z => F (Sum.elim x z)) (fun x => ?_) fun κ G ⟨hκ, o, ho, hG, ex⟩ =>
    ⟨hκ, o, ho, (hF.contract hG ?_).mono subset_rfl le_rfl ?_, ex⟩
  · have (z : W ⊕ W → Bool) : |(F (Sum.elim x z) : ℝ)| * 1 ≤ 2 ^ (τ.card + #S * c.height) := by
      rw [mul_one]
      exact_mod_cast hF.abs_le _
    refine (sum_le_sum fun z _ => this z).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_add, mul_one]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · have (w : W) := hS (ends w) (Multiset.mem_add.2 (.inl (mem_loadOf.2 ⟨w, rfl⟩)))
    exact Sum.rec (fun w => (this w).1) fun w => (this w).2
  · simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times, Cost.bits, Fintype.card_sum]
    omega

/-- Every term of a scheme is expanded again, in the rounds `R'` and with mass `2 ^ (C K N)`. To bring the mass back to
1, we lower the weights in these rounds. If their prices are low, this adds only `δ` to the allowance. -/
theorem IsScheme.andThen {B B' R R' b} {b' : Budget} {γ γ' δ : ℝ} {K N C s : ℕ} (h : IsScheme S σ B γ R b K N)
    (hK : 1 ≤ K) (hKN : K ≤ N) (few : b.size N ≤ 2 ^ N) (low : Rounds.total R' ≤ δ / (C + 1))
    (room : b.size N * s + (b.size N + s + C * (N * N) + N) ≤ b'.size N)
    (next : ∀ o ∈ B, ∀ (ι : Type) (loc : ι → V) G, Net S loc (N • o.1) (b.cost K N) G →
      ExpandsInto R'.count G (2 ^ (C * (K * N)) * 1) s fun κ G' => κ.Bounded s ∧ ∃ o' ∈ B',
        Net S loc (N • o'.1) (b'.cost K N) G' ∧ (o'.2 - γ') * (K * N) ≤ (o.2 - γ - δ) * (K * N) + R'.excess κ) :
    IsScheme S σ B' γ' (R.append R') b' K N := by
  intro W _ ends e
  refine ((h W ends e).bind (c' := s) few ?_).mono le_rfl (by omega) fun _ _ => id
  rintro κ G ⟨hκ, o, ho, net, excess⟩
  refine .shift (C * (K * N)) ((next o ho _ _ G net).mono le_rfl le_rfl ?_)
  rintro κ' G' ⟨hκ', o', ho', net', excess'⟩
  refine ⟨(hκ.mono (by omega)).append ?_, o', ho', net', ?_⟩
  · have lowered (x : ℕ) : (only .weight (-x)).Bounded x := bounded_only (by rw [abs_neg, Nat.abs_cast])
    have : C * (K * N) ≤ C * (N * N) := by gcongr
    exact ((hκ'.add (lowered _)).add (lowered _)).mono (by omega)
  · have hN : (N : ℝ) ≤ K * N := mod_cast Nat.le_mul_of_pos_left _ hK
    have price := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 low) (by positivity : (0 : ℝ) ≤ K * N)
    simp only [Rounds.append_excess, Rounds.excess_add, Rounds.excess_only_weight]
    push_cast
    linarith only [excess, excess', price, mul_le_mul_of_nonneg_left hN R'.total_nonneg]

/-- After the outcome `β + τ`, go on with a reduction of `β`. After the other outcomes, wait. -/
theorem Achieves.step {B B' : Set (Load V × ℕ)} {f : ℕ} (h : Achieves σ (insert (β + τ, f) B)) (h' : Achieves β B')
    (hB : ∀ o ∈ B', (τ + o.1, f + o.2) ∈ B) : Achieves σ B := by
  classical
  obtain ⟨S₁, B₁, sub₁, h₁⟩ := h
  obtain ⟨S₂, B₂, sub₂, h₂⟩ := h'
  obtain ⟨S, sub, hS⟩ := exists_within (S₁ ∪ S₂) (β + τ)
  refine ⟨S, B₁.erase (β + τ, f) ∪ B₂.image fun o => (τ + o.1, f + o.2), fun o ho => ?_, fun γ hγ => ?_⟩
  · obtain ho | ho := mem_union.1 ho
    · exact (sub₁ o (mem_of_mem_erase ho)).resolve_left (ne_of_mem_erase ho)
    · obtain ⟨o, mem, rfl⟩ := mem_image.1 ho
      exact hB o (sub₂ o mem)
  obtain ⟨R₁, b₁, h₁⟩ := h₁ (γ / 3) (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, ∀ o ∈ B₁, o.1.card ≤ M := ⟨_, fun o ho => le_sup (f := fun o => o.1.card) ho⟩
  -- A term of the first scheme magnifies by at most `2 ^ (C K N)`.
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * M + #S * b₁.height := ⟨_, rfl⟩
  obtain ⟨_, _, h₂⟩ := h₂ (γ / 3) (by positivity)
  obtain ⟨R₂, b₂, low, h₂⟩ := exists_low_price h₂ (δ := γ / 3 / (C + 1)) (by positivity)
  have := b₁.size_le; have := b₂.size_le; have := b₁.degree_le; have := b₂.degree_le
  refine ⟨R₁.append R₂, ⟨b₁.height + b₂.height + 3 * M + 1,
    fun N => b₁.size N * (b₂.size N + 1) + (b₁.size N + b₂.size N + 6 * (N * M) + C * (N * N) + N + 2),
    fun N => b₁.degree N + b₂.degree N + 3 * (N * M) + 1, by fun_prop, by fun_prop⟩, ?_⟩
  filter_upwards [h₁, h₂, wide_one_le, wide_le .id, b₁.wide_size_le]
  rintro ⟨K, N⟩ h₁ h₂ hK hKN few
  dsimp only at h₁ h₂ hK hKN few ⊢
  refine (h₁.mono (subset_union_left.trans sub)).andThen (s := b₂.size N + 1) hK hKN few low (by dsimp only; omega)
    fun o ho ι loc G net => ?_
  have hN : N ≤ K * N := Nat.le_mul_of_pos_left _ hK
  have wires : N * o.1.card ≤ N * M := Nat.mul_le_mul_left _ (hM o ho)
  have wires' : N * M ≤ M * (K * N) := by rw [mul_comm]; gcongr
  have height : C * (K * N) = 2 * (M * (K * N)) + #S * (b₁.height * (K * N)) := by rw [hC]; ring
  obtain rfl | ne := eq_or_ne o (β + τ, f)
  · simp only [nsmul_add, Multiset.card_add, mul_add] at net wires
    refine ((h₂.mono (subset_union_right.trans sub)).substitute net (nsmul_add β τ N ▸ hS.nsmul N)
      (by simp only [Multiset.card_nsmul, Budget.cost]; omega)).mono le_rfl (Nat.le_succ _) ?_
    rintro κ G ⟨hκ, o, ho, net, excess⟩
    refine ⟨hκ.mono (Nat.le_succ _), _, mem_union_right _ (mem_image_of_mem _ ho),
      net.mono subset_rfl (nsmul_add ..).ge ?_, by push_cast; linarith only [excess]⟩
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Budget.cost, Cost.bits,
      Multiset.card_nsmul, add_mul, mul_assoc]
    omega
  · refine net.expandsInto_self (by simp only [Multiset.card_nsmul, Budget.cost]; omega) le_add_self
      ⟨bounded_zero, o, mem_union_left _ (mem_erase.2 ⟨ne, ho⟩), net.mono subset_rfl le_rfl ?_, ?_⟩
    · simp only [Cost.le_def, Budget.cost, add_mul]
      omega
    · rw [Rounds.excess_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (by linarith only [hγ]) (by positivity)

/-- **Composition.** Failures add up. -/
theorem Achieves.trans {B B' : Set (Load V × ℕ)} (h : Achieves σ B)
    (h' : ∀ o ∈ B, Achieves o.1 {o' | (o'.1, o.2 + o'.2) ∈ B'}) : Achieves σ B' := by
  obtain ⟨S, B₀, sub, h⟩ := h
  replace h : Achieves σ {o | o ∈ B₀ ∨ o ∈ B'} := ⟨S, B₀, fun _ => .inl, h⟩
  induction B₀ using Finset.cons_induction with
  | empty => exact h.mono fun o ho => by simpa using ho
  | cons o B₀ _ ih =>
    refine ih (fun o ho => sub o (by simp [ho])) (.step (τ := 0) (f := o.2) (h.mono fun o' ho' => ?_)
      (h' o (sub o (by simp))) fun o' ho' => .inr (by simpa using ho'))
    simpa [or_assoc] using ho'

end ThresholdCircuits
