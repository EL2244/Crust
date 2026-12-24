import QuantumLubyRackoff.FiveRounds.Map

/-! # A query that the database answers: the first two cells (Lemma 11.5)

Decompression in the ideal world does nothing to ψ₁, so we have to show that the real world hardly disturbs Ψ ψ₁. A filled
cell is disturbed only as far as it is in uniform superposition. That is not far for D₂(a) and D₃(b), because the other cells
determine their values. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Function Shared.Quantum
variable {G : Type} [DecidableEq G] {D : Triple G}

theorem domain_update [Fintype G] (c : InnerRound × G) (v v' : G) (i : InnerRound) :
    domain (update D c (some v')) i = domain (update D c (some v)) i := by
  ext w
  by_cases here : (i, w) = c <;> simp [domain, here]

variable [AddCommGroup G] {k : Key G} {s : Bool} {x : G × G} {I : Finset (Entry G)} {b : Entry G → G} {e : Entry G}
  {φ : Ket (Finset (Entry G))}
local notation "N" => Fintype.card G

theorem IsTriple.apply_query (h : IsTriple k I b D) (he : e ∈ I) (hx : pick s e = x) :
    D (side s, mix k s x) = some (x.2 + b e) := hx ▸ h.apply_side he s

theorem IsTriple.find₃ [Module (ZMod 2) G] (h : IsTriple k I b D) (he : e ∈ I) (hx : pick s e = x) :
    (cell₃ s (mix k s x) x.2).find D = some (middle, b e) := by simp [cell₃, h.apply_query he hx]

theorem IsTriple.find₄ [Module (ZMod 2) G] (h : IsTriple k I b D) (he : e ∈ I) (hx : pick s e = x) :
    (cell₄ s (mix k s x) x.2).find D = some (side !s, word k (!s) e) := by
  rw [← word_add_output k s e (b e)]
  simp [cell₄, h.apply_query he hx, h.apply_middle he, word, hx]

variable [Fintype G] (defined : ∀ I, φ I ≠ 0 → (ideal G).Defined (s, x) I)
include defined

/-- Every triple of Ψ ψ₁ contains an encryption of `x`. -/
theorem exists_entry (ne : (Ψ k *ᵥ φ) D ≠ 0) : ∃ I b e, IsTriple k I b D ∧ e ∈ I ∧ pick s e = x := by
  obtain ⟨I, b, triple, hI⟩ := exists_isTriple ne
  obtain ⟨y, he⟩ := defined I hI
  exact ⟨I, b, _, triple, he, pick_entry s x y⟩

theorem filled_of_finds {α : Address (InnerRound × G) (Option G)} (i : InnerRound)
    (finds : ∀ {I b D e}, IsTriple k I b D → e ∈ I → pick s e = x → α.find D = some (i, input k e (b e) i)) :
    α.Filled (Ψ k *ᵥ φ) := fun D c found empty => by
  by_contra ne
  obtain ⟨I, b, e, triple, he, hx⟩ := exists_entry defined ne
  rw [← Option.some.inj ((finds triple he hx).symm.trans found), triple.apply he] at empty
  exact Option.some_ne_none _ empty

/-- By Lemma 11.2 the other cells determine the hidden word b that goes with a, and so the value r + b of D₂(a). -/
theorem disturbance₂ (k : Key G) :
    normSq ((cell₂ s (mix k s x)).compress *ᵥ Ψ k *ᵥ φ - Ψ k *ᵥ φ) ≤ 2 * (1 / N) * normSq φ := by
  have filled : (cell₂ s (mix k s x)).Filled (Ψ k *ᵥ φ) :=
    filled_of_finds defined (side s) fun _ _ hx => by simp [input, word, hx]
  refine (filled.disturbance_le (k := 1) fun D c found _ => card_le_one.2 fun v hv v' hv' => ?_).trans ?_
  · obtain rfl : (side s, mix k s x) = c := Option.some.inj found
    obtain ⟨I, b, e, triple, he, hx⟩ := exists_entry defined (mem_filter.1 hv).2
    obtain ⟨I', b', e', triple', he', hx'⟩ := exists_entry defined (mem_filter.1 hv').2
    obtain ⟨e'', he'', hidden, words⟩ := triple.same_words triple' (fun _ => domain_update ..) (by simp) he
    obtain rfl : e'' = e' := triple'.rigid.injOn s he'' he' (by rw [words, word, word, hx, hx'])
    have value : v = x.2 + b e := by simpa using triple.apply_query he hx
    simpa [value, hidden] using (triple'.apply_query he' hx').symm
  · rw [Nat.cast_one, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (norm₂_le_norm₂.1 (norm₂_Ψ_le k φ)) (by positivity)

/-- The other cells determine the XOR of all values of D₃, and so the value of D₃(b). -/
theorem disturbance₃ [Module (ZMod 2) G] (k : Key G) :
    normSq ((cell₃ s (mix k s x) x.2).compress *ᵥ Ψ k *ᵥ φ - Ψ k *ᵥ φ) ≤ 2 * (1 / N) * normSq φ := by
  have filled : (cell₃ s (mix k s x) x.2).Filled (Ψ k *ᵥ φ) := filled_of_finds defined middle fun h => h.find₃
  refine (filled.disturbance_le (k := 1) fun D c found _ => card_le_one.2 fun v hv v' hv' => ?_).trans ?_
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 found
    obtain ⟨I, b, triple, -⟩ := exists_isTriple (mem_filter.1 hv).2
    obtain ⟨I', b', triple', -⟩ := exists_isTriple (mem_filter.1 hv').2
    have sums := triple'.sum_middle
    rw [domain_update _ v v', domain_update _ v v', ← triple.sum_middle, eq_comm, ← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_single_of_mem (x.2 + u) (mem_univ _) fun w _ ne => by simp [ne]] at sums
    simpa [sub_eq_zero] using sums
  · rw [Nat.cast_one, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (norm₂_le_norm₂.1 (norm₂_Ψ_le k φ)) (by positivity)

end QuantumLubyRackoff.Five
