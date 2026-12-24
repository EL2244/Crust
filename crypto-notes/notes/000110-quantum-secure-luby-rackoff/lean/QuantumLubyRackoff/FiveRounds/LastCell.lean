import QuantumLubyRackoff.FiveRounds.Interference
import QuantumLubyRackoff.FiveRounds.OldEntry
import QuantumLubyRackoff.FiveRounds.Risk

/-! # A query that the database answers: the last cell (Lemma 11.5)

The other cells determine everything about the encryption except d. So the uniform component of D₄(c) is the sum of the
amplitudes of the answers with the same c, which `Interference.lean` bounds. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Function Shared.Quantum

/-- To compare two sums, divide each term `g b` into equal shares, one for each element of `T b`. -/
theorem sum_le_of_shares {α β : Type} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (T : β → Finset α)
    (nonneg : ∀ b, 0 ≤ g b) (h : ∀ a ∈ s, f a ≠ 0 → ∃ b ∈ t, a ∈ T b ∧ f a ≤ g b / #(T b)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  have share (b : β) : 0 ≤ g b / #(T b) := div_nonneg (nonneg b) (Nat.cast_nonneg _)
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, ∑ b ∈ t with a ∈ T b, g b / #(T b) := sum_le_sum fun a ha => by
        by_cases zero : f a = 0
        · exact zero.trans_le (sum_nonneg fun b _ => share b)
        · obtain ⟨b, hb, mem, le⟩ := h a ha zero
          exact le.trans (single_le_sum (fun b _ => share b) (mem_filter.2 ⟨hb, mem⟩))
    _ = ∑ b ∈ t, ∑ a ∈ s with a ∈ T b, g b / #(T b) := by simp only [sum_filter]; exact sum_comm
    _ ≤ _ := sum_le_sum fun b _ => by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_div_right_comm]
        exact mul_le_of_le_one_left (nonneg b)
          (div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card fun a ha => (mem_filter.1 ha).2)) (Nat.cast_nonneg _))

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Key G} {keys : Law (Key G)} {s : Bool} {x : G × G} {t : ℕ}
  {I : Finset (Entry G)} {b : Entry G → G} {D : Triple G} {e : Entry G} {φ : Ket (Finset (Entry G))}
local notation "N" => Fintype.card G

/-- Changing the value of D₄(c) changes the answer to another one with the same c. -/
theorem IsTriple.change_answer {e' : Entry G} (h : IsTriple k I b D) (he : e ∈ I) (query : pick s e' = pick s e)
    (same : word k (!s) e' = word k (!s) e) :
    e' ∉ I.erase e ∧ IsTriple k (insert e' (I.erase e)) (update b e' (b e))
      (update D (side !s, word k (!s) e) (some (half (!s) e' + b e))) := by
  have words (s' : Bool) : word k s' e' = word k s' e := by
    rcases Bool.eq_or_eq_not s' s with rfl | rfl
    exacts [congrArg (mix k s') query, same]
  have new : e' ∉ I.erase e := fun mem => ne_of_mem_erase mem (h.rigid.injOn s (mem_of_mem_erase mem) he (words s))
  have rigid : IsRigid k (insert e' (I.erase e)) := by
    refine Rigid.of_perm h.rigid (Equiv.swap e' e) (Equiv.apply_swap_eq_self (words _)) (Equiv.apply_swap_eq_self (words _))
      ((forall_mem_insert ..).2 ⟨by simpa using he, fun i hi => ?_⟩)
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi new) (ne_of_mem_erase hi)]
    exact mem_of_mem_erase hi
  have inputs : input k e' (b e) = input k e (b e) := funext fun i => by cases i <;> simp only [input, words]
  have outputs : (fun i => some (output k e' (b e) i)) =
      update (fun i => some (output k e (b e) i)) (side !s) (some (half (!s) e' + b e)) := by
    funext i
    rcases i with s' | _
    · rcases Bool.eq_or_eq_not s' s with rfl | rfl <;> simp [output, half, query]
    · simp [output, words]
  have changed := (h.erase he).insert (β := b e) new rigid (ite_eq_left rfl)
  rw [record, inputs, overwrite_overwrite, outputs, ← update_overwrite, overwrite_eq_self (h.apply he)] at changed
  exact ⟨new, changed⟩

variable [Fintype G] [Module (ZMod 2) G]

/-- The entry that answers the query `(s, x)` by the ciphertext y(c, d). -/
def answerWith (k : Key G) (s : Bool) (x : G × G) (c d : G) : Entry G := (ideal G).entry (s, x) (mix k (!s) (c, d), d)

/-- The triples of `J` with one more encryption, of `x` and with the word `c`, whose entry for f₄ has been erased. -/
def erased (k : Key G) (s : Bool) (x : G × G) (J : Finset (Entry G)) (c : G) : Finset (Triple G) :=
  (triples k (insert (answerWith k s x c 0) J)).image (update · (side !s, c) none)

/-- Summing over the values of D₄(c) adds up the amplitudes of the answers with this c. -/
theorem IsTriple.sum_last_cell (h : IsTriple k I b D) (he : e ∈ I) (hx : pick s e = x) (φ : Ket (Finset (Entry G))) :
    update D (side !s, word k (!s) e) none ∈ erased k s x (I.erase e) (word k (!s) e) ∧
      ‖∑ v, (Ψ k *ᵥ φ) (update D (side !s, word k (!s) e) (some v))‖ ^ 2 ≤
        ‖∑ y with mix k (!s) y = word k (!s) e, φ (insert ((ideal G).entry (s, x) y) (I.erase e))‖ ^ 2 /
          #(erased k s x (I.erase e) (word k (!s) e)) := by
  have changed (d : G) := h.change_answer (s := s) (e' := answerWith k s x (word k (!s) e) d) he
    (by rw [answerWith, pick_entry, hx]) (by rw [answerWith, word, pick_not_entry, mix_mix])
  generalize word k (!s) e = c at changed ⊢
  have size (d : G) : #(insert (answerWith k s x c d) (I.erase e)) = #I := by
    rw [card_insert_of_notMem (changed d).1, card_erase_add_one he]
  have mem : update D (side !s, c) none ∈ erased k s x (I.erase e) c :=
    mem_image.2 ⟨_, mem_triples.2 ⟨_, (changed 0).2⟩, update_idem ..⟩
  have total : ∑ v, (Ψ k *ᵥ φ) (update D (side !s, c) (some v)) =
      (∑ y with mix k (!s) y = c, φ (insert ((ideal G).entry (s, x) y) (I.erase e))) / (√((N).descFactorial #I) : ℝ) := by
    rw [sum_div]
    refine sum_nbij' (fun v => (mix k (!s) (c, v + b e), v + b e)) (·.2 + b e) (by simp) (by simp) (by simp)
      (fun y hy => by simp [← (mem_filter.1 hy).2, mix]) fun v _ => ?_
    have value := (changed (v + b e)).2.Ψ_apply φ
    rwa [size, answerWith, half, pick_not_entry, cancel_xor_right] at value
  refine ⟨mem, ?_⟩
  rw [total, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), ← size 0,
    ← card_triples (changed 0).2.rigid]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.2 (card_pos.2 ⟨_, mem⟩)) (Nat.cast_le.2 card_image_le)

open Classical in
theorem disturbance₄ (defined : ∀ I, φ I ≠ 0 → (ideal G).Defined (s, x) I) (k : Key G) :
    normSq ((cell₄ s (mix k s x) x.2).compress *ᵥ Ψ k *ᵥ φ - Ψ k *ᵥ φ) ≤
      2 / N * ∑ J with ¬(ideal G).Defined (s, x) J, merged (mix k !s) fun y => φ (insert ((ideal G).entry (s, x) y) J) := by
  have filled : (cell₄ s (mix k s x) x.2).Filled (Ψ k *ᵥ φ) := filled_of_finds defined (side !s) fun h => h.find₄
  rw [filled.disturbance_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold merged
  rw [sum_sigma', ← sum_product']
  -- The term of `J` and `c` is shared among the choices of the hidden words.
  refine sum_le_of_shares (fun p => Finset.sigma {(side !s, p.2)} fun _ => erased k s x p.1 p.2) (fun _ => sq_nonneg _) ?_
  rintro ⟨cell, D⟩ mem ne
  simp only [mem_sigma, mem_filter, mem_univ, true_and] at mem ne
  obtain ⟨v₀, -, hv₀⟩ := exists_ne_zero_of_sum_ne_zero (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero ne))
  obtain ⟨I, b, e, triple, he, hx⟩ := exists_entry defined hv₀
  obtain rfl : (side !s, word k (!s) e) = cell :=
    Option.some.inj ((triple.find₄ he hx).symm.trans (Address.stable _ _ mem.1))
  have new : ¬(ideal G).Defined (s, x) (I.erase e) := fun ⟨y, hy⟩ =>
    ne_of_mem_erase hy (triple.rigid.injOn s (mem_of_mem_erase hy) he (by rw [word, word, pick_entry, hx]))
  have bound := triple.sum_last_cell he hx φ
  simp only [update_idem] at bound
  rw [← mem.2, update_eq_self] at bound
  refine ⟨(I.erase e, word k (!s) e), ?_⟩
  simp only [mem_product, mem_filter, mem_univ, true_and, and_true, mem_sigma, mem_singleton, card_sigma, sum_singleton]
  exact ⟨new, bound⟩

/-- **Lemma 11.5.** -/
theorem old_entry (universal : Universal keys) (present : Present (ideal G) (s, x) t φ) :
    (rms keys fun k => decompress k s x *ᵥ Ψ k *ᵥ proj (Good k) *ᵥ φ - Ψ k *ᵥ proj (Good k) *ᵥ φ) ≤
      1.415 * (2 * √(1 / N) + √(t / N)) * ‖φ‖₂ := by
  classical
  -- Ψ itself removes the databases that are not rigid, and acyclicity does not depend on the key.
  have keyless (k : Key G) : Ψ k *ᵥ proj (Good k) *ᵥ φ = Ψ k *ᵥ proj IsForest *ᵥ φ := by
    refine funext fun D => sum_congr rfl fun I _ => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
    obtain ⟨b, triple⟩ := mem_triples.1 (mem_of_spread_ne_zero ne)
    simp [proj_mulVec, Good, triple.rigid]
  have defined (I) (ne : (proj IsForest *ᵥ φ) I ≠ 0) := present.defined (of_proj_mulVec_ne_zero ne).2
  have smaller := mul_le_mul_of_nonneg_left (norm₂_le_norm₂.1 (norm₂_proj_mulVec_le IsForest φ))
    (by positivity : (0 : ℝ) ≤ 2 * (1 / N))
  have second := rms_le_mul_sqrt 1.415 (keys.ex_le_const fun k => (disturbance₂ defined k).trans smaller)
  have third := rms_le_mul_sqrt 1.415 (keys.ex_le_const fun k => (disturbance₃ defined k).trans smaller)
  have fourth := rms_le_mul_sqrt (C := 2) (u := t / N) (φ := φ) 1.415 <| (keys.ex_mono (disturbance₄ defined)).trans <| by
    rw [Law.ex_const_mul, Law.ex_sum]
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ t * normSq φ) (by positivity)).trans_eq (by ring)
    refine (sum_le_sum fun J hJ => present.ex_merged_le universal (mem_filter.1 hJ).2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_normSq_answers_le φ) t.cast_nonneg
  simp only [keyless]
  exact (rms_le_add_add fun k => norm_decompressInner_sub_le _ _ _ _ _).trans
    ((add_le_add (add_le_add second third) fourth).trans_eq (by ring))

end QuantumLubyRackoff.Five
