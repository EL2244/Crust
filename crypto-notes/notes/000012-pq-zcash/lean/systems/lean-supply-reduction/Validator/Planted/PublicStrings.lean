import Validator.Planted.ClaimBites
import Validator.Planted.ExampleChains
/-! On small chains (era 0, anchors 0 or 1, two leaves, five names) the public strings lie in an explicit list. -/
namespace ByteValidator.PlantedCases
attribute [local irreducible] H two frame
def pads (t : ℕ) (z : Str) : ℕ → Str
  | 0 => z
  | d + 1 => H (two t (d + 1) (pads t z d) (pads t z d))
theorem tn_pad {t lf z} (h : ∀ p, 2 ≤ p → lf p = z) : ∀ d p, 2 ≤ p * 2 ^ d → tn t lf d p = pads t z d
  | 0, p, l => h p (by omega)
  | d + 1, p, l => by
    rw [pow_succ] at l
    rw [tn, pads, tn_pad h d _ (by nlinarith), tn_pad h d _ (by nlinarith [Nat.two_pow_pos d])]
theorem mem_nodes {t lf z} (h : ∀ p, 2 ≤ p → lf p = z) (d p) : ∀ n e, e ≤ d → d < e + n →
    two t (d + 1) (tn t lf d (2 * p)) (tn t lf d (2 * p + 1)) ∈ nodes t n e (tn t lf e 0) (tn t lf e 1) (pads t z e)
  | 0, _, _, _ => by omega
  | n + 1, e, a, b => by
    rcases a.eq_or_lt with rfl | a
    · rcases p with _ | p
      · exact .head _
      · have := Nat.two_pow_pos e
        rw [tn_pad h e (2 * (p + 1)) (by nlinarith), tn_pad h e (2 * (p + 1) + 1) (by nlinarith)]; exact .tail _ (.head _)
    · have := mem_nodes (t := t) h d p n (e + 1) a (by omega)
      rw [tn_pad h (e + 1) 1 (by have := Nat.two_pow_pos e; rw [pow_succ]; omega)] at this
      exact .tail _ (.tail _ this)
variable {c : Cfg} {ch : Chain} {cl : List Note}
theorem file_nil (h : Small c ch) {f} (n : f ≠ 0) : ch.file c f = [] := by
  rw [Chain.file, List.filter_eq_nil_iff.mpr fun x m => by simp [(h.1 x m).1, n.symm]]; rfl
theorem flc_f (h : Small c ch) (f) : ∃ e ∈ [0, 1], ch.flc c f = ch.flc c e := by
  by_cases n : f = 0
  · exact ⟨0, .head _, n ▸ rfl⟩
  · exact ⟨1, by simp, funext fun j => by simp only [Chain.flc, Chain.key, file_nil h n, file_nil h one_ne_zero]⟩
theorem flc_j (h : Small c ch) (f j) (l : 2 ≤ j) : ch.flc c f j = ch.flc c f 2 := by
  have k : ∀ i, 6 ≤ i → ch.key c f i = le 32 (2 ^ 256 - 1) := fun i l => by
    have : (ch.file c f).length ≤ 5 := by
      by_cases n : f = 0
      · exact n ▸ h.2.2
      · simp [file_nil h n]
    rw [Chain.key, List.getD_eq_default _ _ (by simp; omega)]
  rw [Chain.flc, Chain.flc, k _ (by omega), k _ (by omega), k _ (by omega), k _ (by omega), k (3 * 2) (by omega), k (3 * 2 + 1) (by omega),
    k (3 * 2 + 2) (by omega), k (3 * 2 + 3) (by omega)]
theorem pub_mem (h : Small c ch) {s} (p : ch.Pub c cl s) : s ∈ pubs c ch cl := by
  simp only [pubs, List.mem_append, List.mem_flatMap]
  cases p with
  | @tree x d p m l =>
    refine .inl ⟨x, m, mem_nodes (lf := ch.leaf c x.l) (z := zero 64) (fun p g => ?_) d p 40 0 d.zero_le (by omega)⟩
    have := (h.1 x m).2
    have := h.2.1
    unfold Chain.leaf
    by_cases n : p / 2 ^ 15 < x.l
    · rw [show p / 2 ^ 15 = 0 by omega, List.getElem?_eq_none (by omega)]; rfl
    · simp only [n, decide_false]; cases (ch.born c (p / 2 ^ 15))[p % 2 ^ 15]? <;> rfl
  | @fl f j =>
    obtain ⟨e, m, q⟩ := flc_f h f
    refine .inr (.inl ⟨e, m, .inl ?_⟩)
    rw [q]
    rcases j with _ | _ | j
    · exact .head _
    · exact .tail _ (.head _)
    · rw [flc_j h e (j + 1 + 1) (by omega)]; exact .tail _ (.tail _ (.head _))
  | @fn f d p l =>
    obtain ⟨e, m, q⟩ := flc_f h f
    rw [q]
    exact .inr (.inl ⟨e, m, .inr (mem_nodes (lf := H ∘ ch.flc c e) (fun p g => congrArg H (flc_j h e p g)) d p 19 0 d.zero_le (by omega))⟩)
  | mint m i => exact .inr (.inr (.inl ⟨_, m, i⟩))
  | @form x g _ m l i => exact .inr (.inr (.inr (.inl ⟨x, m, g, List.mem_range.mpr (by omega), i⟩)))
  | @note o f _ m l i =>
    refine .inr (.inr (.inr (.inr ⟨o, m, ?_⟩)))
    have : s ∈ [o.nkc c, o.pkc c, o.owc c, o.call c] ++ [o.yc c f, two 12 0 (H (o.yc c f)) []] := i
    exact (List.mem_append.mp this).imp_right fun i => ⟨f, List.mem_range.mpr l, i⟩
theorem no_pair (h : Small c ch) (n : Clean (pubs c ch cl)) : ¬ Pair nmf (ch.Pub c cl) := fun ⟨_, _, a, b, d, e⟩ =>
  d (List.inj_on_of_nodup_map n (List.mem_eraseDups.mpr (pub_mem h a)) (List.mem_eraseDups.mpr (pub_mem h b)) (congrArg val e))
end ByteValidator.PlantedCases
