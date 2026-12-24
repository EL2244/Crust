import EKEM.FourCodes.Finish.Pairs
import EKEM.FourCodes.Experiment
import EKEM.FourCodes.Search

/-! # From the images of `r` positions to the whole mask (Section 12.3, Step 4)

We know where the mask sends the first `r` positions, but not their signs. Together with the fixed coordinates these
positions determine a codeword, even if one of them is left out. That gives first the `r` signs and then the mask. -/

noncomputable section
namespace EKEM.Finish
open Complexity Finset Problem Search
set_option synthInstance.maxSize 2048

/-- The length of the codes of an instance. -/
abbrev N : ℕ := n + 1 + ℓ

theorem N_eq : N = 15922 := by rw [N, n_eq, ℓ_def]

/-- The coordinates whose images we know: the first `r` positions, and the fixed coordinates. -/
def Known (t : Fin N) : Prop := t.val < r ∨ n + 1 ≤ t.val

/-- What we use of a random code. -/
structure Generic (Y : Code N) : Prop where
  /-- All the known coordinates but one determine a codeword. -/
  determined : ∀ i, ∀ c ∈ Y, (∀ t, Known t ∧ t ≠ i → c t = 0) → c = 0
  /-- The first `r` entries of a codeword, and any two others, can be anything. -/
  free : ∀ (i j : Fin N) (y : Fin N → F), ∃ c ∈ Y, ∀ t : Fin N, t = i ∨ t = j ∨ t.val < r → c t = y t

theorem pr_not_generic : (randomCode N k).pr (¬ Generic ·) ≤ 0.001 := by
  have := N_eq; have := k_def; have := r_def; have := n_eq
  have between (a b : ℕ) : #{t : Fin N | a ≤ t.val ∧ t.val < b} ≤ b - a :=
    (card_le_card_of_injOn Fin.val (t := Ico a b) (fun t => by simp) Fin.val_injective.injOn).trans (by simp)
  have primal := Law.pr_exists_le_card_mul_const _ fun i : Fin N =>
    (pr_supported (k := k) (s := 7) (by omega) (by omega)
      (insert i ({t | r ≤ t.val ∧ t.val < n + 1} : Finset (Fin N)))).1 (by grw [card_insert_le, between]; omega)
  have dual := Law.pr_exists_le_card_mul_const _ fun p : Fin N × Fin N =>
    (pr_supported (k := k) (s := 20) (by omega) (by omega)
      (insert p.1 (insert p.2 ({t | 0 ≤ t.val ∧ t.val < r} : Finset (Fin N))))).2
      (by grw [card_insert_le, card_insert_le, between]; omega)
  refine le_trans (Law.pr_le_add _ fun Y bad => ?_) ((add_le_add primal dual).trans
    (by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num [N_eq]))
  by_contra! good
  refine bad ⟨fun i c hc zero => good.1 i c hc fun t ht => zero t ?_, fun i j y => ?_⟩
  · simp only [mem_insert, mem_filter, mem_univ, true_and, not_or] at ht
    exact ⟨by unfold Known; omega, ht.1⟩
  · simpa using free_of_dual (good.2 (i, j)) y

/-- The sign of a known coordinate shows on the codewords that vanish at the other known positions. -/
def signed (Y Y' : Code N) (π : Fin N → Fin N) (i : Fin N) : Link N :=
  (π i, ¬ Holds (agreeing Y Y' (fun t => t.val < r ∧ t ≠ i) (fun t => Known t ∧ t ≠ i) (π ·, False)) i (π i, False))

variable {Y : Code N} {μ : Mask (n + 1)} {π : Fin N → Fin N}

theorem signed_eq (hY : Generic Y) (hπ : ∀ t, Known t → π t = (links μ ℓ t).1) {i : Fin N} (hi : Known i) :
    signed Y (image μ.applyFirst Y) π i = links μ ℓ i := by
  have unsigned {p : WordPair N} {t} (ht : Known t) (zero : t.val < r → p.1 t = 0) :
      equation t (π t, False) p = 0 ↔ equation t (links μ ℓ t) p = 0 := by
    rw [hπ t ht]
    rcases ht with lt | ge
    · simp [equation_eq_zero, zero lt]
    · rw [links_fixed μ ge]
  refine Prod.ext (hπ i hi) (propext (not_iff_comm.1 ⟨fun plus p ⟨first, second, agree⟩ => ?_, fun holds => ?_⟩))
  · have := true_of_determined (hY.determined i) first second fun t ht =>
      (unsigned ht.1 fun lt => (agree t).1 ⟨lt, ht.2⟩).1 ((agree t).2 ht)
    rw [hπ i hi, ← eq_false plus, ← Prod.mk.eta (p := p), this]
    exact equation_links μ _ i
  · refine of_eq_false (congrArg Prod.snd (holds.eq_links fun j => ?_)).symm
    obtain ⟨c, hc, unit⟩ := hY.free i j (Pi.single i 1)
    have zero (t : Fin N) (h : t.val < r ∧ t ≠ i) : c t = 0 := by simp [unit t (by simp [h.1]), h.2]
    exact ⟨c, ⟨hc, mem_image_self hc, fun t => ⟨zero t, fun ht =>
      (unsigned ht.1 fun lt => zero t ⟨lt, ht.2⟩).2 (equation_links μ c t)⟩⟩, by simp +contextual [unit]⟩

/-- The positions that the search works on. -/
def position : Fin (r + 1) → Fin (n + 1) := Fin.castLE (by rw [r_def, n_eq]; omega)

/-- The last step of the solver. It runs only once. -/
theorem exists_finish : ∃ finish : (Code N × Code N) × (Fin (r + 1) → Image) → Fin N → Link N,
    Straight finish (2 ^ 80) ∧ ∀ (Y) (μ : Mask (n + 1)) (found), Generic Y →
      (∀ i < .last r, (found i).1 = μ.perm (position i)) → finish ((Y, image μ.applyFirst Y), found) = links μ ℓ := by
  have hN : N ≤ 20000 := by rw [N_eq]; omega
  have : NeZero N := ⟨by rw [N_eq]; omega⟩
  obtain ⟨matcher, cost, finds⟩ := exists_matcher hN
  let place (t : Fin N) (g : Image) : Fin N := if t.val < r then g.1.castAdd ℓ else t
  let π (found : Fin (r + 1) → Image) (t : Fin N) := place t (found (Fin.ofNat _ t))
  refine ⟨fun x => matcher (agreeing x.1.1 x.1.2 (fun _ => False) Known (signed x.1.1 x.1.2 (π x.2))), ?_,
    fun Y μ found generic right => ?_⟩
  · have input := Straight.free fun p : (Code N × Code N) × (Fin (r + 1) → Image) => p
    have images := (input.then_free (·.1)).pair
      (Straight.vector fun t : Fin N => (input.then_free (·.2 (Fin.ofNat _ t))).small (place t)
        (by add_up using [len_fin_le (show n + 1 ≤ 2 ^ 15 by add_up)]))
    have signs := Straight.vector fun i : Fin N => (images.then_free (·.2 i)).pair ((straight_lookup hN).comp
      (((straight_holds hN i).comp (straight_agreeing hN (images.then_free fun x => ((x.1.1, x.1.2),
        fun t : Fin N => t.val < r ∧ t ≠ i, fun t => Known t ∧ t ≠ i, fun t => (x.2 t, False))))).pair
        (images.then_free fun x => (x.2 i, False)))).not
    exact (cost.comp (straight_agreeing hN ((input.pair signs).then_free fun x =>
      ((x.1.1.1, x.1.1.2), fun _ : Fin N => False, Known, x.2)))).mono
      (by add_up [N_eq, ℓ_def] using [len_fin_le (show N ≤ 2 ^ 15 by omega),
        len_fin_le (show n + 1 ≤ 2 ^ 15 by add_up)])
  have known (t) (ht : Known t) : π found t = (links μ ℓ t).1 := by
    have := r_def; have := n_eq
    rcases ht with lt | ge
    · have val : (Fin.ofNat (r + 1) t).val = t := Nat.mod_eq_of_lt (by omega)
      conv_rhs => rw [← show (position (Fin.ofNat _ t)).castAdd ℓ = t from Fin.ext val, links, Fin.append_left]
      exact (ite_eq_left lt).trans (congrArg _ (right _ (val.trans_lt lt)))
    · exact (ite_eq_right (by omega)).trans (congrArg Prod.fst (links_fixed μ ge)).symm
  exact finds.complete (fun _ => signed_eq generic known)
    (fun c hc zero => generic.determined 0 c hc fun t ht => zero t ht.1)
    fun i j => (generic.free i j (Pi.single i 1)).imp fun c h => ⟨h.1, by simp +contextual [h.2]⟩

end EKEM.Finish
