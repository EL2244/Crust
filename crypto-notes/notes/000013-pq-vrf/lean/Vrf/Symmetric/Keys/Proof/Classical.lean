import Vrf.Symmetric.Keys.Proof.Grid
import Vrf.Symmetric.Keys.Proof.PlantInst
/-! # The classical bounds of section 4 -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Ideal Finset
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {Ω κ X C Z : Type} [AddCommGroup X] [Fintype κ] [Fintype X]

omit [AddCommGroup X] in
theorem rest_eq {d : ℕ} (h : d < Fintype.card X) : rest X d = .ofReal (1 / (Fintype.card X - d)) := by
  rw [rest, one_div, ← Nat.cast_sub h.le, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (by omega)), ENNReal.ofReal_natCast]
theorem sum_ids (h : ℕ) : ∑ i ∈ range h, (i : ℝ≥0∞) = .ofReal (h * (h - 1) / 2) := by
  have : (∑ i ∈ range h, (i : ℝ)) = h * (h - 1) / 2 := by
    induction h with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [← this, ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]; simp
theorem pairs_nonneg (h : ℕ) : (0 : ℝ) ≤ h * (h - 1) / 2 := by
  rcases h with _ | h
  · simp
  · push_cast; ring_nf; positivity
theorem HardClassical.mono {U : Type} {V : Z → Type} {μ : PMF U} {t : U → Table V} {τ : PMF Ω} {amb : U → Ω → C → Prop} {C' : Type}
    {amb' : U → Ω → C' → Prop} {H H' b b'} (x : HardClassical μ t τ amb H b) (f : Ω → C' → C) (hf : ∀ u w c, amb' u w c → amb u w (f w c))
    (hH : H' ≤ H) (hb : ∀ h : ℕ, h < H' → b h ≤ b' h) : HardClassical μ t τ amb' H' b' := fun Z' α V' tab name p h l c =>
  le_trans (ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun _ _ => mean_ind_mono _ fun _ _ => hf _ _ _))
    ((x Z' α V' tab (fun w y => f w (name w y)) p h (l.trans_le hH) c).trans (hb h l))
theorem grid_classical (τ : PMF Ω) (G : Ω → Grid κ X) {N : ℕ} (hN : ∀ w, Fintype.card (G w).K = N)
    (amb : (κ → Equiv.Perm X) → Ω → C → Prop) (into : ∀ w c, ∃ c', ∀ E, amb E w c → (G w).amb E c') (s : Ω → ℝ≥0∞)
    (hs : ∀ w u, ((G w).users u).card ≤ s w) {μ : ℝ} (h0 : 0 ≤ μ) (avg : mean τ s ≤ .ofReal μ) :
    HardClassical (ciphers κ X) cipher τ amb (Fintype.card X - 1) fun h =>
      (μ * (h * (h - 1) / 2) + h ^ 2 / 4 + N) / (Fintype.card X - h - 1) ^ 2 := by
  refine classical_of side cipher cipher_side τ amb _ _ (fun w => (G w).Clean)
    (fun h w t => t * (s w * (rest X (h + 1) * rest X (h + 1)))) (fun h => ((N + h ^ 2 / 4 : ℕ) : ℝ≥0∞) * (rest X (h + 1) * rest X (h + 1)))
    (fun w E ⟨_, _, _, _, _, _, ⟨_, h⟩, _⟩ => nomatch h) (fun h w T z v l => (G w).step v z (hs w) (by omega))
    (fun h w T c v l => ?_) fun h l => ?_
  · obtain ⟨c', hc⟩ := into w c
    exact (mean_ind_mono _ fun E _ x => ⟨x.1, hc E x.2⟩).trans (hN w ▸ (G w).last v c' l)
  · have p := pairs_nonneg h
    refine ⟨by positivity, ?_⟩
    simp only [← sum_mul, mean_add_const, mean_mul, mean_mul_const, sum_ids]
    have q : ((N + h ^ 2 / 4 : ℕ) : ℝ≥0∞) ≤ .ofReal (h ^ 2 / 4 + N) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_add, add_comm]
      exact ENNReal.ofReal_le_ofReal (add_le_add (Nat.cast_div_le.trans_eq (by push_cast; rfl)) le_rfl)
    refine (add_le_add (mul_le_mul_right (mul_le_mul_left avg _) _) (mul_le_mul_left q _)).trans (le_of_eq ?_)
    have r : (0 : ℝ) ≤ 1 / (Fintype.card X - (h + 1 : ℕ)) := by
      rw [← Nat.cast_sub (by omega)]; positivity
    rw [rest_eq (by omega), ← ENNReal.ofReal_mul r, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul p,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; rw [sub_sub]
    generalize (Fintype.card X : ℝ) - (h + 1) = D
    ring

/-- Two entries that two keys of one call can read. -/
def Twin (M : Calls Ω κ X) (T : Entries κ X) : Prop :=
  ∃ e ∈ T, ∃ e' ∈ T, e.1 = e'.1 ∧ ∃ δ, δ ≠ 0 ∧ e.2.1 - e'.2.1 = M.inp δ ∧ e'.2.2 - e.2.2 = M.out δ
theorem one_classical (M : Calls Ω κ X) (τ : PMF Ω) (t : (κ → Equiv.Perm X) → Table fun _ : Z => X) (e : Z → κ × (X ⊕ X))
    (ht : ∀ E z, t E z = answer E (e z)) (one : Fintype.card M.I = 1) :
    HardClassical (ciphers κ X) t τ M.amb (Fintype.card X) fun h => (h * (h - 1) / 2 + Fintype.card M.K) / (Fintype.card X - h) := by
  refine classical_of e t ht τ M.amb _ _ (fun _ T _ => ¬ Twin M T) (fun h _ t => t * rest X h)
    (fun h => Fintype.card M.K * rest X h) (fun _ _ ⟨_, h, _⟩ => nomatch h) (fun h w T z v l => ?_) (fun h w T c v l => ?_) fun h l => ?_
  · by_cases hz : New T z
    swap
    · refine le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun E hE ⟨c, n⟩ => n fun ⟨x, hx, y, hy, r⟩ => ?_) zero_le
      have back {x} (h : x ∈ entry z (answer E z) :: T) : x ∈ T :=
        (List.mem_cons.1 h).elim (fun e => by rw [e]; exact listed (fits_of_mem v hE) hz) id
      exact c ⟨x, back hx, y, back hy, r⟩
    refine le_trans (mean_ind_mono _ (E' := fun E => ∃ x ∈ T.toFinset, ∃ δ, (entry z (answer E z)).2.1 - x.2.1 = M.inp δ ∧
      x.2.2 - (entry z (answer E z)).2.2 = M.out δ) fun E _ ⟨c, n⟩ => ?_)
      ((mean_union _ _ _ fun x _ => ?_).trans (mul_le_mul_left (Nat.cast_le.2 T.toFinset_card_le) _))
    · obtain ⟨x, hx, y, hy, k, δ, ne, a, b⟩ := not_not.1 n
      rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
      · exact (ne (M.inp_inj (by rw [← a, sub_self, map_zero]))).elim
      · exact ⟨y, List.mem_toFinset.2 hy, δ, a, b⟩
      · exact ⟨x, List.mem_toFinset.2 hx, -δ, by rw [map_neg, ← a, neg_sub], by rw [map_neg, ← b, neg_sub]⟩
      · exact (c ⟨x, hx, y, hy, k, δ, ne, a, b⟩).elim
    · by_cases some : ∃ E δ, (entry z (answer E z)).2.1 - x.2.1 = M.inp δ ∧ x.2.2 - (entry z (answer E z)).2.2 = M.out δ
      swap
      · exact le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun E _ h => some ⟨E, h⟩) zero_le
      obtain ⟨E₀, δ, a, b⟩ := some
      refine le_trans (mean_ind_mono _ ?_) ((post_then v hz (answer E₀ z) (fun _ => True) l.le
        fun _ => mean_ind_le_one _ _).trans_eq (mul_one _))
      intro E _ ⟨δ', a', b'⟩
      generalize answer E z = r at *; generalize answer E₀ z = r₀ at *
      rcases z with ⟨k, z | z⟩ <;> simp only [entry] at a b a' b'
      · obtain rfl := M.inp_inj (a.symm.trans a'); exact ⟨sub_right_injective (b'.trans b.symm), trivial⟩
      · obtain rfl := M.out_inj (b.symm.trans b'); exact ⟨sub_left_injective (a'.trans a.symm), trivial⟩
  · have i := Classical.arbitrary M.I
    let u (k : M.K) : κ × X := (M.a w c.1 i, M.inp k + M.b w c.1 i)
    refine le_trans (mean_ind_mono _ (E' := fun E => ∃ k ∈ univ, ¬ In T (u k) ∧ E (u k).1 (u k).2 = c.2 i - M.out k)
      fun E hE ⟨cl, _, k, k', ne, a, b⟩ => ?_) (mean_union _ _ _ fun k _ => ?_)
    · have a : E (u k).1 (u k).2 + M.out k = c.2 i := congrFun a i
      have b : E (u k').1 (u k').2 + M.out k' = c.2 i := congrFun b i
      by_contra n
      push Not at n
      obtain ⟨y, hy⟩ := not_not.1 fun x => n k (mem_univ _) x (eq_sub_of_add_eq a)
      obtain ⟨y', hy'⟩ := not_not.1 fun x => n k' (mem_univ _) x (eq_sub_of_add_eq b)
      have f : E _ _ = y := fits_of_mem v hE _ hy
      have f' : E _ _ = y' := fits_of_mem v hE _ hy'
      refine cl ⟨_, hy, _, hy', rfl, k - k', sub_ne_zero.2 ne, by simp [u], ?_⟩
      rw [f] at a; rw [f'] at b
      show y' - y = _
      rw [map_sub, sub_eq_sub_iff_add_eq_add, b, add_comm, a]
    · by_cases o : In T (u k)
      · simp [o]
      · exact (mean_ind_mono _ fun E _ x => x.2).trans (post_entry v o _ l)
  · have p := pairs_nonneg h
    have r : (0 : ℝ) ≤ Fintype.card X - h := sub_nonneg.2 (Nat.cast_le.2 l.le)
    refine ⟨by positivity, le_of_eq ?_⟩
    rw [mean_const, ← sum_mul, sum_ids, ← add_mul, rest_eq l, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add p (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_one_div]

@[reducible] def Calls.grid (M : Calls Ω κ X) (e : Bool ≃ M.I) (w : Ω) : Grid κ X where
  S := M.S
  K := M.K
  good s := (M.a w s).Injective
  cell s i k := (M.a w s (e i), M.inp k + M.b w s (e i))
  off := M.out
  apart s i k k' g x := by simpa using e.injective (g (congrArg Prod.fst x))
  inj s i k k' x := M.inp_inj (add_right_cancel (congrArg Prod.snd x))
  inj' _ _ _ _ _ x := M.out_inj x
theorem keyedClassical : KeyedClassical := fun Ω κ X _ _ _ M τ => ⟨one_classical M τ cipher side cipher_side, fun two μ h0 avg => by
  have e : Bool ≃ M.I := Fintype.equivOfCardEq (by simp [two])
  refine grid_classical τ (M.grid e) (fun _ => rfl) M.amb (fun w c => ⟨(c.1, fun i => c.2 (e i)), fun E ⟨g, k, k', ne, a, b⟩ =>
    ⟨g, k, k', ne, fun i => congrFun a (e i), fun i => congrFun b (e i)⟩⟩) M.crowd (fun w u => le_iSup_of_le u (Nat.cast_le.2 ?_)) h0 avg
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun c => (c.1, e c.2)) (fun c hc => ?_)
    (fun a _ b _ x => Prod.ext (congrArg (·.1) x) (e.injective (congrArg (·.2) x))) (Set.toFinite _)
  obtain ⟨_, k, rfl⟩ := (Grid.mem_users _).1 hc
  exact ⟨rfl, k, rfl⟩⟩
theorem three_quarters {h N D : ℝ} (h0 : 0 ≤ h) : (1 * (h * (h - 1) / 2) + h ^ 2 / 4 + N) / D ^ 2 ≤ (3 / 4 * h ^ 2 + N) / D ^ 2 :=
  div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
theorem rowC_classical (τ : PMF Ω) (b : Ω → Bits 127 → Fin 2 → Bits 128) : HardClassical (ciphers _ _) cipher τ
    (fun E w (c : Bits 127 × (Fin 2 → Bits 128)) => modeKey E (tagged c.1) (b w c.1) c.2) (2 ^ 128 - 1)
    fun h => (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 :=
  ((keyedClassical Ω _ _ (modeCalls (fun _ => tagged) b) τ).2 (Fintype.card_fin 2) 1 zero_le_one
    (mean_le _ fun w _ => (rowC_crowd b w).trans_eq ENNReal.ofReal_one.symm)).mono (fun _ c => c) (fun E w c => (rowC_amb b E w c).2)
    (by rw [card_bits]) fun h _ => by rw [card_bits, Nat.cast_pow, Nat.cast_ofNat]; exact three_quarters (Nat.cast_nonneg h)
theorem rowD_classical (τ : PMF Ω) : HardClassical (ciphers _ _) (V := fun _ => Ascon.State F2) (fun P => both (P ())) τ
    (fun P _ (c : Ascon.State F2 × Ascon.State F2) => asconKey P c.1 c.2) (2 ^ 320) fun h => (h ^ 2 / 2 + 2 ^ 128) / (2 ^ 320 - h) :=
  (one_classical (asconCalls fun _ s => s) τ _ (fun z => side ((), z)) (fun E z => cipher_side E ((), z)) Fintype.card_unique).mono
    (fun _ c => (c.1, fun _ => c.2)) (fun P w c => (ascon_amb (fun _ s => s) P w c.1 c.2).2) card_state.ge fun h l => by
      rw [card_state, card_key, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have : (h : ℝ) ≤ 2 ^ 320 := le_of_le_of_eq (Nat.cast_le.2 l.le) (by rw [Nat.cast_pow, Nat.cast_ofNat])
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) h]) (sub_nonneg.2 this)

/-- The pairs of blocks `c` and `c + 1`, named by the block with first bit 0. -/
@[reducible] def sumGrid : Grid (Bits 128) (Bits 128) where
  S := Bits 128
  K := Bits 128
  good c := c 0 = 0
  cell c i k := (k, if i then c + Pi.single 0 1 else c)
  off _ := 0
  apart c i k k' _ x := by cases i <;> simpa using congrFun (congrArg Prod.snd x) 0
  inj _ _ _ _ x := congrArg Prod.fst x
  inj' _ _ _ _ x _ := x
theorem sumKey_classical {S : Type} (τ : PMF Ω) (c : Ω → S → Bits 128) : HardClassical (ciphers _ _) cipher τ (sumKey c) (2 ^ 128 - 1)
    fun h => (3 / 4 * h ^ 2 + 2 ^ 128) / (2 ^ 128 - h - 1) ^ 2 := by
  have bit : ∀ a : F2, a ≠ 0 → a + 1 = 0 := by decide
  have twice (x : Bits 128) : x + Pi.single 0 1 + Pi.single 0 1 = x := by rw [add_assoc, Math.bits_add_self, add_zero]
  refine (grid_classical τ (fun _ => sumGrid) (fun _ => card_bits 128) (sumKey c) (fun w pk => ?_) (fun _ => 1) (fun _ => sumGrid.users_le ?_)
    zero_le_one (by simp)).mono (fun _ x => x) (fun _ _ _ x => x) (by rw [card_bits])
    fun h _ => by rw [card_bits, Nat.cast_pow, Nat.cast_ofNat]; exact three_quarters (Nat.cast_nonneg h)
  · by_cases z : c w pk.1 0 = 0
    · exact ⟨(c w pk.1, fun i => if i then pk.2.2 else pk.2.1), fun E ⟨k, k', ne, a, b⟩ => ⟨z, k, k', ne,
        fun i => by cases i <;> simp [Grid.val, a], fun i => by cases i <;> simp [Grid.val, b]⟩⟩
    · exact ⟨(c w pk.1 + Pi.single 0 1, fun i => if i then pk.2.1 else pk.2.2), fun E ⟨k, k', ne, a, b⟩ => ⟨by simpa using bit _ z,
        k, k', ne, fun i => by cases i <;> simp [Grid.val, a, twice], fun i => by cases i <;> simp [Grid.val, b, twice]⟩⟩
  · intro a i k b j k' ga gb e
    have x := congrArg Prod.snd e
    have y := congrFun x 0
    have ga : a 0 = 0 := ga; have gb : b 0 = 0 := gb
    cases i <;> cases j <;> simp_all
end Vrf.Symmetric.Keys
