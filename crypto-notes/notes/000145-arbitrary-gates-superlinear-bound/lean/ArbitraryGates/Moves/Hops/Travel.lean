import ArbitraryGates.Moves.Hops.Links
import ArbitraryGates.Moves.Hops.Loads

/-! # From cell to cell in seven hops (Lemma 10.7, Step 1)

All words of a cell may have the same direction, and then they do not fit on its link. So we deal them the paths of
seven hops that replace this edge, and send each word along its path.

The paper first removes a few words, so that every path of a class is used equally often. We keep them, and give each
link more seats instead. -/

noncomputable section
namespace ArbitraryGates.Hops
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G N M b w u : ℕ} {β Γ Ξ I : Type} [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] [LinearBits Ξ]

theorem hasCirc_hop (s : ℕ) : HasCirc (hop (Γ := Γ) (Ξ := Ξ) s) (2 * len Ξ) := by
  unfold hop
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]; gates

variable [AddCommGroup Γ] [LinearBits Γ] [Fintype Γ] [Fintype Ξ] {φ : Ξ → Γ} {δ : ℝ}

/-- Let the items of each class be spread evenly over its paths, and let no cell send or receive too many of them. Then
few items have a crowded link on their path. -/
theorem IsExpander.few_crowded [Fintype I] (expander : IsExpander φ δ) (z : Items I (HopPath Γ Ξ × β)) (pos : 0 < M)
    (spread : ∀ p, Fintype.card Ξ ^ 3 * count z (·.1 = p) < count z (·.1.1 = p.1) + Fintype.card Ξ ^ 3)
    (leaving : ∀ v, count z (·.1.1.1 = v) ≤ Fintype.card Ξ ^ 4 * M)
    (arriving : ∀ v, count z (fun a => a.1.1.1 + φ a.1.1.2 = v) ≤ Fintype.card Ξ ^ 4 * M) :
    count z (fun a => ∃ s < 7, Crowded (4 * Fintype.card Ξ ^ 3 * M) (cellAfter φ s ·.1) (hop s ·.1) z a) ≤
      4 * Fintype.card Ξ * δ ^ 4 * (Fintype.card Γ * (Fintype.card Ξ ^ 4 * M)) := by
  have directions : (0 : ℝ) < Fintype.card Ξ := Nat.cast_pos.2 Fintype.card_pos
  have paths := pow_pos directions 3
  replace pos : (1 : ℝ) ≤ M := mod_cast pos
  -- Each path of the class `k` has at most `f k` items.
  let f (k : Γ × Ξ) : ℝ := (count z (·.1.1 = k) + Fintype.card Ξ ^ 3) / Fintype.card Ξ ^ 3
  have bound (P : HopPath Γ Ξ → Prop) : count z (P ·.1) ≤ traffic f P := by
    rw [count_eq_sum Prod.fst]
    refine sum_le_sum fun p _ => ?_
    by_cases used : P p
    · rw [ind_pos used, one_mul]
      exact (count_mono fun _ _ h => h.1).trans ((le_div_iff₀' paths).2 (spread p).le)
    · rw [ind_neg used, zero_mul, ← not_lt, count_pos]
      grind
  have total (cell : Ξ → Γ) (few : count z (fun a => a.1.1.1 = cell a.1.1.2) ≤ Fintype.card Ξ ^ 4 * M) :
      ∑ ξ, f (cell ξ, ξ) ≤ Fintype.card Ξ * (2 * M) := by
    rw [count_eq_sum fun a => a.1.1.2] at few
    replace few : ∑ ξ, count z (·.1.1 = (cell ξ, ξ)) ≤ _ := le_trans (sum_le_sum fun ξ _ => count_mono (by grind)) few
    rw [← sum_div, div_le_iff₀ paths, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left pos (pow_pos directions 4).le]
  have jammed := expander.few_jammed (f := f) (F := 2 * M)
    (fun k => div_nonneg (add_nonneg (count_nonneg _ _) paths.le) paths.le) (by linarith)
    (fun v => total (fun _ => v) (leaving v)) fun v => total (v + φ ·) <|
      le_trans (count_mono fun _ _ same => by rw [same, LinearBits.add_add_cancel_right]) (arriving v)
  refine le_trans (count_mono ?_) (((bound _).trans jammed).trans_eq (by ring))
  rintro i - ⟨s, early, crowded⟩
  refine ⟨s, early, lt_of_le_of_lt (le_of_eq (by push_cast; ring)) (crowded.trans_le (le_trans ?_ (bound _)))⟩
  exact count_mono fun j _ same => by simp only [link, cellAfter, same.1, same.2]

/-- Each item has a direction that leads from its cell to the cell `target`. It arrives there or is left behind. If no
cell is the target of more items than it has positions `C`, then few are left behind. -/
theorem IsExpander.travel [Strings β] (expander : IsExpander φ δ) (S : Sorter O G b w u)
    (batch : G ∣ N * Fintype.card Γ) (C Seat : Type) [Strings C] [Fintype C] [Strings Seat] [Fintype Seat]
    (large : 4 * len Ξ ≤ len C) (seats : len Ξ + len Seat = len C + 2) (room : len C + 3 ≤ b)
    (fits : len (HopPath Γ Ξ × β) ≤ w) (target : β → Γ) :
    Solves O N (fun _ => True)
      (fun ((x, direction) : Items (Γ × C) β × (Γ × C → Ξ))
          ((y, left) : Items (Γ × Ξ × Seat) β × Items (Fin 7 × Γ × Ξ × Seat) β) =>
        (∀ i, (x i).1 → i.1 + φ (direction i) = target (x i).2) → Splits x y left ∧ Located target y ∧
          ((∀ v, count x (target · = v) ≤ Fintype.card C) →
            flagged left ≤ 4 * Fintype.card Ξ * δ ^ 4 * (Fintype.card Γ * Fintype.card C)))
      (45000 * (Fintype.card Γ * (2 ^ b * u))) := by
  have ⟨_, _, _, _, _⟩ := S
  obtain ⟨M, pos, cardC, cardSeat⟩ :
      ∃ M > 0, Fintype.card C = Fintype.card Ξ ^ 4 * M ∧ Fintype.card Seat = 4 * Fintype.card Ξ ^ 3 * M := by
    obtain ⟨m, length⟩ := Nat.exists_eq_add_of_le large
    rw [card_strings C, card_strings Ξ, card_strings Seat, show len Seat = 3 * len Ξ + m + 2 by omega, length]
    exact ⟨2 ^ m, m.two_pow_pos, by ring, by ring⟩
  have places : Fintype.card Ξ * Fintype.card Seat ≤ 2 ^ b := by
    rw [card_strings, card_strings, ← pow_add]; exact two_pow_le
  have positions : Fintype.card C ≤ Fintype.card Ξ * Fintype.card Seat := by
    rw [card_strings, card_strings, card_strings, ← pow_add]; exact two_pow_le
  obtain ⟨place, sameCell⟩ : ∃ place : Γ × C ↪ Γ × Ξ × Seat, ∀ i, (place i).1 = i.1 :=
    (Embedding.nonempty_of_card_le (α := C) (β := Ξ × Seat) (by simpa using positions)).elim fun place =>
      ⟨(Embedding.refl Γ).prodMap place, fun _ => rfl⟩
  have dealt := ((deal S C Ξ (Ξ × Ξ × Ξ) (by omega) (by omega) (by lengths; omega)).each Γ batch).start (s := 0)
    fun (x : Items (Γ × C) β × (Γ × C → Ξ)) v c => ((x.1 (v, c)).1, x.2 (v, c))
  have hops := many_hops (φ := φ) S batch Seat (by omega) fits (cell := fun s a => cellAfter φ s a.1)
    (direction := fun s a => hop s a.1) (fun _ _ => rfl) (fun s => by gates [hasCirc_hop s]) 7 le_rfl
  have short : len β ≤ w := by lengths at fits; omega
  refine (dealt.next (s := 0) hops fun z =>
    padded place fun i => ((z.1.1 i).1, ((i.1, z.1.2 i), z.2 i.1 i.2), (z.1.1 i).2)).output
    (fun z => (fun p => ((z.2.1 p).1, (z.2.1 p).2.2), fun p => ((z.2.2 p).1, (z.2.2 p).2.2))) ?_
  clear dealt hops
  rintro ⟨x, direction⟩ ⟨y, left⟩ ⟨path, even, hopped⟩ leads
  let z : Items (Γ × C) (HopPath Γ Ξ × β) := fun i => ((x i).1, ((i.1, direction i), path i.1 i.2), (x i).2)
  have start : Located (·.1.1.1) z := fun _ _ => rfl
  obtain ⟨splits, located, crowded⟩ := hopped fun p flag => by
    obtain ⟨i, rfl⟩ := exists_of_padded flag
    rw [padded_apply, sameCell]; rfl
  replace splits : Splits z y left := fun P => count_padded.symm.trans (splits P)
  refine ⟨fun P => splits (P ·.2), fun p flag => ?_, fun balanced => ?_⟩
  · obtain ⟨i, source⟩ := (splits.holds_iff (y p).2).2 (.inl ⟨p, Prod.ext flag rfl⟩)
    obtain ⟨present, same⟩ := Prod.mk.inj source
    simp only [← located p flag, expander.arrives, ← same, leads i present]
  replace cardC : (Fintype.card C : ℝ) = Fintype.card Ξ ^ 4 * M := mod_cast cardC
  have few := expander.few_crowded z pos (fun ((v, ξ), t) => ?_) (fun v => ?_) fun v => ?_
  · rw [← count_true, cardC]
    refine le_trans (count_mono (x := left) (P := fun _ => True) fun p flag _ => ?_) (splits.right_le.trans few)
    simpa only [Crowded, count_padded, cardSeat] using crowded p flag
  · have spread : _ * count (fun c => z (v, c)) (fun a => (a.1.1.2, a.1.2) = (ξ, t)) <
      count (fun c => z (v, c)) (·.1.1.2 = ξ) + _ := even v ξ t
    simpa only [start.count_cell, Prod.ext_iff, and_assoc, Fintype.card_prod, Nat.cast_mul, pow_three] using spread
  · simpa only [start.count_cell, and_true, cardC] using count_le_card (x := fun c => z (v, c)) (P := fun _ => True)
  · refine le_of_eq_of_le (sum_congr rfl fun i _ => ind_congr (and_congr_right fun flag => ?_))
      ((balanced v).trans cardC.le)
    simp only [z, leads i flag]

end ArbitraryGates.Hops
