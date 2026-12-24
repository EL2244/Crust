import FeistelBeyondBirthday.ListRecovery.Containers

/-! # One list in six can be used

The rounds are grouped into *blocks* of four. In each block the set stays inside a list at one round, whose length is the *weight*
of the block, and is spread over many more entries than that at two other, adjacent rounds. So a block can serve either as a list
or as a cut between lighter blocks.

We cut at the heaviest block other than the first and the last, build containers for the blocks in between on either side, and
join them. If there are none on one side, we attach the list of the end block instead. Each cut gives up at most three blocks.
This is Step 3 in the proof of Lemma 11.1, where the blocks are called quadruples. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset

variable {V G : Type}

/-- The rounds `4 i, …, 4 i + 3` have a list of length at most `ℓ`, and a cut at which the set is spread over `Q ℓ` entries. -/
structure IsBlock (z : V → ℕ → G) (τ : Law V) (Q : ℝ) (i : ℕ) (ℓ : ℝ) : Prop where
  list : ∃ (v : ℕ) (L : Finset G), v / 4 = i ∧ #L ≤ ℓ ∧ ∀ x ∈ τ.support, z x v ∈ L
  cut : ∃ w, w / 4 = i ∧ (w + 1) / 4 = i ∧ SpreadAt z τ w (1 / (Q * ℓ))

variable {z : V → ℕ → G} {τ : Law V} {Q : ℝ}

theorem IsBlock.one_le {i : ℕ} {ℓ : ℝ} (h : IsBlock z τ Q i ℓ) : 1 ≤ ℓ :=
  let ⟨_, _, _, short, holds⟩ := h.list
  let ⟨x, hx⟩ := τ.support_nonempty
  (Nat.one_le_cast.2 (card_pos.2 ⟨_, holds x hx⟩)).trans short

/-- Split a set of blocks at the heaviest one other than the first and the last. -/
theorem exists_split (weight : ℕ → ℝ) {S : Finset ℕ} (three : 3 ≤ #S) :
    ∃ first ∈ S, ∃ u ∈ S, ∃ last ∈ S, first < u ∧ u < last ∧ ∃ left ⊆ S, ∃ right ⊆ S, #left + #right + 3 = #S ∧
      (∀ i ∈ left, i < u ∧ weight i ≤ weight u) ∧ ∀ i ∈ right, u < i ∧ weight i ≤ weight u := by
  obtain ⟨first, hfirst, least⟩ := S.exists_min_image id (card_pos.1 (by omega))
  have card₁ := card_erase_of_mem hfirst
  obtain ⟨last, hlast, greatest⟩ := (S.erase first).exists_max_image id (card_pos.1 (by omega))
  have card₂ := card_erase_of_mem hlast
  obtain ⟨u, hu, heaviest⟩ := ((S.erase first).erase last).exists_max_image weight (card_pos.1 (by omega))
  have card₃ := card_erase_of_mem hu
  have sides := card_filter_add_card_filter_not (s := ((S.erase first).erase last).erase u) (· < u)
  simp only [mem_erase, id] at hu hlast least greatest heaviest
  refine ⟨first, hfirst, u, hu.2.2, last, hlast.2, (least u hu.2.2).lt_of_ne' hu.2.1, (greatest u hu.2).lt_of_ne hu.1,
    {i ∈ ((S.erase first).erase last).erase u | i < u}, fun i hi => ?_,
    {i ∈ ((S.erase first).erase last).erase u | ¬i < u}, fun i hi => ?_, by omega, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp only [mem_filter, mem_erase] at hi
  exacts [hi.1.2.2.2, hi.1.2.2.2, ⟨hi.2, heaviest i hi.1.2⟩, ⟨by omega, heaviest i hi.1.2⟩]

variable [Fintype V] [Nonempty V] [Fintype G] [DecidableEq G]

/-- All that list recovery needs to know about the key. The slack `Ξ` will be polynomial in the length of a word. -/
structure Typical (z : V → ℕ → G) (r Ξ : ℕ) : Prop where
  uniform : ∀ h (L : Finset G), (unif V).pr (z · h ∈ L) = #L / Fintype.card G
  fewShareTwo : FewShareTwo z r Ξ
  decoupled : DecoupledEverywhere z r Ξ

/-- What stays fixed during the induction. A list has at most `m` entries and density at most `e⁶`, and the gap `Q` between lists and
cuts is so large that a cut loses at most a fraction `θ` of the set. -/
structure Setting (z : V → ℕ → G) (τ : Law V) (r Ξ : ℕ) (m e θ Q : ℝ) : Prop extends Typical z r Ξ where
  Ξ_pos : 1 ≤ Ξ
  e_nonneg : 0 ≤ e
  e_le_one : e ≤ 1
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1
  Q_pos : 0 < Q
  sparse : m / Fintype.card G ≤ e ^ 6
  gap : (36 * Ξ) ^ r / Q ≤ θ ^ 2
  jointly : ∀ h < r, ∀ h' < r, h ≠ h' → ∀ y y', (τ.pr fun x => z x h = y ∧ z x h' = y') ≤ 1 / (Q * m)

/-- The container that `n` blocks of weight at most `ℓ` should give. Each block gains a factor `e` in density. -/
def Gains (z : V → ℕ → G) (τ : Law V) (Ξ : ℕ) (e θ : ℝ) (I : Set ℕ) (n : ℕ) (ℓ : ℝ) : Prop :=
  HasContainer z τ I ((36 * Ξ) ^ n * ℓ) (2 ^ n * e ^ (n + 3)) (n * θ)

namespace Setting
variable {r Ξ i w n n' : ℕ} {m e θ ℓ ℓ' top : ℝ} {H I J : Set ℕ} (σ : Setting z τ r Ξ m e θ Q)
include σ

theorem two_le_base : (2 : ℝ) ≤ 36 * Ξ := by linarith [(Nat.one_le_cast (α := ℝ)).2 σ.Ξ_pos]

theorem base_pow_le (h : n ≤ n') : (36 * Ξ : ℝ) ^ n ≤ (36 * Ξ) ^ n' := pow_le_pow_right₀ (one_le_two.trans σ.two_le_base) h

theorem gap_of_le (hn : n ≤ r) : (36 * Ξ) ^ n / Q ≤ θ ^ 2 :=
  (div_le_div_of_nonneg_right (σ.base_pow_le hn) σ.Q_pos.le).trans σ.gap

theorem sparse_of_le (h : ℓ ≤ m) : ℓ / Fintype.card G ≤ e ^ 6 := le_trans (by gcongr) σ.sparse

/-- One list gains enough for three blocks. -/
theorem leaf (block : IsBlock z τ Q i ℓ) (rounds : ∀ h, h / 4 = i → h ∈ H) (light : ℓ ≤ top) (htop : top ≤ m) (pos : 0 < n)
    (few : n ≤ 3) : Gains z τ Ξ e θ H n top := by
  obtain ⟨v, L, hv, short, holds⟩ := block.list
  refine (HasContainer.of_list (rounds v hv) holds).mono le_rfl ?_ ?_ (mul_nonneg n.cast_nonneg σ.θ_nonneg)
  · nlinarith [block.one_le, σ.two_le_base, σ.base_pow_le (n := 1) pos]
  · rw [σ.uniform]
    exact ((σ.sparse_of_le (by linarith)).trans (pow_le_pow_of_le_one σ.e_nonneg σ.e_le_one (by omega))).trans
      (le_mul_of_one_le_left (pow_nonneg σ.e_nonneg _) (one_le_pow₀ one_le_two))

/-- A cut of weight `ℓ` with lighter blocks on both sides. -/
theorem join (left : Gains z τ Ξ e θ (H ∩ I) n ℓ) (right : Gains z τ Ξ e θ (H ∩ J) n' ℓ) (cut : Decoupled z Ξ I J w)
    (hw : w ∈ H) (hw' : w + 1 ∈ H) (spread : SpreadAt z τ w (1 / (Q * ℓ))) (pos : 0 < ℓ) (light : ℓ ≤ top) (hn : n + n' < r) :
    Gains z τ Ξ e θ H (n + n' + 3) top := by
  have := σ.Q_pos
  have := σ.e_nonneg
  have size {k} (hk : k ≤ n + n') := mul_le_mul_of_nonneg_right (σ.base_pow_le hk) pos.le
  refine ((HasContainer.mono left le_rfl (size (by omega)) le_rfl le_rfl).join (.mono right le_rfl (size (by omega)) le_rfl le_rfl)
    cut σ.Ξ_pos hw hw' spread (by positivity)).mono le_rfl ?_ ?_ ?_
  · calc _ ≤ 36 * Ξ * ((36 * Ξ) ^ (n + n') * ℓ) := by gcongr; norm_num
      _ = (36 * Ξ) ^ (n + n' + 1) * ℓ := by ring
      _ ≤ _ := mul_le_mul (σ.base_pow_le (by omega)) light pos.le (by positivity)
  · calc _ ≤ 8 * (2 ^ n * e ^ (n + 3)) * (2 ^ n' * e ^ (n' + 3)) := by gcongr; norm_num
      _ = _ := by ring
  · have deleted := calc 4 * Ξ * ((36 * Ξ) ^ (n + n') * ℓ * (1 / (Q * ℓ)))
        _ ≤ 36 * Ξ * ((36 * Ξ) ^ (n + n') * ℓ * (1 / (Q * ℓ))) := by gcongr; norm_num
        _ = (36 * Ξ) ^ (n + n' + 1) / Q := by rw [pow_succ]; field_simp
        _ ≤ θ := (σ.gap_of_le hn).trans (pow_le_of_le_one σ.θ_nonneg σ.θ_le_one two_ne_zero)
    push_cast
    linarith [σ.θ_nonneg]

/-- A cut of weight `ℓ` with lighter blocks on one side, and on the other a single block that may be heavier. -/
theorem attach (block : IsBlock z τ Q i ℓ') (rounds : ∀ h, h / 4 = i → h ∈ H ∩ I) (apart : w / 4 ≠ i ∧ (w + 1) / 4 ≠ i)
    (rest : Gains z τ Ξ e θ (H ∩ J) n ℓ) (cut : Decoupled z Ξ I J w) (hH : ∀ h ∈ H, h < r) (hw : w ∈ H) (hw' : w + 1 ∈ H)
    (spread : SpreadAt z τ w (1 / (Q * ℓ))) (pos : 0 < ℓ) (light : ℓ ≤ top) (light' : ℓ' ≤ top) (htop : top ≤ m) (hn : n < r) :
    Gains z τ Ξ e θ H (n + 3) top := by
  obtain ⟨v, L, hv, short, holds⟩ := block.list
  have := σ.Q_pos
  have := σ.e_nonneg
  have top_pos := pos.trans_le light
  have m_pos := top_pos.trans_le htop
  have sizes : #L + (36 * Ξ) ^ n * ℓ ≤ 2 * (36 * Ξ) ^ n * top := by nlinarith [σ.base_pow_le n.zero_le]
  refine (HasContainer.attach rest (rounds v hv) holds (σ.uniform v) cut σ.Ξ_pos hw hw' spread
    (fun h hh => σ.jointly v (hH v (rounds v hv).1) h (by have := hH _ hw'; omega) (by omega)) (by positivity) (by positivity)
    σ.θ_nonneg ?_).mono le_rfl ?_ ?_ (by push_cast; linarith [σ.θ_nonneg])
  · calc _ ≤ 12 * Ξ * ((36 * Ξ) ^ n * ℓ * (1 / (Q * ℓ)) + 2 * (36 * Ξ) ^ n * m * (1 / (Q * m))) := by
          gcongr; exact sizes.trans (by gcongr)
      _ = (36 * Ξ) ^ (n + 1) / Q := by rw [pow_succ]; field_simp; ring
      _ ≤ θ ^ 2 := σ.gap_of_le hn
  · calc _ ≤ 18 * Ξ * (2 * (36 * Ξ) ^ n * top) := by gcongr; norm_num
      _ = (36 * Ξ) ^ (n + 1) * top := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (σ.base_pow_le (by omega)) top_pos.le
  · have : (#L : ℝ) / Fintype.card G ≤ e ^ 3 :=
      (σ.sparse_of_le (by linarith)).trans (pow_le_pow_of_le_one σ.e_nonneg σ.e_le_one (by omega))
    calc _ ≤ 8 * e ^ 3 * (2 ^ n * e ^ (n + 3)) := by gcongr; norm_num
      _ = _ := by ring

/-- **Every block gains a factor `e`.** -/
theorem gains {weight : ℕ → ℝ} (S : Finset ℕ) (pos : 0 < #S) (inside : S ⊆ range (r / 4))
    (blocks : ∀ i ∈ S, IsBlock z τ Q i (weight i)) (light : ∀ i ∈ S, weight i ≤ top) (htop : top ≤ m) :
    Gains z τ Ξ e θ {h | h / 4 ∈ S} #S top := by
  induction S using Finset.strongInduction generalizing top with | H S ih => ?_
  have mem {i} (hi : i ∈ S) (h) (hh : h / 4 = i) : h ∈ {h | h / 4 ∈ S} := show h / 4 ∈ S from hh ▸ hi
  obtain few | many := le_or_gt #S 3
  · obtain ⟨i, hi⟩ := card_pos.1 pos
    exact σ.leaf (blocks i hi) (mem hi) (light i hi) htop pos few
  obtain ⟨first, hfirst, u, hu, last, hlast, first_lt, lt_last, left, hleft, right, hright, count, before, after⟩ :=
    exists_split weight many.le
  obtain ⟨w, hw, hw', spread⟩ := (blocks u hu).cut
  have round_lt (h) (hh : h / 4 ∈ S) : h < r := by have := mem_range.1 (inside hh); omega
  have S_le : #S ≤ r / 4 := by simpa using card_le_card inside
  have cut : Decoupled z Ξ _ _ w := σ.decoupled w (round_lt _ (mem hu _ hw'))
  have weight_pos := one_pos.trans_le (blocks u hu).one_le
  have side {S' : Finset ℕ} (J : Set ℕ) (sub : S' ⊆ S) (lt : #S' < #S) (lighter : ∀ i ∈ S', weight i ≤ weight u)
      (rounds : ∀ h, h / 4 ∈ S' → h ∈ J) (pos : 0 < #S') : Gains z τ Ξ e θ ({h | h / 4 ∈ S} ∩ J) #S' (weight u) :=
    HasContainer.mono (ih S' (sub.ssubset_of_ne (by rintro rfl; omega)) pos (sub.trans inside) (fun i hi => blocks i (sub hi))
      lighter ((light u hu).trans htop)) (fun h hh => ⟨sub hh, rounds h hh⟩) le_rfl le_rfl le_rfl
  have onLeft := side (Set.Iic w) hleft (by omega) (fun i hi => (before i hi).2) fun h hh =>
    Set.mem_Iic.2 (by have := (before _ hh).1; omega)
  have onRight := side (Set.Ioo w r) hright (by omega) (fun i hi => (after i hi).2) fun h hh =>
    ⟨by have := (after _ hh).1; omega, round_lt h (hright hh)⟩
  obtain noLeft | someLeft := (#left).eq_zero_or_pos
  · rw [show #S = #right + 3 by omega]
    exact σ.attach (blocks _ hfirst) (fun h hh => ⟨mem hfirst h hh, Set.mem_Iic.2 (by omega)⟩) (by omega) (onRight (by omega))
      cut round_lt (mem hu _ hw) (mem hu _ hw') spread weight_pos (light u hu) (light _ hfirst) htop (by omega)
  obtain noRight | someRight := (#right).eq_zero_or_pos
  · rw [show #S = #left + 3 by omega]
    exact σ.attach (blocks _ hlast) (fun h hh => ⟨mem hlast h hh, Set.mem_Ioo.2 ⟨by omega, round_lt h (mem hlast h hh)⟩⟩) (by omega)
      (onLeft someLeft) cut.symm round_lt (mem hu _ hw) (mem hu _ hw') spread weight_pos (light u hu) (light _ hlast) htop (by omega)
  rw [← count]
  exact σ.join (onLeft someLeft) (onRight someRight) cut (mem hu _ hw) (mem hu _ hw') spread weight_pos (light u hu) (by omega)

end Setting

end FeistelBeyondBirthday.ListRecovery
