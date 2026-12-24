import QuantumEvenMansour.Ties.Walk
import QuantumEvenMansour.Basic.Chains

/-! # A walk that meets three marked sets

A tie needs a walk that meets the queried point and two recorded points. Each of the two stretches between them is a chain
or contains a jump. The three cases with a jump are accidents, of weight O(η / N) for a random key. This is Step 3 in the
proof of Proposition 12.4. -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function
open Fintype (card)
open scoped BigOperators
variable {X V Key : Type} [AddCommGroup X] [Fintype V] [DecidableEq V] [Fintype Key] [Nonempty Key]

/-- What we know of the database and the keys along a line. Rounds that are not `used` are empty, and only separate the
others. -/
structure Safe [Fintype X] (w t : ℕ) (η : ℝ) (used : ℕ → Prop) (J : ℕ → Table X) (k : Key → ℕ → X) (good : Key → Prop) :
    Prop where
  one_le : 1 ≤ t
  sq_le : t ^ 2 ≤ card X
  inv_le : 1 / card X ≤ η
  bounded : Bounded t J
  used_of_mem : ∀ i, ∀ e ∈ J i, used i
  /-- No value of a round key is likely. -/
  key : ∀ i, used i → used (i + 1) → ∀ v, (unif Key).pr (k · (i + 1) = v) ≤ η
  /-- Few good keys have a long chain at any one point. -/
  long : ∀ a, (∀ i < w, used (a + i)) → ∀ x,
    ((unif Key).pr fun K => good K ∧ Long w (fun i => J (a + i)) (fun i => k K (a + i)) x) ≤ η

/-- Some points on one side of one round, given by entries that contain them. -/
structure Mark (X : Type) where
  round : ℕ
  output : Bool
  entries : Table X

namespace Mark

/-- The position of the walk at which the mark can be met. -/
def pos (m : Mark X) : ℕ := m.round + m.output.toNat

/-- The block at which the walk meets the entry `e`. -/
def value (m : Mark X) (k : ℕ → X) (e : X × X) : X := if m.output then e.2 else e.1 - k m.round

def Meets (m : Mark X) (k s : ℕ → X) : Prop := ∃ e ∈ m.entries, s m.pos = m.value k e

/-- There are few marked entries, and they agree with the database. -/
structure Valid (m : Mark X) (t : ℕ) (used : ℕ → Prop) (J : ℕ → Table X) : Prop where
  matching : IsMatching m.entries
  card_le : #m.entries ≤ t
  used : used m.round
  agrees : ∀ e ∈ m.entries, ∀ e' ∈ J m.round, side m.output e' = side m.output e → e' = e

/-- A chain joins two marked entries. -/
def Joined (J : ℕ → Table X) (k : ℕ → X) (m m' : Mark X) (e e' : X × X) : Prop :=
  Chain J k m.pos m'.pos (m.value k e) (m'.value k e')

/-- The number of chains between two marks. -/
def chains (J : ℕ → Table X) (k : ℕ → X) (m m' : Mark X) : ℝ :=
  ∑ e ∈ m.entries, ∑ e' ∈ m'.entries, ind (Joined J k m m' e e')

variable {m m' : Mark X} {t : ℕ} {used : ℕ → Prop} {J : ℕ → Table X} {k s : ℕ → X} {e e' : X × X}

omit [AddCommGroup X] in
theorem pos_bounds (m : Mark X) : m.round ≤ m.pos ∧ m.pos ≤ m.round + 1 := by
  unfold pos; cases m.output <;> simp

theorem eq_value_iff : s m.pos = m.value k e ↔ side m.output (link k s m.round) = side m.output e := by
  obtain ⟨c, _ | _, E⟩ := m <;> simp [pos, value, side, link, eq_sub_iff_add_eq]

theorem Valid.value_inj (h : m.Valid t used J) (he : e ∈ m.entries) (he' : e' ∈ m.entries) :
    m.value k e = m.value k e' ↔ e = e' := by
  have := h.matching e he e' he'
  unfold value
  cases m.output <;> simp [Prod.ext_iff, this]

/-- The first and the last key edge of a chain between two marks. -/
theorem Joined.links (h : Joined J k m m' e e') (hm : m.Valid t used J) (hm' : m'.Valid t used J) (lt : m.round < m'.round)
    (he : e ∈ m.entries) (he' : e' ∈ m'.entries) :
    (∃ d ∈ if m.round + 1 = m'.round then m'.entries else J (m.round + 1), k (m.round + 1) = d.1 - e.2) ∧
    ∃ d ∈ if m.round + 1 = m'.round then m.entries else J (m'.round - 1), k m'.round = e'.1 - d.2 := by
  obtain ⟨s, first, last, follows⟩ := h
  have bounds := m.pos_bounds
  have bounds' := m'.pos_bounds
  have leaves : s (m.round + 1) = e.2 := by
    cases hb : m.output
    · exact congrArg Prod.snd (hm.agrees e he _ (follows _ (by simp [pos, hb]) (by omega)) (eq_value_iff.1 first))
    · simpa [pos, value, hb] using first
  have enters : s m'.round + k m'.round = e'.1 := by
    cases hb : m'.output
    · simpa [pos, value, hb, eq_sub_iff_add_eq] using last
    · exact congrArg Prod.fst (hm'.agrees e' he' _ (follows _ (by omega) (by simp [pos, hb])) (eq_value_iff.1 last))
  split_ifs with next
  · exact ⟨⟨e', he', by simp [← leaves, ← enters, next]⟩, e, he, by simp [← leaves, ← enters, next]⟩
  · have pred : m'.round - 1 + 1 = m'.round := by omega
    exact ⟨⟨_, follows _ (by omega) (by omega), by simp [link, ← leaves]⟩,
      _, follows _ (by omega) (by omega), by simp [link, ← enters, pred]⟩

end Mark

variable [Fintype X] {w t L : ℕ} {η : ℝ} {used : ℕ → Prop} {J : ℕ → Table X} {k : Key → ℕ → X} {good : Key → Prop}
  {m m' m₁ m₂ m₃ : Mark X} {place : ℕ → V}
open Mark

theorem Safe.nonneg (safe : Safe w t η used J k good) : 0 ≤ η := le_trans (by positivity) safe.inv_le

/-- A round key links a given point to one of `t` entries with probability at most `t η`. -/
theorem Safe.pr_link (safe : Safe w t η used J k good) {i : ℕ} {S : Table X} (card_le : #S ≤ t)
    (hS : ∀ d ∈ S, used i ∧ used (i + 1)) (f : X × X → X) : 𝔼 K : Key, ind (∃ d ∈ S, k K (i + 1) = f d) ≤ t * η := by
  rw [expect_ind]
  exact (Law.pr_exists_mem_le_card_mul _ S fun d hd => safe.key i (hS d hd).1 (hS d hd).2 (f d)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_le) safe.nonneg)

/-- Each marked entry is joined to the other mark with probability at most `t η`. -/
theorem Safe.expect_chains (safe : Safe w t η used J k good) (hm : m.Valid t used J) (hm' : m'.Valid t used J)
    (lt : m.round < m'.round) :
    𝔼 K : Key, chains J (k K) m m' ≤ #m.entries * (t * η) ∧ 𝔼 K : Key, chains J (k K) m m' ≤ #m'.entries * (t * η) := by
  have hJ := fun i => (safe.bounded i).1
  have le : m.pos ≤ m'.pos := by have := m.pos_bounds; have := m'.pos_bounds; omega
  unfold chains
  constructor
  · rw [expect_sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e he => le_trans (expect_le_expect fun K _ => ?_)
      (safe.pr_link (i := m.round) (S := if m.round + 1 = m'.round then m'.entries else J (m.round + 1)) ?_ ?_ (·.1 - e.2))
    · rw [sum_ind_eq (E := Joined J (k K) m m' e)
        fun a ha b hb ja jb => (hm'.value_inj ha hb).1 ((Chain.unique hJ le ja jb).1 rfl)]
      exact ind_mono fun ⟨e', he', h⟩ => (h.links hm hm' lt he he').1
    · split_ifs
      exacts [hm'.card_le, (safe.bounded _).2]
    · split_ifs with next
      exacts [fun _ _ => ⟨hm.used, next ▸ hm'.used⟩, fun d hd => ⟨hm.used, safe.used_of_mem _ d hd⟩]
  · have pred : m'.round - 1 + 1 = m'.round := by omega
    simp only [sum_comm (s := m.entries)]
    rw [expect_sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e' he' => le_trans (expect_le_expect fun K _ => ?_)
      (safe.pr_link (i := m'.round - 1) (S := if m.round + 1 = m'.round then m.entries else J (m'.round - 1)) ?_ ?_
        (e'.1 - ·.2))
    · rw [sum_ind_eq (E := (Joined J (k K) m m' · e'))
        fun a ha b hb ja jb => (hm.value_inj ha hb).1 ((Chain.unique hJ le ja jb).2 rfl)]
      exact ind_mono fun ⟨e, he, h⟩ => by simpa only [pred] using (h.links hm hm' lt he he').2
    · split_ifs
      exacts [hm.card_le, (safe.bounded _).2]
    · rw [pred]
      split_ifs with next
      exacts [fun _ _ => ⟨by simpa [← next] using hm.used, hm'.used⟩, fun d hd => ⟨safe.used_of_mem _ d hd, hm'.used⟩]

/-- The walk meets all three marks. -/
def MeetsAll (m₁ m₂ m₃ : Mark X) (k s : ℕ → X) : Prop := m₁.Meets k s ∧ m₂.Meets k s ∧ m₃.Meets k s

theorem sum_mul_expand {α : Type} (S T U : Finset α) (A B : α → α → ℝ) (ε : ℝ) :
    ∑ e ∈ S ×ˢ T ×ˢ U, (A e.1 e.2.1 + ε) * (B e.2.1 e.2.2 + ε) = ∑ e ∈ S ×ˢ T ×ˢ U, A e.1 e.2.1 * B e.2.1 e.2.2 +
      ((∑ a ∈ S, ∑ b ∈ T, A a b) * #U + (∑ b ∈ T, ∑ c ∈ U, B b c) * #S + #S * #T * #U * ε) * ε := by
  have left : ∑ e ∈ S ×ˢ T ×ˢ U, A e.1 e.2.1 = #U * ∑ a ∈ S, ∑ b ∈ T, A a b := by
    simp only [sum_product, sum_const, nsmul_eq_mul, mul_sum]
  have right : ∑ e ∈ S ×ˢ T ×ˢ U, B e.2.1 e.2.2 = #S * ∑ b ∈ T, ∑ c ∈ U, B b c := by
    simp only [sum_product, sum_const, nsmul_eq_mul]
  have term (a b : ℝ) : (a + ε) * (b + ε) = a * b + (a + b + ε) * ε := by ring
  simp only [term]
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, sum_add_distrib, left, right, sum_const, card_product, card_product,
    nsmul_eq_mul]
  push_cast
  ring

/-- For one key: a chain through all three marks, or one of the three kinds of accident. -/
theorem mass_meetsAll_le (hJ : ∀ i, IsMatching (J i)) (distinct : ∀ j ≤ L, ∀ i < j, place i ≠ place j) (k : ℕ → X)
    (v₁ : m₁.Valid t used J) (v₂ : m₂.Valid t used J) (v₃ : m₃.Valid t used J)
    (h₁ : m₁.pos ≤ m₂.pos) (h₂ : m₂.pos ≤ m₃.pos) (h₃ : m₃.pos ≤ L)
    (single : #m₁.entries ≤ 1 ∨ #m₂.entries ≤ 1 ∨ #m₃.entries ≤ 1) :
    mass place J k L (MeetsAll m₁ m₂ m₃ k) ≤ 4 * (3 ^ L) ^ 4 / card X *
      (ind (∃ s, Follows J k m₁.pos m₃.pos s ∧ MeetsAll m₁ m₂ m₃ k s) +
        (chains J k m₁ m₂ * #m₃.entries + chains J k m₂ m₃ * #m₁.entries +
          #m₁.entries * #m₂.entries * #m₃.entries * (1 / card X)) * (1 / card X)) := by
  let triples := m₁.entries ×ˢ m₂.entries ×ˢ m₃.entries
  have through : ∑ e ∈ triples, ind (Joined J k m₁ m₂ e.1 e.2.1 ∧ Joined J k m₂ m₃ e.2.1 e.2.2) ≤
      ind (∃ s, Follows J k m₁.pos m₃.pos s ∧ MeetsAll m₁ m₂ m₃ k s) := by
    rw [sum_ind_eq]
    · refine ind_mono fun ⟨e, he, j₁, j₂⟩ => ?_
      simp only [triples, mem_product] at he
      obtain ⟨s, s₁, s₂, s₃, follows⟩ := Chain.glue h₁ h₂ j₁ j₂
      exact ⟨s, follows, ⟨_, he.1, s₁⟩, ⟨_, he.2.1, s₂⟩, _, he.2.2, s₃⟩
    · rintro ⟨a₁, a₂, a₃⟩ ha ⟨b₁, b₂, b₃⟩ hb ja jb
      simp only [triples, mem_product] at ha hb
      have left := Chain.unique hJ h₁ ja.1 jb.1
      have right := Chain.unique hJ h₂ ja.2 jb.2
      simp only [v₁.value_inj ha.1 hb.1, v₂.value_inj ha.2.1 hb.2.1, v₃.value_inj ha.2.2 hb.2.2] at left right
      have middle : a₂ = b₂ := by
        rcases single with h | h | h
        exacts [left.1 (card_le_one.1 h _ ha.1 _ hb.1), card_le_one.1 h _ ha.2.1 _ hb.2.1,
          right.2 (card_le_one.1 h _ ha.2.2 _ hb.2.2)]
      rw [left.2 middle, right.1 middle, middle]
  refine (mass_le_sum triples (fun e s => (s m₁.pos = m₁.value k e.1 ∧ s m₂.pos = m₂.value k e.2.1) ∧
    s m₃.pos = m₃.value k e.2.2) fun s ⟨⟨e₁, i₁, s₁⟩, ⟨e₂, i₂, s₂⟩, e₃, i₃, s₃⟩ =>
      ⟨(e₁, e₂, e₃), mem_product.2 ⟨i₁, mem_product.2 ⟨i₂, i₃⟩⟩, ⟨s₁, s₂⟩, s₃⟩).trans ?_
  refine (sum_le_sum fun e _ => mass_three_points hJ distinct h₁ h₂ h₃ _ _ _).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (add_le_add through le_rfl)) (by positivity)
  simp only [ind_and]
  exact sum_mul_expand _ _ _ (fun a b => ind (Joined J k m₁ m₂ a b)) (fun b c => ind (Joined J k m₂ m₃ b c)) _

/-- The accidents have total weight O(η / N). -/
theorem Safe.three_marks (safe : Safe w t η used J k good) (distinct : ∀ j ≤ L, ∀ i < j, place i ≠ place j)
    (v₁ : m₁.Valid t used J) (v₂ : m₂.Valid t used J) (v₃ : m₃.Valid t used J)
    (h₁ : m₁.round < m₂.round) (h₂ : m₂.round < m₃.round) (h₃ : m₃.round < L)
    (single : #m₁.entries ≤ 1 ∨ #m₂.entries ≤ 1 ∨ #m₃.entries ≤ 1)
    (through : ((unif Key).pr fun K => good K ∧ ∃ s, Follows J (k K) m₁.pos m₃.pos s ∧ MeetsAll m₁ m₂ m₃ (k K) s) ≤ η) :
    𝔼 K : Key, ind (good K) * mass place J (k K) L (MeetsAll m₁ m₂ m₃ (k K)) ≤ 4 * (3 ^ L) ^ 4 / card X * (4 * η) := by
  have b₁ := m₁.pos_bounds
  have b₂ := m₂.pos_bounds
  have b₃ := m₃.pos_bounds
  have hη := safe.nonneg
  have one_chain {P : ℝ} {a b c : ℕ} (h : P ≤ a * (t * η) ∧ P ≤ b * (t * η)) (ha : a ≤ t) (hc : c ≤ t)
      (single : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1) : P * c ≤ t ^ 2 * η := by
    obtain ⟨d, hd, le⟩ : ∃ d : ℕ, P ≤ d * (t * η) ∧ d * c ≤ t := by
      rcases single with s | s | s
      exacts [⟨a, h.1, by nlinarith⟩, ⟨b, h.2, by nlinarith⟩, ⟨a, h.1, by nlinarith⟩]
    calc P * c ≤ d * (t * η) * c := by gcongr
      _ = (d * c : ℕ) * (t * η) := by push_cast; ring
      _ ≤ t * (t * η) := by gcongr
      _ = _ := by ring
  have left := one_chain (safe.expect_chains v₁ v₂ h₁) v₁.card_le v₃.card_le single
  have right := one_chain (safe.expect_chains v₂ v₃ h₂) v₂.card_le v₁.card_le (by omega)
  have no_chain : (#m₁.entries * #m₂.entries * #m₃.entries : ℝ) * (1 / card X) ≤ t ^ 2 * η := by
    have : #m₁.entries * #m₂.entries * #m₃.entries ≤ t ^ 2 := by
      rcases single with s | s | s
      · exact (Nat.mul_le_mul (Nat.mul_le_mul s v₂.card_le) v₃.card_le).trans (le_of_eq (by ring))
      · exact (Nat.mul_le_mul (Nat.mul_le_mul v₁.card_le s) v₃.card_le).trans (le_of_eq (by ring))
      · exact (Nat.mul_le_mul (Nat.mul_le_mul v₁.card_le v₂.card_le) s).trans (le_of_eq (by ring))
    exact mul_le_mul (by exact_mod_cast this) safe.inv_le (by positivity) (by positivity)
  have small : (t : ℝ) ^ 2 * (1 / card X) ≤ 1 := by
    rw [mul_one_div, div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast safe.sq_le
  calc _ ≤ 𝔼 K : Key, 4 * (3 ^ L) ^ 4 / card X *
        (ind (good K ∧ ∃ s, Follows J (k K) m₁.pos m₃.pos s ∧ MeetsAll m₁ m₂ m₃ (k K) s) +
          (chains J (k K) m₁ m₂ * #m₃.entries + chains J (k K) m₂ m₃ * #m₁.entries +
            #m₁.entries * #m₂.entries * #m₃.entries * (1 / card X)) * (1 / card X)) := by
        refine expect_le_expect fun K _ => ?_
        by_cases hK : good K
        · simpa only [hK, ind_true, one_mul, true_and] using mass_meetsAll_le (fun i => (safe.bounded i).1) distinct (k K)
            v₁ v₂ v₃ (by omega) (by omega) (by omega) single
        · simp only [hK, ind_false, zero_mul, false_and, chains]
          positivity
    _ ≤ _ := by
        rw [← mul_expect, expect_add_distrib, expect_ind, ← expect_mul, expect_add_distrib, Fintype.expect_const,
          expect_add_distrib, ← expect_mul, ← expect_mul]
        grw [through, left, right, no_chain]
        gcongr _ * ?_
        linarith [mul_le_mul_of_nonneg_right small hη]

end QuantumEvenMansour.Ties
