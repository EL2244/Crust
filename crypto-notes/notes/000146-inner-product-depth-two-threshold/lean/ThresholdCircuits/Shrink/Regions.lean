import ThresholdCircuits.Shrink.Entries
import ThresholdCircuits.Shrink.Mosaic

/-!
# Shrinking all the regions of a tiling

Once a tiling has been divided into regions, we shrink the formula of each region. What is left of its degree is mostly
the overhead for its input and its strings, and the strings are `2 ^ J` times shorter than the tokens of the tiling. So
we get a mosaic of small total degree. This is the paper's step "Shrinking the regions", and it is also the heart of the
recursion by which formulas shrink.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared Counters Magnitude

/-- The rates `p` are good enough, at magnitude `2 δ`, for regions of size `s` and degree `m * E` that read `x` cells
and strings of `E` tokens. The magnitude `a` covers all that goes into a label, and a label fits into a token. -/
structure Rates.Suffice (p : Rates) {N : ℕ} (code : Code (Bits N)) (c δ a s m x E few : ℕ) : Prop where
  base : code.base ≤ mag (2 * δ)
  token : N ≤ 2 ^ (2 * δ) * code.length
  size : (s + E + 2) ^ c ≤ mag (2 * δ)
  degree : x + (m + c * code.length) * E ≤ 2 ^ p.degree
  few : few + E + N ≤ mag a
  rounds : δ + p.rounds ≤ a
  wide : 2 ^ a ≤ N

namespace Rates.Suffice

variable {p : Rates} {N c δ a s m x E few q ℓ : ℕ} {code : Code (Bits N)} (room : p.Suffice code c δ a s m x E few)
include room

/-- A region with `q` strings has a degree that can be handled. -/
theorem degree_le {cost : ℕ} (hc : 4 * q + 4 ≤ c) (hcost : cost ≤ E) (hℓ : ℓ ≤ E) (E0 : 0 < E) :
    m * cost + (x + 2 * (q + 1) * ((ℓ + 1) * code.length)) ≤ 2 ^ p.degree := by
  linarith only [Nat.mul_le_mul_left ((q + 1) * code.length) (add_le_add hℓ E0), room.degree,
    Nat.mul_le_mul_left m hcost, Nat.mul_le_mul_right (code.length * E) hc]

/-- Its formula has room to look up the lengths of the strings. -/
theorem size_le (c0 : c ≠ 0) (lookup : ∀ S, 2 ≤ S → S ^ q * (q * S + 1 + S) + 1 ≤ S ^ c) (hℓ : ℓ ≤ E) :
    (ℓ + 1) ^ q * (q * (ℓ + 1) + 1 + s) + 1 ≤ mag (2 * δ) ∧ ℓ < mag (2 * δ) := by
  have := (Nat.le_self_pow c0 _).trans room.size
  refine ⟨le_trans ?_ ((lookup _ le_add_self).trans room.size), by omega⟩
  gcongr ?_ ^ q * (q * ?_ + 1 + ?_) + 1 <;> omega

end Rates.Suffice

namespace Regions

variable {𝒯 : Tower} {n J N : ℕ} {Top Ω₀ Ω I : Type}

/-- A layout that describes how the regions read `ω`, when the vertex `u` of the tiling has the input `y ω u`. -/
structure Reading (𝓡 : Regions 𝒯 n Top (Bits N) Ω₀) (cells₀ : Ω₀ → I → ℕ) (y : Ω → Top → Ω₀)
    extends Layout Ω 𝓡.Branch (𝒯.V n) where
  branch : Kind → 𝓡.Branch
  input : Kind → View → (𝓡.Child → Ω₀) × (𝓡.Place → Bool)
  branch_kind : ∀ b v, branch (kind b v) = b
  input_view : ∀ b v ω, input (kind b v) (view b v ω) = (fun c => y ω (𝓡.child b (v, c)), 𝓡.place b v)
  stored : ∀ k i, IsCell (cells k) fun x => 𝓡.cells cells₀ (input k x) i

/-- The degree `m'` of a shrunken region, plus the cells of its strings, is at most `α` for each unit of its cost, apart
from the overhead for its `x` input cells. This is still so after its weights have been lowered. -/
private theorem degree_le {G : Type} [Fintype G] {R : Rounds} {κ : Counters} {m m' c cost x ℓ len gain o : ℕ} {α : ℝ}
    (h : m' ≤ (m * cost : ℕ) / 2 ^ gain + 2 ^ o * (x + 2 * (Fintype.card (G × Bool) + 1) * ((ℓ + 1) * len) : ℕ) +
      R.excess κ) (hc : 4 * Fintype.card (G × Bool) + 7 ≤ c) (short : ℓ * 2 ^ J ≤ cost)
    (price : R.total * N ≤ 2 ^ o * len) (hα : m / 2 ^ gain + c * 2 ^ o * len / 2 ^ J ≤ α) :
    (m' + (ℓ + 1) * len : ℕ) ≤
      α * (cost + 2 ^ J) + 2 ^ o * x + R.excess (κ + only .weight (-tileBits G (2 * N) ℓ)) := by
  rw [Rounds.excess_add, Rounds.excess_only_weight, tileBits]
  generalize Fintype.card (G × Bool) = q at *
  have strings : ((4 * q + 7) * 2 ^ o * len * (ℓ + 1) : ℝ) ≤ c * 2 ^ o * len / 2 ^ J * (cost + 2 ^ J) :=
    calc _ = ((4 * q + 7) * 2 ^ o * len / 2 ^ J * (ℓ * 2 ^ J + 2 ^ J) : ℝ) := by field_simp
      _ ≤ _ := by gcongr <;> assumption_mod_cast
  have all := mul_le_mul_of_nonneg_right hα (by positivity : (0 : ℝ) ≤ cost + 2 ^ J)
  have lowered := mul_le_mul_of_nonneg_right price (by positivity : (0 : ℝ) ≤ (q + 2) * (ℓ + 1))
  have cells := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (ℓ + 1) * len) (one_le_pow₀ (n := o) one_le_two)
  push_cast at h ⊢
  rw [mul_div_right_comm] at h
  linarith only [h, strings, all, lowered, cells, (by positivity : (0 : ℝ) ≤ m / 2 ^ gain * 2 ^ J)]

variable {𝓡 : Regions 𝒯 n (𝒯.V (n + J)) (Bits N) Ω₀} {cost : 𝓡.Label → ℕ} {T : Ω₀ → Bits N → (𝒯.Gen → Bits N) → ℤ}
  {code : Code (Bits N)} {cells₀ : Ω₀ → I → ℕ} {R₀ : Rounds} {C s m few : ℕ}

namespace IsDivision

variable (D : 𝓡.IsDivision cost T code cells₀ R₀ C s m few)
include D

theorem exists_length : ∃ ℓ : 𝓡.Label → ℕ, (∀ l, ℓ l ≤ 𝓡.bound) ∧ (∀ l, ℓ l * 2 ^ J ≤ cost l) ∧
    ∀ b l ω p x, 𝓡.entry b l ω p x ≠ 0 → ∀ k, (x k).length ≤ ℓ l := by
  refine ⟨fun l => min 𝓡.bound (cost l / 2 ^ J), fun _ => min_le_left ..,
    fun _ => (Nat.le_div_iff_mul_le J.two_pow_pos).1 (min_le_right ..), fun b l ω p x ne k => ?_⟩
  obtain ⟨paid, bounded⟩ := D.short b l ω p x ne k
  exact le_min bounded (Nat.le_of_succ_le ((Nat.le_div_iff_mul_le J.two_pow_pos).2 ((mul_comm ..).trans_le paid)))

theorem sum_cost_le {b : 𝓡.Branch} {d : 𝒯.V n → 𝓡.Label} (valid : 𝓡.Valid b d) :
    ∑ v, (cost (d v) + 2 ^ J : ℝ) ≤
      ((C * (J + 1) ^ 2 + 1) * Fintype.card (𝒯.V (n + J)) : ℕ) + R₀.excess (∑ v, 𝓡.counters (d v)) := by
  have regions := (Nat.cast_le (α := ℝ)).2 (𝒯.card_mul_le n J)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  push_cast at regions ⊢
  linarith only [D.total b d valid, regions]

end IsDivision

variable {y : Ω → 𝒯.V (n + J) → Ω₀} (Λ : 𝓡.Reading cells₀ y)

/-- The entry of a region of the kind `k`, as a function of its view. -/
def Reading.entry (k : Λ.Kind) (l : 𝓡.Label) (w : Λ.View) : (𝒯.Gen × Bool → List (Bits N)) → ℤ :=
  𝓡.entry (Λ.branch k) l (Λ.input k w).1 (Λ.input k w).2

/-- For each kind and each label, an expansion of the region's entry into pieces, which are formulas of magnitude
`size`. The strings of a region with the label `l` have at most `ℓ l` tokens. -/
structure Reading.Pieces (code : Code (Bits N)) (ℓ : 𝓡.Label → ℕ) (R : Rounds) (size : ℕ) where
  Piece : Λ.Kind × 𝓡.Label → Type
  [fintype : ∀ j, Fintype (Piece j)]
  counters : ∀ j, Piece j → Counters
  entry : ∀ j, Piece j → Λ.View × (𝒯.Gen × Bool → List (Bits N)) → ℤ
  degree : ∀ j, Piece j → ℕ
  expands : ∀ j x, Expands R.count (Λ.entry j.1 j.2 x.1 x.2) (counters j) (entry j · x) 1
  cheap : ∀ j o, CheapOnStrings code (Λ.cells j.1) (mag size) (degree j o) fun w z => entry j o (w, z)
  short : ∀ j o w z, entry j o (w, z) ≠ 0 → ∀ k, (z k).length ≤ ℓ j.2
  length_le : ∀ l, ℓ l ≤ 𝓡.bound

namespace Reading.Pieces

attribute [instance] fintype

variable {Λ} {ℓ : 𝓡.Label → ℕ} {R : Rounds} {σ : ℕ} (P : Λ.Pieces code ℓ R σ)

/-- The counters of a piece, with the weights lowered by the number of bits that describe a tile. -/
def lowered (l : Σ j, P.Piece j) : Counters :=
  P.counters l.1 l.2 + only .weight (-tileBits 𝒯.Gen (2 * N) (ℓ l.1.2))

open Classical in
/-- The mosaic whose labels are the pieces, if the division into regions has taken `r` rounds. -/
def mosaic (r : ℕ) : Mosaic Λ.toLayout 𝒯.act 𝓡.Check N 𝓡.bound where
  Label := Σ j, P.Piece j
  entry k l w z := if l.1.1 = k then P.entry l.1 l.2 (w, z) else 0
  counters l := append r (𝓡.counters l.1.2) (P.lowered l)
  check l := 𝓡.check l.1.2
  least := 𝓡.least
  length l := ℓ l.1.2
  degree l := P.degree l.1 l.2 + (ℓ l.1.2 + 1) * code.length
  length_le l := P.length_le l.1.2
  short _ l _ _ ne := P.short l.1 l.2 _ _ (ite_ne_right_iff.1 ne).2

theorem mosaic_cheap (r : ℕ) (k : Λ.Kind) (l : Σ j, P.Piece j) :
    CheapOnStrings code (Λ.cells k) (mag σ) ((P.mosaic r).degree l) ((P.mosaic r).entry k l) := by
  intro _ _ _ φ z hφ hz
  have cheap := (P.cheap l.1 l.2).mono le_rfl (Nat.le_add_right _ ((ℓ l.1.2 + 1) * code.length))
  obtain rfl | ne := eq_or_ne l.1.1 k
  · exact (cheap _ _ _ φ z hφ hz).congr fun _ => ite_eq_left rfl
  · exact (Cheap.const 0 (by simp) cheap.one_le.1 cheap.one_le.2).congr fun _ => ite_eq_right ne

variable (D : 𝓡.IsDivision cost T code cells₀ R₀ C s m few)
include D

/-- The tiling expands into the terms of the mosaic. -/
theorem mosaic_expands (short : ∀ b l ω p x, 𝓡.entry b l ω p x ≠ 0 → ∀ k, (x k).length ≤ ℓ l) (N0 : 0 < N)
    (room : few + 2 ^ (C * (J + 1)) ≤ 2 ^ (2 * N)) (ω : Ω) :
    Expands (R₀.count + R.count) (𝒯.tiling fun v => T (y ω v))
      (fun t : (P.mosaic R₀.count).Term => ∑ v, (P.mosaic R₀.count).counters (t.2 v).1)
      ((P.mosaic R₀.count).value ω) 1 := by
  have := Classical.decEq 𝓡.Label
  have := Classical.decEq Λ.Kind
  refine Expands.tiles (Valid := fun b d => ∀ k, 𝓡.least b k ≤ ∑ v, 𝓡.check (d v) k) (N := 2 * N)
    (T := fun b v l => Λ.entry (Λ.kind b v) l (Λ.view b v ω)) (T' := ((P.mosaic R₀.count).tile · ω))
    (old := 𝓡.counters) (new := fun l => P.counters l.1 l.2) (fun l : Σ j, P.Piece j => l.1.2)
    ℓ ?regions (fun b v l z => ?pieces)
    (fun _ _ l => short _ l _ _) (fun _ _ l => (P.mosaic _).short _ l _)
    (by simpa using Nat.pow_lt_pow_right one_lt_two (by omega)) (D.labels.trans (le_self_add.trans room))
    ((D.cards _ (by simp)).trans (le_add_self.trans room))
  case regions =>
    refine (D.expands (y ω)).equiv (.refl _) (fun _ => rfl) fun t => ?_
    simp only [Equiv.refl_apply, Reading.entry, Λ.branch_kind, Λ.input_view, value_eq, test, boole_mul]
    congr
  case pieces =>
    refine (Expands.fiber (Λ.kind b v, l) P.counters (P.entry · · (Λ.view b v ω, z)) (P.expands _ (_, z))).equiv
      (.refl _) (fun _ => rfl) fun o => ?_
    simp only [Mosaic.tile, mosaic, Equiv.refl_apply, Prod.ext_iff]
    split_ifs <;> first | rfl | tauto

/-- If the degree of each piece is at most `α` for each unit of its region's cost, then the degree of a term is about
`α` for each vertex of the tiling. -/
theorem mosaic_total {α O : ℝ} {X : ℕ} (α0 : 0 ≤ α) (O0 : 0 ≤ O)
    (each : ∀ l : Σ j, P.Piece j, (P.mosaic R₀.count).degree l ≤
      α * (cost l.1.2 + 2 ^ J) + O * Fintype.card (Λ.Cell l.1.1) + R.excess (P.lowered l))
    (inputs : ∀ b, ∑ v, Fintype.card (Λ.Cell (Λ.kind b v)) ≤ X) (ω : Ω) (t : (P.mosaic R₀.count).Term)
    (ne : (P.mosaic R₀.count).value ω t ≠ 0) :
    (∑ v, (P.mosaic R₀.count).degree (t.2 v).1 : ℕ) ≤
      α * ((C * (J + 1) ^ 2 + 1) * Fintype.card (𝒯.V (n + J)) : ℕ) + O * X +
        ((R₀.scale α α0).append R).excess (∑ v, (P.mosaic R₀.count).counters (t.2 v).1) := by
  obtain ⟨valid, product⟩ := ite_ne_right_iff.1 ne
  have kinds (v : 𝒯.V n) : (t.2 v).1.1.1 = Λ.kind t.1 v := by_contra fun h => entry_ne_zero product v (ite_eq_right h)
  have costs := mul_le_mul_of_nonneg_left (D.sum_cost_le (d := fun v => (t.2 v).1.1.2) valid) α0
  have cells : ∑ v, (Fintype.card (Λ.Cell (t.2 v).1.1.1) : ℝ) ≤ X :=
    mod_cast (sum_congr rfl fun v _ => by rw [kinds v]).trans_le (inputs t.1)
  have counters : ∑ v, (P.mosaic R₀.count).counters (t.2 v).1 =
      append (R₀.scale α α0).count (∑ v, 𝓡.counters (t.2 v).1.1.2) (∑ v, P.lowered (t.2 v).1) := sum_append ..
  refine (Nat.cast_sum ..).trans_le ((sum_le_sum fun v _ => each (t.2 v).1).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← Rounds.excess_sum, counters, Rounds.append_excess,
    Rounds.scale_excess]
  linarith only [costs, mul_le_mul_of_nonneg_left cells O0]

end Reading.Pieces

/-- **Shrinking the regions gives a mosaic of small degree.** For each vertex of the tiling, about `α` is left, which is
what remains of the degree `m` of the template, plus the overhead for the strings. The `X` input cells have their
overhead too. -/
theorem eventually_exists_mosaic (𝒯 : Tower) : ∀ᶠ c : ℕ in atTop,
    ∀ {n J N C s m few δ a x X : ℕ} {Ω₀ Ω I : Type} {𝓡 : Regions 𝒯 n (𝒯.V (n + J)) (Bits N) Ω₀} {cost T code}
      {cells₀ : Ω₀ → I → ℕ} {y : Ω → 𝒯.V (n + J) → Ω₀} {R₀ R : Rounds} {p : Rates} {α : ℝ}
      (_D : 𝓡.IsDivision cost T code cells₀ R₀ C s m few) (Λ : 𝓡.Reading cells₀ y) (_shrink : R.Shrink p δ)
      (_room : p.Suffice code c δ a s m x (2 ^ (C * (J + 1))) few) (_small : ∀ k w i, Λ.cells k w i < mag (2 * δ))
      (_inputs : ∀ k, Fintype.card (Λ.Cell k) ≤ x) (_allInputs : ∀ b, ∑ v, Fintype.card (Λ.Cell (Λ.kind b v)) ≤ X)
      (_fewKinds : Fintype.card Λ.Kind ≤ mag a) (α0 : 0 ≤ α)
      (_hα : m / 2 ^ p.gain + c * 2 ^ p.overhead * code.length / 2 ^ J ≤ α),
      ∃ M : Mosaic Λ.toLayout 𝒯.act 𝓡.Check N 𝓡.bound,
        M.Represents code ((R₀.scale α α0).append R) (fun ω => 𝒯.tiling fun v => T (y ω v)) (a + c)
          (2 * (δ + p.growth)) (2 ^ (p.blowup + p.degree + 1))
          (α * ((C * (J + 1) ^ 2 + 1) * Fintype.card (𝒯.V (n + J)) : ℕ) + 2 ^ p.overhead * X) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (𝒯.Gen × Bool) = q := ⟨_, rfl⟩
  filter_upwards [eventually_le_pow (P := fun S => S ^ q * (q * S + 1 + S) + 1) (by fun_prop),
    eventually_ge_atTop (4 * q + 7)] with c lookup hc
  intro n J N C s m few δ a x X Ω₀ Ω I 𝓡 cost T code cells₀ y R₀ R p α D Λ shrink room small inputs allInputs
    fewKinds α0 hα
  obtain ⟨ℓ, ℓ_bound, ℓ_cost, short⟩ := D.exists_length
  have E0 := (C * (J + 1)).two_pow_pos
  have N0 := a.two_pow_pos.trans_le room.wide
  have ℓ_le (l : 𝓡.Label) := (ℓ_bound l).trans (D.cards _ (by simp))
  have fits (l : 𝓡.Label) := room.degree_le (q := q) (by omega) (D.bounds l).1 (ℓ_le l) E0
  have size (l : 𝓡.Label) := room.size_le (by omega) lookup (ℓ_le l)
  subst hq
  choose O _ κ F card each terms using fun j : Λ.Kind × 𝓡.Label =>
    shrink.onStrings ((D.cheap (Λ.branch j.1) j.2).comp _ (Λ.stored j.1)) (fun _ => short _ j.2 _ _) (small j.1)
      (size _).2 room.base (Nat.pos_of_mul_pos_left (N0.trans_le room.token)) (size _).1 le_rfl
      (by have := fits j.2; have := inputs j.1; omega)
  choose bounded short' m' cheap worst target using terms
  let P : Λ.Pieces code ℓ R (2 * (δ + p.growth)) := ⟨O, κ, F, m', each, cheap, short', ℓ_bound⟩
  have rounds := room.rounds
  have hfew : few ≤ mag a := le_self_add.trans (le_self_add.trans room.few)
  have bits (l : 𝓡.Label) : tileBits 𝒯.Gen (2 * N) (ℓ l) ≤ mag (a + c - 1) :=
    mul_le_mag (x := a + c - 2) (y := a) (mul_le_mag (y := a + 1) (le_mag_of_le le_rfl)
      (mul_le_mag (two_le_mag 0) (le_add_self.trans room.few))) (by have := ℓ_le l; have := room.few; omega)
  have pieces : Fintype.card (Σ j, O j) ≤ mag (a + c) := by
    refine Fintype.card_sigma.trans_le ((sum_le_sum fun j _ => card j).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod]
    exact mul_le_mag (mul_le_mag (z := a + 1) fewKinds (D.labels.trans hfew)) le_rfl
  have price : R.total * N ≤ 2 ^ p.overhead * code.length :=
    (mul_le_mul_of_nonneg_left (mod_cast room.token : (N : ℝ) ≤ 2 ^ (2 * δ) * code.length) R.total_nonneg).trans
      ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right shrink.total_le code.length.cast_nonneg))
  exact ⟨P.mosaic R₀.count,
    { expands := P.mosaic_expands (R₀ := R₀) D short N0
        (le_two_pow (le_self_add.trans room.few) (room.wide.trans (Nat.le_mul_of_pos_left N two_pos)))
      cheap := P.mosaic_cheap _
      strings_le := fun _ => le_add_self
      degree_le := fun l => add_le_two_pow (worst l.1 l.2)
        ((Nat.le_mul_of_pos_left _ (by omega)).trans (le_add_self.trans (le_add_self.trans (fits l.1.2))))
      total_le := P.mosaic_total D α0 (by positivity) (fun l => degree_le (target l.1 l.2) hc (ℓ_cost _) price hα)
        allInputs
      card_label := pieces
      counters_le := fun l => ((D.bounds _).2.1.mono (le_mag hfew)).append
        (((bounded l.1 l.2).add (bounded_only_neg _ _)).mono (add_le_mag le_rfl (bits _)))
      check_le := fun l k => ((D.bounds _).2.2 k).trans (Nat.cast_le.2 (le_mag hfew)) }⟩

end Regions

end ThresholdCircuits
