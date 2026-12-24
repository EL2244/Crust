import ConcreteGap.Protocol.FewExcluded
import ConcreteGap.Protocol.Replay
import ConcreteGap.Extraction.Masks
import ConcreteGap.Extraction.Tail

/-!
# The array rarely overflows

A visit reaches a row with probability `2 ^ -(label + depth)`, and the masks are `θ`-wise independent. So a window rarely
has more successful buckets than entries. If it does not, the array holds each of their symbols in an entry of its own.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Layout

open Classical in
/-- In a window that does not overflow, the symbol of a successful bucket can be read from its entry. -/
theorem compact_entry {N μ κ lam β i : ℕ} {successful : ℕ → Prop} (symbol : ℕ → ℕ → F2) (hβ : β < N)
    (success : successful β) (hi : i < lam)
    (few : #{γ ∈ range N | γ / (μ * 2 ^ κ) = β / (μ * 2 ^ κ) ∧ successful γ} ≤ 2 ^ κ) :
    compact N μ κ lam successful symbol (i + entry μ κ successful β * lam) = symbol β i := by
  have window (γ) : entry μ κ successful γ / 2 ^ κ = γ / (μ * 2 ^ κ) := by
    rw [entry, add_comm, Nat.add_mul_div_right _ _ κ.two_pow_pos, Nat.mod_div_self, zero_add]
  -- Between two buckets with the same entry there would be a whole round of successful ones.
  have apart (γ γ') (lt : γ < γ') (hN : γ' < N) (hγ : successful γ) (hγ' : successful γ')
      (e : entry μ κ successful γ = entry μ κ successful β) (e' : entry μ κ successful γ' = entry μ κ successful β) :
      False := by
    have w : γ / (μ * 2 ^ κ) = β / (μ * 2 ^ κ) := by rw [← window, e, window]
    have w' : γ' / (μ * 2 ^ κ) = β / (μ * 2 ^ κ) := by rw [← window, e', window]
    have split : #{x ∈ range γ' | successful x} = #{x ∈ range γ | successful x} + #{x ∈ Ico γ γ' | successful x} := by
      simp only [card_filter, sum_range_add_sum_Ico _ lt.le]
    have round : 2 ^ κ ∣ #{x ∈ Ico γ γ' | successful x} := by
      have same := e'.trans e.symm
      rw [entry, entry, w, w', Nat.add_right_inj, split] at same
      simpa using Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
    refine not_lt.2 (few.trans (Nat.le_of_dvd (card_pos.2 ⟨γ, by simp [lt, hγ]⟩) round))
      (card_lt_card ⟨fun x hx => ?_, fun all => by simpa using @all γ' (by simp [hN, w', hγ'])⟩)
    simp only [mem_filter, mem_Ico, mem_range] at hx ⊢
    exact ⟨by omega, le_antisymm (w' ▸ Nat.div_le_div_right hx.1.2.le) (w ▸ Nat.div_le_div_right hx.1.1), hx.2⟩
  rw [compact, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega), Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi,
    zero_add, sum_eq_single_of_mem β (mem_range.2 hβ), ite_eq_left ⟨success, rfl⟩]
  refine fun γ hγ ne => ite_eq_right fun ⟨success', same⟩ => ?_
  rcases lt_or_gt_of_ne ne with lt | lt
  exacts [apart γ β lt hβ success' success same rfl, apart β γ lt (mem_range.1 hγ) success success' rfl same]

/-- A uniform visit reaches a row only if its label is right and all its turns agree. -/
theorem Layout.pr_reaches_le (L : Layout) (j : ℕ) :
    (unif (Fin (L.talkLength j) → F2)).pr (fun v => L.Reaches j (pad v) (L.depth j)) ≤
      1 / 2 ^ ((L.label j).length + L.depth j) := by
  refine (Law.pr_mono _ fun v reaches => ?_).trans ((Law.pr_exists_le_card_mul_const _
    fun row : Point L.a × Fin (2 ^ L.depth j) => pr_reaches_run_le (k := j) (β := 0) le_rfl row.1 row.2).trans_eq ?_)
  · exact ⟨(_, ⟨_, Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) (descend_div_self (L := L) (j := j) (v := pad v) _)⟩),
      reaches, rfl, rfl⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, two_mul, pow_add]
    push_cast
    field_simp

namespace Parameters
variable (p : Parameters)

/-- A bound on the probability that stage `j` overflows. -/
def overflowError (j : ℕ) : ℚ :=
  let s := p.stage j
  if j < p.K ∧ s.μ ≠ 1
  then p.windows j * upperTail s.θ (s.μ * 2 ^ s.κ / 2 ^ ((p.label j).length + p.depth j)) (2 ^ s.κ + 1) else 0

/-- A bound on the number of rows that stage `j` samples, unless it overflows. -/
def sampleBound (j : ℕ) : ℕ := if j < p.K then p.windows j * 2 ^ (p.stage j).κ else 0

/-- The field of the masks of stage `j` is large enough. -/
structure MasksFit (j : ℕ) : Prop where
  field : (p.stage j).maskField.IsField
  θ_pos : 1 ≤ (p.stage j).θ
  μ_pos : 0 < (p.stage j).μ
  long : p.talkLength j ≤ (p.stage j).maskField.degree
  many : p.buckets j ≤ 2 ^ (p.stage j).maskField.degree

open Classical in
/-- In some window, more visits reach a row than there are entries. -/
def Overflows (m : p.Messages) (j : ℕ) (π : Fin (p.samplerLength j) → F2) : Prop :=
  ∃ w < p.windows j, 2 ^ (p.stage j).κ < #{β ∈ range (p.buckets j) |
    β / ((p.stage j).μ * 2 ^ (p.stage j).κ) = w ∧ p.Reaches j (p.heard m j π β) (p.depth j)}

/-- The masks of stage `j`, as a finite table. -/
def maskTable (j : ℕ) (π : Fin (p.samplerLength j) → F2) (β : Fin (p.buckets j)) (i : Fin (p.talkLength j)) : F2 :=
  p.masks j π β i

variable {p} {j : ℕ}

theorem MasksFit.independent (fit : p.MasksFit j) (hj : j < p.K) : (law (p.maskTable j)).KWiseUniform (p.stage j).θ :=
  kWiseUniform_mask fit.field fit.θ_pos fit.long fit.many (by rw [samplerLength, ite_eq_left hj])

/-- The message of a visit. -/
def sent (m : p.Messages) (hj : j < p.K) (β : Fin (p.buckets j)) : Fin (p.talkLength j) → F2 :=
  m ⟨(j, β), mem_visits.2 ⟨hj, β.2⟩⟩

theorem heard_eq (m : p.Messages) (hj : j < p.K) (π) (β : Fin (p.buckets j)) :
    p.heard m j π β = pad (sent m hj β + p.maskTable j π β) := said_eq _ hj β.2

theorem window_lt {β : ℕ} (hβ : β < p.buckets j) : β / ((p.stage j).μ * 2 ^ (p.stage j).κ) < p.windows j :=
  Nat.lt_succ_of_le (Nat.div_le_div_right hβ.le)

theorem card_window_le {M : ℕ} (pos : 0 < M) (N w : ℕ) : #{β ∈ range N | β / M = w} ≤ M :=
  (card_le_card_of_injOn (t := range M) (· % M) (fun β _ => by simpa using Nat.mod_lt _ pos) fun β hβ γ hγ same =>
    Nat.ext_div_mod ((mem_filter.1 hβ).2.trans (mem_filter.1 hγ).2.symm) same).trans (card_range M).le

open Classical in
/-- **Overflow is rare**, whatever the messages are. -/
theorem MasksFit.pr_overflows_le (fit : p.MasksFit j) (hj : j < p.K) (m : p.Messages) :
    (unif _).pr (p.Overflows m j) ≤ p.overflowError j := by
  have window := card_window_le (Nat.mul_pos fit.μ_pos (p.stage j).κ.two_pow_pos) (p.buckets j)
  by_cases one : (p.stage j).μ = 1
  · rw [Law.pr_eq_zero, overflowError, ite_eq_right fun h => h.2 one, Rat.cast_zero]
    rintro π ⟨w, -, many⟩
    exact not_le.2 many (((card_le_card fun β hβ => by simp_all only [mem_filter, and_self]).trans (window w)).trans_eq
      (by rw [one, one_mul]))
  rw [overflowError, ite_eq_left ⟨hj, one⟩, Rat.cast_mul, Rat.cast_natCast]
  unfold Overflows
  simp only [← mem_range (n := p.windows j)]
  refine (Law.pr_exists_mem_le_card_mul _ _ fun w _ => ?_).trans_eq (by rw [card_range])
  refine le_trans (Law.pr_mono _ fun π many => ?_) (pr_le_sum (fit.independent hj)
    {β | β.1 / ((p.stage j).μ * 2 ^ (p.stage j).κ) = w}
    (f := fun β x => if p.Reaches j (pad (sent m hj β + x)) (p.depth j) then 1 else 0)
    (fun _ _ => by split_ifs <;> simp) ?_ _)
  · rw [← Nat.succ_le_iff, card_filter, sum_range] at many
    simp only [sum_filter, ← heard_eq, ← ite_and]
    exact_mod_cast many
  · have each (β : Fin (p.buckets j)) := (pr_unif_comp (law_add_left (sent m hj β)) _).trans_le (p.pr_reaches_le j)
    simp only [← Law.pr_eq]
    refine (sum_le_sum fun β _ => each β).trans ?_
    have size := window w
    rw [card_filter, sum_range, ← card_filter] at size
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    push_cast
    gcongr
    exact_mod_cast size

open Classical in
/-- Without overflow, a stage samples at most one row for each entry of its array. -/
theorem card_sampled_le {m : p.Messages} {π} (fine : j < p.K → ¬p.Overflows m j π) :
    #((p.chain m).sampled j π) ≤ p.sampleBound j * (p.lam * p.code.blockLength) := by
  by_cases hj : j < p.K
  swap; simp [hj]
  let reached := {β ∈ range (p.buckets j) | p.Reaches j (p.heard m j π β) (p.depth j)}
  have few : #reached ≤ p.sampleBound j := by
    rw [sampleBound, ite_eq_left hj, mul_comm, ← card_range (p.windows j)]
    refine card_le_mul_card_image_of_maps_to (fun β hβ => mem_range.2 (window_lt (mem_range.1 (mem_filter.1 hβ).1))) _
      fun w hw => not_lt.1 fun many => fine hj ⟨w, mem_range.1 hw, ?_⟩
    simpa only [reached, filter_filter, and_comm] using many
  refine (card_le_card_of_injOn (t := reached ×ˢ univ) (fun i => (i.1.1.1 / 2 ^ p.depth j, i.2)) ?_ ?_).trans
    (by simpa using Nat.mul_le_mul_right (p.lam * p.code.blockLength) few)
  · intro i hi
    obtain ⟨-, -, β, hβ, reaches, column, -⟩ := mem_filter.1 hi
    simp [← column, column_div, reached, hβ, reaches]
  · intro i hi i' hi' same
    obtain ⟨-, -, β, -, -, column, tile⟩ := mem_filter.1 hi
    obtain ⟨-, -, β', -, -, column', tile'⟩ := mem_filter.1 hi'
    simp only [← column, ← column', column_div, Prod.mk.injEq] at same
    obtain ⟨rfl, place⟩ := same
    exact Prod.ext (Prod.ext (Fin.ext (column.symm.trans column')) (tile.symm.trans tile')) place

end Parameters
end ConcreteGap
