import ThresholdCircuits.Regions.Refine
import ThresholdCircuits.Regions.Entry

/-!
# What a label records

The whole history of a region is too long to guess. So its label records only a few statistics: its counters, the
lengths of its strings, and two measures of what has been built inside it. We add up all histories that have the same
statistics (`IsLayer.collapse`), which costs a formula size but no degree. This takes the place of the paper's argument
that a region depends on few outcomes.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- The statistics of a region. -/
@[ext] structure Stats (Gen : Type) where
  counters : Counters
  /-- A bound on the string on each edge. -/
  length : Gen × Bool → ℕ
  /-- The degree of the region's formula is proportional to this. -/
  size : ℕ
  /-- The number of binary digits of its entries is proportional to this. -/
  work : ℕ

variable {Gen Γ A F I Ω Ω' ι ι' Label Label' : Type} {keep : Gen → Prop} {B B' N Z : ℕ}

/-! ## Tiles that are as their labels say -/

/-- The statistics of each label bound the strings, the entries and the formula of the tiles with that label. -/
structure IsLayer (code : Code A) (cells : Ω → ι → ℕ) (H s m : ℕ) (stats : Label → Stats Gen)
    (entry : Ω → Label → (Gen × Bool → List A) → ℤ) : Prop where
  short : ∀ ω d x, entry ω d x ≠ 0 → ∀ k, (x k).length ≤ (stats d).length k
  abs_le : ∀ ω d x, |entry ω d x| ≤ 2 ^ (H * (stats d).work)
  cheap : ∀ d, CheapOnStrings code cells s (m * (stats d).size) (entry · d)

namespace IsLayer

variable {code : Code A} {cells : Ω → ι → ℕ} {H H' s s' m : ℕ} {stats : Label → Stats Gen}
  {entry : Ω → Label → (Gen × Bool → List A) → ℤ}

theorem mono (h : IsLayer code cells H s m stats entry) (hH : H ≤ H') (hs : s ≤ s') :
    IsLayer code cells H' s' m stats entry :=
  ⟨h.short, fun ω d x => (h.abs_le ω d x).trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hH)),
    fun d => (h.cheap d).mono hs le_rfl⟩

theorem comp {cells' : Ω' → ι' → ℕ} (h : IsLayer code cells H s m stats entry) (φ : Ω' → Ω)
    (hφ : ∀ i, IsCell cells' fun ω => cells (φ ω) i) : IsLayer code cells' H s m stats fun ω => entry (φ ω) :=
  ⟨fun _ => h.short _, fun _ => h.abs_le _, fun d => (h.cheap d).comp φ hφ⟩

/-- Add up tiles that have the same statistics. The degree does not change. -/
protected theorem collapse [Fintype Label] [DecidableEq Label'] {stats : Label' → Stats Gen} (name : Label → Label')
    (h : IsLayer code cells H s m (fun d => stats (name d)) entry) (hs : 0 < s) (hm : 0 < m)
    (pos : ∀ d, 0 < (stats d).size ∧ 0 < (stats d).work) (few : Fintype.card Label ≤ 2 ^ H') :
    IsLayer code cells (H' + H) (Fintype.card Label * s + 1) m stats fun ω => collapse name (entry ω) where
  short ω d' x ne := by
    obtain ⟨d, -, term⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨rfl, nonzero⟩ := ite_ne_right_iff.1 term
    exact h.short _ _ _ nonzero
  abs_le ω d' x := by
    have each (d : Label) : |if name d = d' then entry ω d x else 0| ≤ 2 ^ (H * (stats d').work) := by
      split_ifs with e
      exacts [e ▸ h.abs_le .., by rw [abs_zero]; positivity]
    calc _ ≤ ∑ _d : Label, (2 : ℤ) ^ (H * (stats d').work) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => each d)
      _ ≤ 2 ^ H' * 2 ^ (H * (stats d').work) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (mod_cast few) (by positivity)
      _ ≤ _ := by
        rw [← pow_add, add_mul]
        exact pow_le_pow_right₀ one_le_two (Nat.add_le_add_right (Nat.le_mul_of_pos_right H' (pos d').2) _)
  cheap d' Ω₁ ι₁ cells₁ ψ z hψ hz := by
    have degree := Nat.mul_pos hm (pos d').1
    refine Cheap.sum univ (fun d _ => ?_) degree
    by_cases e : name d = d' <;> simp only [e, ite_true, ite_false]
    exacts [e ▸ h.cheap d _ _ _ ψ z hψ hz, .const 0 (by simp) hs degree]

end IsLayer

namespace Stats

/-- The statistics are within their bounds. -/
structure Small (B Z : ℕ) (d : Stats Gen) : Prop where
  size_pos : 0 < d.size
  size_le : d.size ≤ B
  work_pos : 0 < d.work
  work_le : d.work ≤ B ^ 3
  length_le : ∀ k, d.length k ≤ B
  length_le_work : ∀ k, d.length k ≤ d.work
  counters : d.counters.Bounded (B * Z)

/-- Forget the counters beyond the first `n` rounds. -/
def trim (n : ℕ) (d : Stats Gen) : Stats Gen := { d with counters := .append n d.counters 0 }

theorem Small.trim {d : Stats Gen} (h : d.Small B Z) (n : ℕ) : (d.trim n).Small B Z :=
  { h with counters := h.counters.append Counters.bounded_zero }

variable [Fintype Gen] [Fintype F]

/-! ## Traffic -/

/-- The sum of the squared lengths of the strings, each with the token that gives its length. -/
def traffic (d : Stats Gen) : ℕ := ∑ k, (d.length k + 1) ^ 2

/-- The traffic on the kept edges. -/
def trafficOn (keep : Gen → Prop) [DecidablePred keep] (d : Stats Gen) : ℕ :=
  ∑ k : Stage.Kept keep, (d.length (k.1, k.2) + 1) ^ 2

/-- The colours share the traffic. -/
theorem sum_trafficOn_le [Fintype I] [DecidableEq I] (colour : Gen → Option I) (d : Stats Gen) :
    ∑ i, d.trafficOn (colour · = some i) ≤ d.traffic := by
  simp only [traffic, trafficOn, Fintype.sum_prod_type]
  rw [← Fintype.sum_fiberwise colour, Fintype.sum_option]
  exact le_add_self

theorem trafficOn_le [DecidablePred keep] (d : Stats Gen) : d.trafficOn keep ≤ d.traffic := by
  simp only [traffic, trafficOn, Fintype.sum_prod_type]
  rw [← Fintype.sum_subtype_add_sum_subtype keep]
  exact le_self_add

theorem Small.traffic_le {d : Stats Gen} (h : d.Small B Z) (hB : B < N) (hG : Fintype.card (Gen × Bool) ≤ N) :
    d.traffic ≤ N ^ 3 :=
  calc _ ≤ ∑ _k : Gen × Bool, N ^ 2 := sum_le_sum fun k _ => Nat.pow_le_pow_left ((h.length_le k).trans_lt hB) 2
    _ ≤ N * N ^ 2 := (sum_const _).trans_le (Nat.mul_le_mul_right _ hG)
    _ = _ := by ring

/-! ## The statistics of a new vertex -/

/-- A bound on all the strings that a new vertex handles: those of its router and those of the hosted vertices. -/
def span (old : F → Stats Gen) (volume : ℕ) : ℕ := volume + ∑ q : F × Gen × Bool, ((old q.1).length q.2 + 1) + 1

theorem span_pos (old : F → Stats Gen) (volume : ℕ) : 0 < span old volume := Nat.succ_pos _

theorem le_span (old : F → Stats Gen) (volume : ℕ) : volume ≤ span old volume := le_add_right le_self_add

theorem length_le_span (old : F → Stats Gen) (volume : ℕ) (c k) : (old c).length k ≤ span old volume := by
  have : (old c).length k + 1 ≤ ∑ q : F × Gen × Bool, ((old q.1).length q.2 + 1) :=
    single_le_sum (f := fun q : F × Gen × Bool => (old q.1).length q.2 + 1) (fun _ _ => Nat.zero_le _) (mem_univ (c, k))
  unfold span
  omega

theorem span_le (old : F → Stats Gen) (volume : ℕ) {c : ℕ} (hc : Fintype.card (F × Gen × Bool) ≤ c)
    (h : ∀ c k, (old c).length k ≤ B) : span old volume ≤ volume + c * (B + 1) + 1 := by
  unfold span
  gcongr _ + ?_ + 1
  exact (sum_le_sum fun q _ => Nat.succ_le_succ (h ..)).trans ((sum_const _).trans_le (Nat.mul_le_mul_right _ hc))

variable [Fintype Γ] [DecidablePred keep]

/-- The statistics of a new vertex. The old vertices have had `n` rounds, and we reckon `H` binary digits for each unit
of their work. The routers of later stages are more precise, so their work counts for more: `a = 4 ^ j` in stage `j`. -/
def next (n H a : ℕ) (𝓡 : Router Γ (Stage.Rest keep) N) (old : F → Stats Gen) (o : 𝓡.Outcome) : Stats Gen where
  counters := Stage.counters n (fun c => (old c).counters) (fun c => H * (old c).work) (𝓡.counters o)
  length := Stage.length 𝓡 o
  size := ∑ c, (old c).size + span old (𝓡.volume o)
  work := ∑ c, (old c).work + a * span old (𝓡.volume o) ^ 2

/-- Whatever the outcome, a stage enlarges the statistics by at most a constant factor. -/
theorem Small.next {n H a c few : ℕ} {𝓡 : Router Γ (Stage.Rest keep) N} {old : F → Stats Gen} {o : 𝓡.Outcome}
    (h : ∀ c, (old c).Small B Z) (hF : Fintype.card F ≤ c) (short : span old (𝓡.volume o) ≤ c * B) (ha : 0 < a)
    (haB : a ≤ B) (bounded : (𝓡.counters o).Bounded few) (hB' : 2 * (c * B) ≤ B') (hZ : few + H * B' ^ 3 ≤ Z) :
    (next n H a 𝓡 old o).Small B' Z := by
  have pos := span_pos old (𝓡.volume o)
  have c0 : 0 < c := Nat.pos_of_mul_pos_right (pos.trans_le short)
  have sum {f : F → ℕ} {x} (h : ∀ c, f c ≤ x) : ∑ c, f c ≤ c * x :=
    (sum_le_sum fun c _ => h c).trans ((sum_const _).trans_le (Nat.mul_le_mul_right _ hF))
  have square := (Nat.le_self_pow two_ne_zero (span old (𝓡.volume o))).trans (Nat.le_mul_of_pos_left _ ha)
  have length (k) := (Stage.length_le (o := o) k).trans (le_span old _)
  have work : ∑ c, (old c).work + a * span old (𝓡.volume o) ^ 2 ≤ B' ^ 3 :=
    calc _ ≤ c * B ^ 3 + B * (c * B) ^ 2 := by gcongr; exact sum fun c => (h c).work_le
      _ ≤ (2 * (c * B)) ^ 3 := by
        linarith only [Nat.le_mul_of_pos_left (c * B ^ 3) c0, Nat.le_mul_of_pos_left (c ^ 2 * B ^ 3) c0,
          Nat.zero_le (c * B ^ 3)]
      _ ≤ _ := Nat.pow_le_pow_left hB' 3
  have early : (∑ c, (old c).counters).Bounded (B' * Z) := by
    refine (Counters.Bounded.sum _ fun c => (h c).counters).mono ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right B hF).trans (by omega))
  have late : few + ∑ c, H * (old c).work ≤ B' * Z := by
    rw [← mul_sum]
    exact le_trans (by gcongr; omega) (hZ.trans (Nat.le_mul_of_pos_left _ (by omega)))
  exact {
    size_pos := Nat.add_pos_right _ pos
    size_le := (add_le_add (sum fun c => (h c).size_le) short).trans (by omega)
    work_pos := Nat.add_pos_right _ (pos.trans_le square)
    work_le := work
    length_le k := (length k).trans (by omega)
    length_le_work k := le_add_left ((length k).trans square)
    counters := early.append ((bounded.add (Counters.bounded_only (by rw [abs_neg, Nat.abs_cast]))).mono late) }

end Stats

end ThresholdCircuits
