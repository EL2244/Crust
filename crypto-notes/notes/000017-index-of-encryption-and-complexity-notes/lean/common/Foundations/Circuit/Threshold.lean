import Foundations.Bits.Affine
import Foundations.Circuit.Layers

/-! Closure properties of threshold circuits. -/

noncomputable section

namespace Pke

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {m d d' s s' : ℕ}

section Gate
variable {X Y : Type} {S T : Set (X → F2)} {m' : ℕ}

theorem ThresholdGate.pullback {U : Set (Y → F2)} (f : Y → X) (h : ∀ w ∈ S, (fun y => w (f y)) ∈ U) {g : X → F2}
    (hg : ThresholdGate m S g) : ThresholdGate m U fun y => g (f y) :=
  let ⟨w, neg, θ, hw, e⟩ := hg
  ⟨fun i y => w i (f y), neg, θ, fun i => h _ (hw i), fun _ => e _⟩

/-- The inputs of a gate may be indexed by an arbitrary type with at most `m` elements; the remaining inputs
are fed the constant 0. -/
theorem ThresholdGate.of_card {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ m) {w : κ → X → F2} (hw : ∀ i, w i ∈ S)
    (h0 : (fun _ => 0) ∈ S) (neg : κ → F2) (θ : ℕ) : ThresholdGate m S fun x => threshold neg θ fun i => w i x := by
  let e : κ ⊕ Fin (m - Fintype.card κ) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hκ])
  refine ⟨Sum.elim w (fun _ _ => 0) ∘ e.symm, Sum.elim neg 0 ∘ e.symm, θ, fun i => ?_, fun x => ?_⟩
  · obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp [hw, h0]
  · simp only [threshold, Finset.card_filter, ← e.sum_comp, Function.comp_apply, e.symm_apply_apply,
      Fintype.sum_sum_type]
    simp [- Finset.sum_boole]
    congr

theorem ThresholdGate.mono {g : X → F2} (hg : ThresholdGate m S g) (hm : m ≤ m') (h : S ⊆ T) (h0 : (fun _ => 0) ∈ T) :
    ThresholdGate m' T g := by
  obtain ⟨w, neg, θ, hw, e⟩ := hg
  rw [show g = _ from funext e]
  exact .of_card (by simpa using hm) (fun i => h (hw i)) h0 neg θ

theorem ThresholdGate.idle (h0 : (fun _ => 0) ∈ S) : ∃ g, ThresholdGate m S g :=
  ⟨_, fun _ _ => 0, 0, 0, fun _ => h0, fun _ => rfl⟩

end Gate

/-- A single threshold gate forms a depth-one circuit. -/
theorem ThresholdGate.hasThr {g : α → F2} (h : ThresholdGate (m + 1) (inputs α) g) : HasThr g 1 (m + 1) :=
  ⟨_, Layers.start.layer (fun _ => g) fun _ => h, fun _ => .inr ⟨0, rfl⟩⟩

theorem HasThr.mono {f : α → β} (h : HasThr f d s) (hd : d ≤ d') (hs : s ≤ s') : HasThr f d' s' := by
  obtain ⟨S, hS, hf⟩ := h
  obtain ⟨T, hT, hST⟩ := (hS.with_input (const_mem_inputs 0)).pad (G' := ThresholdGate s')
    (fun _ _ _ h hg => hg.2.mono hs h (h hg.1)) (fun T h => ThresholdGate.idle (h (const_mem_inputs 0))) hs hd
  exact ⟨T, hT, fun j => hST (hf j)⟩

theorem HasThr.congr {f g : α → β} (h : HasThr f d s) (e : ∀ x, g x = f x) : HasThr g d s := funext e ▸ h
theorem IsProj.hasThr {f : α → β} (h : IsProj f) : HasThr f d s :=
  HasThr.mono (d := 0) (s := s) ⟨_, .start, h⟩ (Nat.zero_le _) le_rfl

theorem HasThr.comp {g : β → γ} {f : α → β} (hg : HasThr g d s) (hf : HasThr f d' s) :
    HasThr (fun x => g (f x)) (d + d') s := by
  obtain ⟨S, hS, hg⟩ := hg
  obtain ⟨T, hT, hf⟩ := hf
  obtain ⟨U, hU, -, h⟩ := hS.stack f id (fun _ => subset_rfl) monotone_id (fun _ _ _ h hg => hg.pullback f h) hT
    fun _ => comp_mem_of_mem_inputs hf fun c => hT.subset (const_mem_inputs c)
  exact ⟨U, hU, fun j => h _ (hg j)⟩

theorem HasThr.comp_proj {g : β → γ} {f : α → β} (hg : HasThr g d s) (hf : IsProj f) :
    HasThr (fun x => g (f x)) d s := hg.comp (d' := 0) hf.hasThr
theorem HasThr.prodMk {f : α → β} {g : α → γ} (hf : HasThr f d s) (hg : HasThr g d s') :
    HasThr (fun x => (f x, g x)) d (s + s') := by
  obtain ⟨S, hS, hf⟩ := hf
  obtain ⟨T, hT, hg⟩ := hg
  obtain ⟨U, hU, h1, h2⟩ := (hS.with_input (const_mem_inputs 0)).union (G := ThresholdGate (s + s'))
    (fun _ _ _ h hg => hg.2.mono (Nat.le_add_right _ _) h (h hg.1))
    (fun _ _ _ h hg => hg.2.mono (Nat.le_add_left _ _) h (h hg.1)) (hT.with_input (const_mem_inputs 0))
  exact ⟨U, hU, by rintro (j | j); exacts [h1 (hf j), h2 (hg j)]⟩

theorem HasThr.pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, HasThr (fun x => f x i) d s) : HasThr f d (Fintype.card ι * s) := by
  choose S hS hf using h
  obtain ⟨U, hU, h⟩ := Layers.parallel (G := ThresholdGate (Fintype.card ι * s))
    (fun i _ _ _ h hg => hg.2.mono (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨i⟩)) h (h hg.1))
    fun i => (hS i).with_input (const_mem_inputs 0)
  exact ⟨U, by simpa using hU, fun j => h j.1 (hf j.1 j.2)⟩

/-- A symmetric function, that is a function of the number of ones, written as a threshold of thresholds: the
`k`-th pair of literals contains two 1s if the input has exactly `k` ones and `φ k = 1`, and one 1 otherwise. -/
theorem symm_eq_threshold {ι : Type} [Fintype ι] (φ : ℕ → F2) (x : ι → F2) :
    φ (Finset.univ.filter fun i => x i = 1).card =
      threshold (ι := Fin (Fintype.card ι + 1) ⊕ Fin (Fintype.card ι + 1)) (Sum.elim 0 1) (Fintype.card ι + 2)
        (Sum.elim (fun k => threshold 0 k.castSucc x)
          fun k => threshold 0 (if φ k = 1 then k.succ else k.castSucc : Fin _) x) := by
  set n := Fintype.card ι
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), (Finset.univ.filter fun i => x i = 1).card = c :=
    ⟨⟨_, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩, rfl⟩
  have htx (k : ℕ) : threshold 0 k x = if k ≤ c then 1 else 0 := by simp [threshold, hc]
  have pair (k : Fin (n + 1)) : ((if threshold 0 k.castSucc x + 0 = 1 then 1 else 0) +
      if threshold 0 (if φ k = 1 then k.succ else k.castSucc : Fin _) x + 1 = 1 then 1 else 0) =
      1 + if k = c then (if φ c = 1 then 1 else 0) else 0 := by
    rcases lt_trichotomy (k : ℕ) c with h | h | h
    · by_cases hφ : φ k = 1 <;> simp [htx, hφ, Fin.ext_iff, h.le, h.ne, Nat.succ_le_of_lt h]
    · by_cases hφ : φ c = 1 <;> simp [htx, hφ, Fin.ext_iff, h]
    · by_cases hφ : φ k = 1 <;> simp [htx, hφ, Fin.ext_iff, h.not_ge, h.ne', (Nat.lt_succ_of_lt h).not_ge]
  rw [hc, threshold, Finset.card_filter, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine .trans ?_ (congrArg (if n + 2 ≤ · then (1 : F2) else 0) (Finset.sum_congr rfl fun k _ => pair k)).symm
  rcases F2.eq_zero_or_one (φ c) with h | h <;> simp [Finset.sum_add_distrib, h]

/-- Symmetric functions: two layers compute every function of the number of ones. -/
theorem HasThr.symm {ι : Type} [Fintype ι] (φ : ℕ → F2) :
    HasThr (fun x : ι → F2 => φ (Finset.univ.filter fun i => x i = 1).card) 2 (2 * Fintype.card ι + 2) := by
  set n := Fintype.card ι with hn
  have h0 : (fun _ => 0) ∈ inputs (ι → F2) := const_mem_inputs 0
  -- the first layer consists of the gates testing for at least k ones
  let t : ℕ → (ι → F2) → F2 := fun k x => threshold 0 k x
  obtain ⟨T, hT, hT0, ht⟩ := Layers.start.layer_of_card_le (G := ThresholdGate (2 * n + 2)) (n := 2 * n + 2)
    (κ := Fin (n + 2)) (by simp; omega) (fun k => t k)
    (fun k => .of_card (by omega) (fun i => IsProj.apply (δ := fun _ => F2) i ()) h0 0 k) (ThresholdGate.idle h0)
  -- the second layer is a single gate that reads pairs of literals
  let next : Fin (n + 1) → Fin (n + 2) := fun k => if φ k = 1 then k.succ else k.castSucc
  have gate := ThresholdGate.of_card (m := 2 * n + 2) (κ := Fin (n + 1) ⊕ Fin (n + 1)) (by simp; omega)
    (w := Sum.elim (fun k => t k.castSucc) fun k => t (next k)) (by rintro (k | k) <;> exact ht _) (hT0 h0)
    (Sum.elim 0 1) (n + 2)
  obtain ⟨U, hU, -, hg⟩ := hT.layer_of_card_le (κ := Unit) (by simp) _ (fun _ => gate) ⟨_, gate⟩
  refine ⟨U, hU, fun _ => ?_⟩
  convert hg () using 2 with x
  exact (symm_eq_threshold φ x).trans (congrArg _ (funext fun i => by cases i <;> rfl))

theorem IsAffine.hasThr {f : α → β} (h : IsAffine f) : HasThr f 2 ((len β + 1) * (2 * len α + 4)) := by
  have one (j : Idx β) : HasThr (fun x => Bits.bit j (f x)) 2 (2 * len α + 2) := by
    obtain ⟨c, a, e⟩ := (isAffine_iff (f := fun x => Bits.bit j (f x))).1 fun _ => h j
    have terms : IsProj fun x i => a i * Bits.bit i x := by fun_prop
    exact card_idx (α := α) ▸ ((HasThr.symm fun k => c + k).comp_proj terms).congr fun x => by rw [e, F2.sum_eq_card]
  obtain ⟨S, hS, hf⟩ := (HasThr.pi (f := fun x j => Bits.bit j (f x)) one).mono le_rfl
    (card_idx.trans_le (Nat.le_succ _) |> (Nat.mul_le_mul · (Nat.add_le_add_left (by decide : 2 ≤ 4) _)))
  exact ⟨S, hS, fun j => hf ⟨j, ()⟩⟩

theorem hasThr_iff {f : α → β} : HasThr f d s ↔ ∃ g : Fin d → Fin s → α → F2,
    (∀ l i, ThresholdGate s (inputs α ∪ {w | ∃ l' < l, ∃ i', w = g l' i'}) (g l i)) ∧
      ∀ j, (fun x => bit j (f x)) ∈ inputs α ∪ {w | ∃ l i, w = g l i} := by
  constructor
  · rintro ⟨S, hS, hf⟩
    obtain ⟨g, hg, rfl⟩ := layers_iff.1 hS
    exact ⟨g, hg, hf⟩
  · exact fun ⟨g, hg, hf⟩ => ⟨_, layers_iff.2 ⟨g, hg, rfl⟩, hf⟩

end Pke
