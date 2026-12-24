import Vrf.Vole.Proof.Hide.VeilLean
/-! # From the seeds to the spread of points -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function Gadget Shape Vrf.Ahead
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
abbrev Shape.Raw (S : Shape) := (x : Σ i, Idx (S.n i)) → S.Tape x.1
def Shape.tapes (c : S.Chal) (hidden : Fin S.τ → S.Com) (τ : S.Raw) : S.Tapes :=
  fun i j => if j = part c i then (hidden i, 0, 0) else τ ⟨i, j⟩
def leafTable (τ : S.Raw) : (z : Pt R X) → z.Ans
  | .leaf _ i j _ => τ ⟨i, j⟩
  | _ => Classical.arbitrary _
variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {short : S.Chal → Prop} {opening : S.Chal → PMF T.Open}
theorem opened_law {e C sa co} (σ c s hidden) {H : Tab (Pt.Ans (R := R) (X := X))} (hH : ∀ i j s, H (.leaf σ i j s) = none) (φ) :
    mean (lawWith (ro Pt.law) ((hashed T e C sa co).opened σ c s hidden) H) φ = mean (U S.Raw) fun τ =>
      φ (tapes c hidden τ, noted (leafTable τ) ((hashed T e C sa co).opened σ c s hidden) H) := by
  let uses : Pt R X → Set (Σ i, Idx (S.n i)) := fun | .leaf _ i j _ => {⟨i, j⟩} | _ => ∅
  have sp : Spots (fun z => ∃ i j s, z = .leaf σ i j s) uses ((hashed T e C sa co).opened σ c s hidden) _ :=
    spots_map _ (spots_allD (C := fun y => {y}) (fun y => by
      split
      · trivial
      · exact spots_call ⟨_, _, _, rfl⟩ ⟨_, rfl⟩ subset_rfl) fun _ _ => by simp)
  rw [sp.law Pt.law leafTable (by rintro _ x y ⟨i, j, s, rfl⟩ h; exact h _ rfl) (by
    rintro _ ⟨i, j, s, rfl⟩
    refine (ext_mean fun φ => ?_).trans (law_of_U _).symm
    rw [mean_map, ← U_mix {⟨i, j⟩}, ← mean_const (U S.Raw) (mean (U _) φ)]
    refine congrArg _ (funext fun x => ?_)
    rw [← U_equiv (Equiv.piSplitAt (⟨i, j⟩ : Σ i, Idx (S.n i)) fun x => S.Tape x.1).symm, U_prod]
    simp [leafTable]) (by rintro _ ⟨i, j, s, rfl⟩ - -; exact hH ..)]
  refine congrArg _ (funext fun τ => ?_)
  congr 2; funext i j
  simp only [Ops.opened, val_map, val_allD, val_ite, tapes]; rfl
theorem opened_called {e C sa co g σ c s hidden z} (h : called g ((hashed T e C sa co).opened σ c s hidden) z) :
    ∃ i j, j ≠ part c i ∧ z = .leaf σ i j (s i j) := by
  simp only [Ops.opened, called_map, called_allD, called_ite] at h
  obtain ⟨y, h⟩ := h
  split at h
  · exact h.elim
  · next n => exact ⟨_, _, n, (called_call _).1 h⟩
/-- A change D of the opened leaves' strings moves a label by the cut of a sum of the D. -/
theorem label_shift {s s' : S.Leaves S.Seed} {t t' : S.Tapes} {c : S.Chal} (D : S.Leaves (Bits S.Wit))
    (h : ∀ i j, j ≠ part c i → (share s' t' i j).1 = (share s t i j).1 + D i j) (fix : S.Fix) (k : S.E) :
    label (corrected (rows s' t' c) fix c) k = label (corrected (rows s t c) fix c) k +
      S.cut (∑ p, S.g k p • ∑ j with j p.1.2 ≠ c p, D p.1.1 j) := by
  simp only [label, ← map_add, ← sum_add_distrib, ← smul_add]
  refine congrArg _ (sum_congr rfl fun p _ => congrArg _ ?_)
  have sl : spot c p.1 = c p := by simp [spot, join, p.2]
  simp only [corrected, dif_pos p.2, rows, Prod.fst_sum, sl]
  rw [add_right_comm, ← sum_add_distrib]
  exact congrArg (· + _) (sum_congr rfl fun j hj => h _ _ fun e => (mem_filter.1 hj).2 (by rw [e]; exact sl))
theorem exists_one {G : Gadget} {x : G.Chal} (h : x ≠ 0) : ∃ p, x p = 1 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  exact ⟨p, (F2_cases _).resolve_left hp⟩

variable (Y : Veil T short opening)
theorem Veil.spread_of {ε ε' : ℝ≥0∞} (h2 : 2 * ε' ≤ ε) (h : ∀ σ w c, short c → ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω)
    (I : Ω → Pt R X → Prop) (s : Ω → S.Leaves S.Seed) (N : Ω → Tab (Pt.Ans (R := R) (X := X))),
    (∀ z (H : Prop → Option (S.Leaves S.Seed) × Tab Pt.Ans → ℝ≥0∞), (mean (opening c) fun o => mean (unif Y.Rest) fun u =>
      mean (lawWith (ro Pt.law) (T.regrow σ c o) fun _ => none) (H (Y.inTree σ w c o u z))) =
        mean (U Ω) fun ω => H (I ω z) (some (s ω), N ω)) ∧
    (∀ ω z, N ω z ≠ none → ∃ p s, z = .node σ p s) ∧ (∀ ω t k l, ¬ I ω (.label σ t k l)) ∧
    (∀ z, mean (U Ω) (fun ω => ind (N ω z ≠ none ∨ I ω z ∨ ∃ i j, j ≠ part c i ∧ z = .leaf σ i j (s ω i j))) ≤ ε) ∧
    ∀ hidden fix k l, mean (U Ω) (fun ω => mean (U S.Raw) fun τ =>
      ind (label (corrected (rows (s ω) (tapes c hidden τ) c) fix c) k = l)) ≤ ε') : Y.Spread ε := by
  intro e sa co σ w c z hc O
  obtain ⟨Ω, _, _, I, s, N, rep, hN, hI, tree, lab⟩ := h σ w c hc
  simp only [mean_comm (unif Y.Rest) (unif S.Draws)]
  rw [mean_comm]
  refine mean_le _ fun d _ => ?_
  simp only [mean_lawWith_seq, mean_lawWith_map]
  refine (rep z fun P r => mean (lawWith (ro Pt.law) (O.opened σ c (r.1.getD default) d.2.2.1) r.2) fun r' =>
    let l := label (corrected (rows (r.1.getD default) r'.1 c) d.1 c)
    ind (r'.2 z ≠ none ∨ P ∨ ∃ t k, z = .label σ t k (l k) ∨ z = .label σ t k (l k + S.cut w))).trans_le ?_
  have (ω : Ω) := fun φ => opened_law (T := T) (e := e) (C := digests R X) (sa := sa) (co := co) σ c (s ω) d.2.2.1 (H := N ω)
    (fun i j s => not_not.1 fun h => by obtain ⟨_, _, h⟩ := hN ω _ h; cases h) φ
  simp only [Option.getD_some, O, this, noted_ne]
  by_cases hz : ∃ t k l, z = .label σ t k l
  · obtain ⟨t, k, l, rfl⟩ := hz
    refine le_trans ?_ (h2.trans' ((add_le_add (lab d.2.2.1 d.1 k l) (lab d.2.2.1 d.1 k (l + S.cut w))).trans_eq (two_mul _).symm))
    rw [← mean_add]
    refine mean_mono _ fun ω _ => ?_
    rw [← mean_add]
    refine mean_mono _ fun τ _ => le_trans (ind_mono ?_) (ind_or_le _ _)
    rintro ((h | h) | h | ⟨_, _, h | h⟩)
    · obtain ⟨_, _, _, h⟩ := opened_called h; cases h
    · obtain ⟨_, _, h⟩ := hN _ _ h; cases h
    · exact (hI _ _ _ _ h).elim
    · cases h; exact .inl rfl
    · cases h; exact .inr (by rw [add_assoc, add_self2, add_zero])
  · refine le_trans (mean_mono _ fun ω _ => mean_le _ fun τ _ => ind_mono ?_) (tree z)
    rintro ((h | h) | h | ⟨_, _, h | h⟩)
    exacts [.inr (.inr (opened_called h)), .inl h, .inr (.inl h), (hz ⟨_, _, _, h⟩).elim, (hz ⟨_, _, _, h⟩).elim]
theorem Veil.not_label {σ w c o u σ' t k l} : ¬ Y.inTree σ w c o u (.label σ' t k l) := by
  rintro (h | ⟨_, h⟩)
  · obtain ⟨_, _, h, -⟩ := Y.nodes_at _ _ _ _ _ _ h; cases h
  · cases h
end Vrf.Vole
