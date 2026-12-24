import Vrf.Lattice.Proof.Altered.Plan
/-! # The uniform key, one part at a time -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Streams Unpred
open scoped ENNReal
variable {α β γ ι : Type} {k ρ : ℝ≥0∞}

theorem peel2 {p : PMF α} {p' : PMF β} {G : α → β → ℝ≥0∞} (h : ∀ b, mean p (G · b) ≤ k) : mean p (fun a => mean p' (G a)) ≤ k :=
  (mean_comm ..).trans_le (mean_le _ fun b _ => h b)
theorem peel3 {p : PMF α} {p' : PMF β} {p'' : PMF γ} {G : α → β → γ → ℝ≥0∞} (h : ∀ c, mean p (fun a => mean p' (G a · c)) ≤ k) :
    mean p (fun a => mean p' fun b => mean p'' (G a b)) ≤ k :=
  (mean_congr _ fun _ _ => mean_comm ..).trans_le (peel2 h)
theorem union_le [Fintype ι] {p : PMF α} {E : ι → α → Prop} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ ρ) :
    mean p (fun a => ind (∃ i, E i a)) ≤ Fintype.card ι * ρ := by
  simpa using (mean_ind_exists_le Finset.univ p E).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem union_le₂ [Fintype ι] {p : PMF α} {p' : PMF β} {E : ι → α → β → Prop}
    (h : ∀ i, mean p (fun a => mean p' fun b => ind (E i a b)) ≤ ρ) :
    mean p (fun a => mean p' fun b => ind (∃ i, E i a b)) ≤ Fintype.card ι * ρ := by
  simpa using union_le (p := p.bind fun a => p'.map (a, ·)) (E := fun i u => E i u.1 u.2) fun i => by simpa using h i

variable {P : Params} [NeZero P.q] {g : Head P × Binding P → ℝ≥0∞}
theorem mean_keys : mean (keys P) g = mean (sharedLaw P) fun A => mean (uniformT P.L1.q _ _) fun t1 =>
    mean (uniformT P.L2.q _ _) fun t2 => mean (uniformT P.q _ _) fun t3 => mean (uniformT P.q _ _) fun t4 =>
    mean (uniformT P.q _ _) fun t5 => mean (uniformT P.q _ _) fun t6 => mean (bindingLaw P) fun A7 => mean (uniformT P.q _ _) fun t7 =>
      g (⟨⟨t1, A.A1⟩, ⟨t2, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩, ⟨t7, A7⟩) := by
  simp only [keys, uniformHead, mean_bind', mean_bind, mean_pure']
theorem keys_t7 (h : ∀ K A, mean (uniformT P.q 1 P.bind) (fun t => g (K, ⟨t, A⟩)) ≤ k) : mean (keys P) g ≤ k := by
  rw [mean_keys]; iterate 8 refine mean_le _ fun _ _ => ?_
  exact h _ _
theorem keys7 (h : ∀ K t, mean (matLaw P.stream P.q 1 P.bind P.n6) (fun A => g (K, ⟨t, A⟩)) ≤ k) : mean (keys P) g ≤ k := by
  rw [mean_keys]; iterate 7 refine mean_le _ fun _ _ => ?_
  exact peel2 (h _)
variable (R : Redraw)
include R
theorem keys1 (h : ∀ (K : Head P) K7, mean (matLaw P.stream P.L1.q _ _ _) (fun A => mean (uniformT P.L1.q _ _) fun t =>
    g ({ K with K1 := ⟨t, A⟩ }, K7)) ≤ k) : mean (keys P) g ≤ k := by
  rw [mean_keys, (R P).1]
  refine mean_le _ fun A _ => peel3 fun t2 => peel3 fun t3 => peel3 fun t4 => peel3 fun t5 => peel3 fun t6 => peel3 fun A7 =>
    peel3 fun t7 => h ⟨⟨0, A.A1⟩, ⟨t2, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩ _
theorem keys2 (h : ∀ (K : Head P) K7, mean (matLaw P.stream P.L2.q _ _ _) (fun A => mean (uniformT P.L2.q _ _) fun t =>
    g ({ K with K2 := ⟨t, A⟩ }, K7)) ≤ k) : mean (keys P) g ≤ k := by
  rw [mean_keys, (R P).2.1]
  refine mean_le _ fun A _ => peel2 fun t1 => peel3 fun t3 => peel3 fun t4 => peel3 fun t5 => peel3 fun t6 => peel3 fun A7 =>
    peel3 fun t7 => h ⟨⟨t1, A.A1⟩, ⟨0, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩ _
theorem keys3 (h : ∀ (K : Head P) K7, mean (matLaw P.stream P.q _ _ _) (fun A => g ({ K with K3 := ⟨K.K3.t, A⟩ }, K7)) ≤ k) :
    mean (keys P) g ≤ k := by
  rw [mean_keys, (R P).2.2.1]
  exact mean_le _ fun A _ => peel2 fun t1 => peel2 fun t2 => peel2 fun t3 => peel2 fun t4 => peel2 fun t5 => peel2 fun t6 =>
    peel2 fun _ => peel2 fun _ => h ⟨⟨t1, A.A1⟩, ⟨t2, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩ _
theorem keys4 (h : ∀ (K : Head P) K7, mean (matLaw P.stream P.q _ _ _) (fun A => g ({ K with K4 := ⟨K.K4.t, A⟩ }, K7)) ≤ k) :
    mean (keys P) g ≤ k := by
  rw [mean_keys, (R P).2.2.2.1]
  exact mean_le _ fun A _ => peel2 fun t1 => peel2 fun t2 => peel2 fun t3 => peel2 fun t4 => peel2 fun t5 => peel2 fun t6 =>
    peel2 fun _ => peel2 fun _ => h ⟨⟨t1, A.A1⟩, ⟨t2, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩ _
theorem keys5 (h : ∀ (K : Head P) K7, mean (matLaw P.stream P.q _ _ _) (fun A => g ({ K with K5 := ⟨K.K5.t, A⟩ }, K7)) ≤ k) :
    mean (keys P) g ≤ k := by
  rw [mean_keys, (R P).2.2.2.2.1]
  exact mean_le _ fun A _ => peel2 fun t1 => peel2 fun t2 => peel2 fun t3 => peel2 fun t4 => peel2 fun t5 => peel2 fun t6 =>
    peel2 fun _ => peel2 fun _ => h ⟨⟨t1, A.A1⟩, ⟨t2, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩ _
theorem keys6 (h : ∀ (K : Head P) K7, mean (matLaw P.stream P.q _ _ _) (fun A => g ({ K with K6 := ⟨K.K6.t, A⟩ }, K7)) ≤ k) :
    mean (keys P) g ≤ k := by
  rw [mean_keys, (R P).2.2.2.2.2]
  exact mean_le _ fun A _ => peel2 fun t1 => peel2 fun t2 => peel2 fun t3 => peel2 fun t4 => peel2 fun t5 => peel2 fun t6 =>
    peel2 fun _ => peel2 fun _ => h ⟨⟨t1, A.A1⟩, ⟨t2, A.A2⟩, ⟨t3, A.A3⟩, ⟨t4, A.A4⟩, ⟨t5, A.A5⟩, ⟨t6, A.A6⟩⟩ _
end Vrf.Lattice.Altered
