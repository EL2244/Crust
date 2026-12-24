import Garbling.Blind.Decoupling.Crowd

/-!
# The learner treats all seats alike

Exchanging two unopened views of a party changes neither the law of the sample nor the record. So, given the record, the
real views and the decoys are interchangeable. This is the symmetry that the paper describes before Lemma A.8.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical

variable {K : Crowd} {t : ℕ} {ω : K.Sample} {k l : K.Seat}

/-- The sample in which two views have changed seats. -/
def swap (k l : K.Seat) (ω : K.Sample) : K.Sample := (fun i => ω.1 (Equiv.swap k l i), ω.2)

theorem map_swap (party : k.1 = l.1) : K.sample.map (swap k l) = K.sample := by
  have same : (K.views.map fun v i => v (Equiv.swap k l i)) = K.views := by
    rw [Law.pi_map_comp (fun k : K.Seat => K.law k.1) (Equiv.swap k l).injective]
    exact congrArg Law.pi (funext fun i => congrArg K.law (Equiv.apply_swap_eq_self party i))
  exact congrArg (·.prod K.table) same

theorem lists_swap : K.Lists (swap k l ω).1 = K.Lists ω.1 := by
  funext q a
  exact propext ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨Equiv.swap k l i, by simpa [swap] using h⟩⟩

theorem swap_of_ne {i : K.Seat} (hk : i ≠ k) (hl : i ≠ l) : (swap k l ω).1 i = ω.1 i :=
  congrArg ω.1 (Equiv.swap_apply_of_ne_of_ne hk hl)

@[simp] theorem swap_left : (swap k l ω).1 k = ω.1 l := congrArg ω.1 (Equiv.swap_apply_left k l)

theorem record_swap (hk : ¬K.IsOpen t k) (hl : ¬K.IsOpen t l) : K.record t (swap k l ω) = K.record t ω :=
  record_congr lists_swap (fun _ h => swap_of_ne (fun e => hk (e ▸ h)) fun e => hl (e ▸ h)) fun _ _ => rfl

/-- Given the record, all the unopened views of a party have the same law. -/
theorem cond_map_seat (closed : ¬K.IsOpen t k) :
    ((K.sample.cond (K.record t · = K.record t ω)).map fun ω => ω.1 k) = (K.record t ω).posterior k.1 := by
  have h := Law.cond_map K.sample (swap k (K.real k.1)) (K.record t · = K.record t ω)
  simp only [map_swap (k := k) (l := K.real k.1) rfl, record_swap closed not_isOpen_watched] at h
  rw [posterior_record]
  refine (congrArg (·.map fun ω : K.Sample => ω.1 k) h).trans ?_
  simp only [Law.map_map, swap_left]

/-- The record with a sample from its posterior has the same law as the record with the real view. -/
theorem ex_posterior (t : ℕ) (p : Party) (φ : K.Record → K.View → ℝ) :
    (K.sample.ex fun ω => ((K.record t ω).posterior p).ex (φ (K.record t ω))) =
      K.sample.ex fun ω => φ (K.record t ω) (ω.1 (K.real p)) := by
  simp only [posterior_record]
  exact K.sample.ex_ex_cond (K.record t) fun R ω => φ R (ω.1 (K.real p))

theorem mem_support_seat (h : ω ∈ K.sample.support) (k : K.Seat) : ω.1 k ∈ (K.law k.1).support :=
  Law.mem_support_pi.1 (Law.mem_support_prod.1 h).1 k

theorem support_posterior {R : K.Record} {p : Party} {w : K.View} (h : w ∈ (R.posterior p).support) :
    w ∈ (K.law p).support := by
  obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 h
  have possible : ω ∈ K.sample.support := Law.support_cond_subset K.sample R.fits hω
  exact mem_support_seat possible (K.real p)

theorem ex_seat (k : K.Seat) (φ : K.View → ℝ) : (K.sample.ex fun ω => φ (ω.1 k)) = (K.law k.1).ex φ := by
  simp only [Law.ex_prod, Law.ex_const]
  exact Law.ex_pi_apply (fun k : K.Seat => K.law k.1) k φ

end Garbling.Blind.Crowd
