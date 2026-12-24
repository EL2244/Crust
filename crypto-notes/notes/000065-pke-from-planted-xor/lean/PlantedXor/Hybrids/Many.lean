import PlantedXor.Hybrids.Basic

/-! # Replacing polynomially many things, one at a time -/

noncomputable section
namespace PlantedXor.Hybrid
open Complexity Cryptography Filter Finset

variable {D : ℕ} {α : Type} [Setting D α] {X Y J : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (J a)]

/-- A moment in a pass through `J` in order of rank: the elements that have been treated, and the next one. -/
abbrev Moment {J : Type} (rank : J → ℕ) : Type := {p : Finset J × J // p.2 ∉ p.1 ∧ ∀ j, rank j < rank p.2 → j ∈ p.1}

/-- A hybrid argument over the elements of `J`, in order of rank. -/
theorem one_by_one [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)] (hJ : Listed code J) (rank : ∀ a, J a → ℕ)
    (hrank : Fast rank) (H : ∀ a, X a → Finset (J a) → Law (Y a))
    (step : Hybrid (fun a (p : X a × Moment (rank a)) => H a p.1 p.2.1.1) fun a p => H a p.1 (insert p.2.1.2 p.2.1.1)) :
    Hybrid (fun a x => H a x ∅) fun a x => H a x univ := by
  obtain ⟨φ, hφ, hφ', mono⟩ := hJ.exists_equivFin_rank hrank
  have step' := step.comap (fun a (p : X a × Fin (Fintype.card (J a))) =>
    (p.1, ⟨(univ.filter fun j => (φ a j).val < p.2.val, (φ a).symm p.2), by simp,
      fun j lt => by simpa using mono a _ _ lt⟩))
    (by
      have number := hφ.unlam
      have element := hφ'.unlam
      fast)
  refine (chain (n := fun a => Fintype.card (J a)) (fun a x i => H a x (univ.filter fun j => (φ a j).val < i)) (by ptime)
    (step'.congr (fun _ _ => rfl) fun a p => congrArg _ ?_)).congr (fun a x => congrArg _ ?_) fun a x => congrArg _ ?_
  · ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Equiv.eq_symm_apply, Fin.ext_iff]
    omega
  · simp
  · simp

/-- Independent samples can all be replaced. -/
theorem pi [∀ a, Finite (J a)] {K K' : ∀ a, X a → J a → Law (Y a)} (hJ : Listed code J)
    (h : Hybrid (fun a (p : X a × J a) => K a p.1 p.2) fun a p => K' a p.1 p.2) (hK : Sampled₂ K := by fast)
    (hK' : Sampled₂ K' := by fast) : Hybrid (fun a x => Law.pi (K a x)) fun a x => Law.pi (K' a x) := by
  classical
  let _ := fun a => Fintype.ofFinite (J a)
  refine (one_by_one hJ (fun _ _ => 0) (PTime.const 0)
    (fun a x U => Law.pi fun j => if j ∈ U then K' a x j else K a x j) ?_).congr (by simp) (by simp)
  refine h.reduce (fun a p => Law.pi fun j => if j ∈ p.2.1.1 then K' a p.1 j else K a p.1 j)
    (fun _ p _ => (p.1, p.2.1.2)) (fun _ p z y => .pure (Function.update z p.2.1.2 y))
    (.of_forall fun a p => ?_) (.of_forall fun a p => ?_)
  all_goals
    refine Eq.trans (congrArg Law.pi (funext fun j => ?_)) (Law.pi_update _ p.2.1.2 _)
    by_cases eq : j = p.2.1.2
    · simp [eq, p.2.2.1]
    · simp [eq]

theorem iid [∀ a, Finite (J a)] {K K' : ∀ a, X a → Law (Y a)} (h : Hybrid K K') (hJ : Listed code J)
    (hK : Sampled K := by fast) (hK' : Sampled K' := by fast) :
    Hybrid (fun a x => (K a x).iid (J a)) fun a x => (K' a x).iid (J a) :=
  pi (K := fun a x _ => K a x) (K' := fun a x _ => K' a x) hJ (h.comap fun a (p : X a × J a) => p.1)

/-- If one sample of `K T` looks like one of `K' T` beside `T`, then so do many, for the same `T`. -/
theorem iid_given [∀ a, Fintype (J a)] {ρ : ∀ a, Law (X a)} (K K' : ∀ a, X a → Law (Y a))
    (h : (fun a => (ρ a).bind fun T => (K a T).map fun y => (T, y)) ≈ₕ
      fun a => (ρ a).bind fun T => (K' a T).map fun y => (T, y))
    (hJ : Listed code J := by fast) (hK : Sampled K := by fast) (hK' : Sampled K' := by fast) :
    (fun a => (ρ a).bind fun T => ((K a T).iid (J a)).map fun y => (T, y)) ≈ₕ
      fun a => (ρ a).bind fun T => ((K' a T).iid (J a)).map fun y => (T, y) := by
  classical
  refine (one_by_one hJ (fun _ _ => 0) (PTime.const 0) (fun a (_ : Unit) U => (ρ a).bind fun T =>
    (Law.pi fun j => if j ∈ U then K' a T else K a T).map fun y => (T, y)) ?_).congr (by simp) (by simp)
  have resample {a} (T : X a) (μ μ' : J a → Law (Y a)) (j : J a) (ν : Law (Y a)) (eq : ∀ i, μ' i = Function.update μ j ν i) :
      ((Law.pi μ').map fun y => (T, y)) = ν.bind fun y => (Law.pi μ).map fun z => (T, Function.update z j y) := by
    rw [funext eq, Law.pi_update]
    exact Law.bind_comm (Law.pi μ) ν fun z y => .pure (T, Function.update z j y)
  refine use h (fun a p y => (Law.pi fun j => if j ∈ p.2.1.1 then K' a y.1 else K a y.1).map
    fun z => (y.1, Function.update z p.2.1.2 y.2)) (.of_forall fun a p => ?_) (.of_forall fun a p => ?_)
  all_goals
    simp only [Law.bind_bind, Law.map_bind]
    refine Law.bind_congr _ fun T => resample T _ _ _ _ fun j => ?_
    by_cases eq : j = p.2.1.2
    · simp [eq, p.2.2.1]
    · simp [eq]

end PlantedXor.Hybrid
