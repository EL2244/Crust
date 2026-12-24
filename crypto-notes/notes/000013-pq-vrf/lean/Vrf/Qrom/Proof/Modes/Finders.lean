import Vrf.Qrom.Proof.Modes.Ideal
import Vrf.Qrom.Plant
import Quantum.Lift.Proof.Mixture
import Quantum.Proof.BuiltSame
/-! # From keyed calls to the finders -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal
variable {K Ky Hv Us T Z G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type} (F : Mode M Ky Hv) (Q : ℕ) (home : Us → Z)
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky] [Nonempty Ky] [Fintype Hv] [Nonempty Hv]
  [Fintype Us] (test : Option (Us → Ky) → (x : T) → U x) (ρ : (x : G) → PMF (RG x))

theorem shared_step {γ : ℝ} (hγ : ∀ v v' y', Core.mass (unif (M (F.key v)))
    {y | ∃ k k', (⟨F.key v, y - F.lam v k⟩ : Sigma M) = ⟨F.key v', y' - F.lam v' k'⟩} ≤ γ) (e : List (Entry F Us Z)) {n : ℕ}
    (c : Fin n → Us × Z) (v : Fin n → Hv) (len : e.length + n ≤ Q) :
    mean (unif _) (fun y => ind (Shared F (e ++ fresh F c v y))) ≤ ind (Shared F e) + n * (Q * .ofReal γ) := by
  let ent (y : ∀ i, M (F.key (v i))) (i : Fin n) : Entry F Us Z := ⟨((c i).1, (c i).2, v i), y i⟩
  let hit (y) (i : Fin n) := ∃ x ∈ e ++ fresh F c v y, tag F x ≠ c i ∧ ∃ k k', output F (ent y i) k = output F x k'
  refine le_trans (Common.mean_mono _ fun y _ => (ind_mono (p' := Shared F e ∨ ∃ i ∈ Finset.univ, hit y i) ?_).trans
    ((ind_or_le _ _).trans (add_le_add_right (ind_exists_mem_le _ _) _))) ?_
  · rintro ⟨x, hx, x', hx', ne, k, k', eq⟩
    rcases List.mem_append.1 hx with a | a
    · rcases List.mem_append.1 hx' with b | b
      · exact .inl ⟨x, a, x', b, ne, k, k', eq⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 b
        exact .inr ⟨j, Finset.mem_univ _, x, hx, ne, k', k, eq.symm⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 a
      exact .inr ⟨j, Finset.mem_univ _, x', hx', ne.symm, k, k', eq⟩
  rw [Common.mean_add, Common.mean_const, Common.mean_sum]
  refine add_le_add_right ((Finset.sum_le_card_nsmul _ _ ((Q : ℝ≥0∞) * ENNReal.ofReal γ) fun i _ => ?_).trans (by simp)) _
  rw [unif_update i]
  refine Common.mean_le _ fun y _ => le_trans (Common.mean_mono _ fun a _ => (ind_mono ?_).trans (ind_list (e ++ fresh F c v y) fun x =>
    ∃ k k', (⟨F.key (v i), a - F.lam (v i) k⟩ : Sigma M) = output F x k')) ?_
  · rintro ⟨x, hx, ne, k, k', eq⟩
    refine ⟨x, ?_, k, k', by simpa [output, ent] using eq⟩
    rcases List.mem_append.1 hx with a | a
    · exact List.mem_append_left _ a
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 a
      have : j ≠ i := fun u => ne (by rw [u]; rfl)
      exact List.mem_append_right _ (List.mem_ofFn.2 ⟨j, by simp [update_of_ne this]⟩)
  · rw [mean_list _ _ fun x (a : M (F.key (v i))) => ind (∃ k k', (⟨F.key (v i), a - F.lam (v i) k⟩ : Sigma M) = output F x k')]
    refine (list_le _ (c := .ofReal γ) fun x _ => ?_).trans (by gcongr; simpa [fresh] using len)
    rw [mean_ind]
    exact (ENNReal.ofReal_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (hγ _ _ x.2))
theorem shared_le {γ : ℝ} (hγ : F.Apart γ) (p : Prog (Ask M Us T Z G) (Ask.Reply Hv U RG) α) :
    run F Q home test ρ p (fun _ e _ => ind ((¬ ∀ v, Surjective (F.z v)) ∧ Shared F e)) ≤ Q * (Q * .ofReal γ) := by
  rcases hγ with h | h
  · simp only [h, implies_true, not_true, false_and, ind_false, run_const, zero_le]
  refine Common.mean_le _ fun P _ => ?_
  rw [mean_lawWith_serve]
  let Ψ (u : List (Entry F Us Z) × Tab (Side Z Hv RG)) := ind (Shared F u.1) + (Q - u.1.length : ℕ) * (Q * ENNReal.ofReal γ)
  refine le_trans (Common.mean_mono _ fun r _ => (ind_mono And.right).trans le_self_add)
    ((mean_lawWith_le_potential (Ψ := Ψ) (fun x u => ?_) p _).trans (by simp [Ψ, Shared]))
  rw [under, Common.mean_map]
  rcases x with _ | _ | _ | ⟨n, c⟩ | x
  iterate 3 exact (Common.mean_pure _ _).le
  · by_cases g : Refused Q home c (u.1.map (·.1))
    · rw [rich_no F Q home test g]; exact (Common.mean_pure _ _).le
    · have len : u.1.length + n ≤ Q := not_lt.1 fun a => g (.inl (by simpa using a))
      rw [rich_yes F Q home test g, mean_lawWith_seq]
      refine Common.mean_le _ fun v _ => (Common.mean_bind _ _ _).le.trans (le_trans (Common.mean_mono _ fun y _ => (Common.mean_pure _ _).le) ?_)
      simp only [Ψ, List.length_append, fresh, List.length_ofFn, mean_add_const]
      refine (add_le_add_left (shared_step F Q h u.1 c v.1 len) _).trans (le_of_eq ?_)
      rw [add_assoc, ← add_mul, ← Nat.cast_add]
      congr 3; omega
  · exact (Common.mean_bind _ _ _).le.trans (Common.mean_le _ fun r _ => (Common.mean_pure _ _).le)
theorem found_nonneg {t} (ok) (X : Set (Fin t → Hv)) (p) : 0 ≤ found (Z := Z) ρ ok X p := Env.pr_nonneg _ _
/-- The chance of a bad log in the ideal game. -/
theorem bad_chance [Inhabited Z] {μ : ℕ} {γ : ℝ} (hμ : 2 ≤ μ) (h3 : ¬ Triple home) (h0 : 0 ≤ γ) (hγ : F.Apart γ)
    (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α) {q d h} (hA : A.Caps Ask.oracle 1 q d h) :
    chance F test ρ Q home false (A.shadow ()) (fun r => Keyed.Bad (unif _) Q (μ / Fintype.card Ky) r.2.1 r.2.2) ≤
      found ρ Injective (F.Crowd (μ + 1)) ((finder F test Q home Injective (F.Crowd (μ + 1)) A).shadow ()) +
      found ρ Injective F.Twin ((finder F test Q home Injective F.Twin A).shadow ()) +
      found ρ (Beside home) (F.Crowd 2) ((finder F test Q home (Beside home) (F.Crowd 2) A).shadow ()) +
      Q ^ 2 * γ + Q * μ / Fintype.card Ky := by
  have f1 := found_nonneg ρ Injective (F.Crowd (μ + 1)) ((finder F test Q home Injective (F.Crowd (μ + 1)) A).shadow ())
  have f2 := found_nonneg ρ Injective F.Twin ((finder F test Q home Injective F.Twin A).shadow ())
  have f3 := found_nonneg ρ (Beside home) (F.Crowd 2) ((finder F test Q home (Beside home) (F.Crowd 2) A).shadow ())
  rw [ideal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((run_mono F Q home test ρ _ fun _ e _ s => bad_le F Q home hμ h3 s.1 s.2.1).trans ?_)
  rw [run_add, run_add, run_add, run_add, run_const, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) f3, ENNReal.ofReal_add f1 f2]
  refine add_le_add (add_le_add (add_le_add (add_le_add (has_le F Q home test ρ _ _ A hA) (has_le F Q home test ρ _ _ A hA))
    (has_le F Q home test ρ _ _ A hA)) ((shared_le F Q home test ρ hγ _).trans (le_of_eq ?_))) (le_of_eq ?_)
  · rw [ENNReal.ofReal_mul (by positivity), sq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  · rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
theorem close_nonneg {δ} (h : F.Close δ) : 0 ≤ δ := ENNReal.toReal_nonneg.trans (h (Classical.arbitrary _))
/-- A point beside a shared home needs a lucky answer. -/
theorem beside_le {δ} (hδ : F.Close δ) (B : Attacker Unit (Z ⊕ G) (Side Z Hv RG) (Fin 2 → Z)) {q d h}
    (hB : B.Caps (fun _ => true) 1 q d h) :
    found ρ (Beside home) (F.Crowd 2) (B.shadow ()) ≤ work q d (h + 2) * ((pairs home).card * δ) := by
  have d0 := close_nonneg F hδ
  have a := luckyAnswers.1 _ _ (Side Z Hv RG) (laws ρ)
    (fun g z => ∃ y, z = .inl y ∧ ∃ p ∈ pairs home, home p.1 ≠ y ∧ ![g (.inl (home p.1)), g (.inl y)] ∈ F.Crowd 2)
    (B.shadow ()) (fun x => hashes x >>= fun v => pure (Beside home x ∧ v ∈ F.Crowd 2)) all 1 q d h 2
    ((pairs home).card * δ) (by positivity) ⟨fun _ _ _ => rfl, fun g z => ?_⟩
    ((counting.1 _ _ _ _ B _ 1 q d h hB).1 () _ _ (fun _ _ => rfl) fun _ _ => rfl)
    (fun x => calls_seq (hashes_calls x) le_rfl fun _ => trivial) fun g _ y _ r hr c => ?_
  · rw [Nat.cast_one, one_mul] at a
    have e : world Z Hv ρ = Env.random (laws ρ) := congrArg Env.random (funext fun x => by cases x <;> rfl)
    rw [found, e]; exact a
  · rcases z with y | x
    · refine le_trans (Common.mean_mono _ fun v _ => (ind_mono ?_).trans (ind_exists_mem_le (pairs home) fun p =>
        ![g (.inl (home p.1)), v] ∈ F.Crowd 2)) ?_
      · rintro ⟨_, e, p, hp, ne, m⟩
        cases e
        exact ⟨p, hp, by simpa [ne] using m⟩
      · rw [Common.mean_sum, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
        exact (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).ge.trans
          (ENNReal.ofReal_le_ofReal ((congrArg _ (mean_ind _ _)).le.trans (hδ _)))
    · exact Common.mean_le _ fun _ _ => (ind_neg fun ⟨_, e, _⟩ => nomatch e).le.trans zero_le
  · obtain rfl : r = (Beside home y ∧ ![g (.inl (y 0)), g (.inl (y 1))] ∈ F.Crowd 2, [.inl (y 0), .inl (y 1)]) :=
      (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨⟨ne, p, hp, e⟩, m⟩ := c
    exact ⟨.inl (y 1), by simp, _, rfl, p, hp, e ▸ ne, e ▸ m⟩
theorem finders (hR : Keyed.InGames) : Finders := by
  intro K Ky Hv M _ _ _ _ _ _ _ F Q μ γ δ hμ h0 hγ hδ Us T Z G α U RG _ _ home test ρ p A q d h b V h3 ht hA e hb
  refine ⟨?_, by
    simpa using beside_le F home ρ hδ _ (counts K Ky Hv Us T Z G α M U RG F test Q home 2 (Beside home) (F.Crowd 2) A q d h hA)⟩
  have e' := (e.serve (front F Q home) []).map Prod.fst
  have m := relay_meets F Q home hA
  have a := hR.2 K _ T _ α M U _ (unif _) test (world Z Hv ρ) (fun _ => true) _ q d h b Q (μ / Fintype.card Ky) _ V
    (Lifting.tabled_random _ _) (by positivity) ht ⟨relay F Q home A, ⟨m.1, fun i => (m.2 i).mono
      (fun _ u => .of_plain u fun _ v => v) le_rfl le_rfl le_rfl⟩, e'.trans (same_of_alike (relay_alike F Q home hA))⟩
    (relay_batches F Q home hb)
  have same (V) : Keyed.chance (unif _) test (world Z Hv ρ) false (Prod.fst <$> p.serve (front F Q home) []) V =
      chance F test ρ Q home false (A.shadow ()) V := by
    refine congrArg (Core.mass · _) (congrArg (PMF.bind _) (funext fun t => congrArg _ (Same.draw _ (fun s _ => ?_) _ _ _)))
    exact Same.draw _ fun P _ => (e'.serve _ _).bind fun _ => .refl _
  have c := bad_chance F Q home test ρ hμ h3 h0 hγ A hA
  rw [← same] at c
  unfold chance
  dsimp only at a ⊢
  rw [show 2 * (μ : ℝ) / Fintype.card Ky - 2 * (μ / Fintype.card Ky) = 0 by ring, mul_zero, Real.sqrt_zero,
    show 8 * work q (max d b) h * (μ / Fintype.card Ky) = 8 * μ * work q (max d b) h / Fintype.card Ky by ring] at a
  have : 3 * (Q : ℝ) * μ / Fintype.card Ky = 2 * Q * (μ / Fintype.card Ky) + Q * μ / Fintype.card Ky := by ring
  linarith

end Vrf.Qrom.Modes
