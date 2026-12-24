import EKEX.Cost.Samplers
import EKEX.Cost.Codes
import EKEX.Geometry.Uniform
import EKEX.Hiding

/-! # Drawing solutions of linear systems, permutations and noise -/

noncomputable section
namespace EKEX
open Complexity Matrix LinearCode Geometry
open Fintype (card)
namespace Samples

/-! ## Two ways to see that a choice is uniform -/
section
variable {α β γ Ω : Type} [Finite α] [Inhabited α] [Finite β] [Inhabited β] [Finite γ] [Inhabited γ]

/-- A choice in two stages is uniform if the first stage never changes the number of options in the second. -/
theorem two_stages {P : α → Prop} {Q : α → β → Prop} {R : γ → Prop} (g : α → β → γ) (possible : ∃ c, R c)
    (maps : ∀ a b, P a → Q a b → R (g a b)) (inj : ∀ a b a' b', P a → Q a b → P a' → Q a' b' → g a b = g a' b' → a = a' ∧ b = b')
    (onto : ∀ c, R c → ∃ a b, P a ∧ Q a b ∧ g a b = c) (even : ∀ a a', P a → P a' → num (Q a) ≤ num (Q a')) :
    ((uniformOn P).bind fun a => (uniformOn (Q a)).map (g a)) = uniformOn R := by
  classical
  obtain ⟨a₀, b₀, ha₀, hb₀, -⟩ := onto _ possible.choose_spec
  have first {a} := mem_support_uniformOn (P := P) (a := a) ⟨a₀, ha₀⟩
  have second {a b} (ha : P a) := mem_support_uniformOn (P := Q a) (a := b) <| by_contra fun none =>
    ((num_pos ⟨b₀, hb₀⟩).trans_le (even _ _ ha₀ ha)).ne' (num_false (not_exists.1 none))
  have mass c (hc : R c) : ((uniformOn P).bind fun a => (uniformOn (Q a)).map (g a)).mass c = 1 / num P * (1 / num (Q a₀)) := by
    obtain ⟨a, b, ha, hb, rfl⟩ := onto c hc
    rw [Law.mass_bind, ← mass_uniformOn ha, (uniformOn P).mass_def, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_congr_support _ fun a' ha' => ?_
    rw [first] at ha'
    have same b' (hb' : b' ∈ (uniformOn (Q a')).support) := inj a' b' a b ha' ((second ha').1 hb') ha hb
    rw [Law.mass_map]
    split_ifs with e
    · subst e
      rw [one_mul, le_antisymm (even _ _ ha₀ ha) (even _ _ ha ha₀), ← mass_uniformOn hb]
      exact Law.pr_congr_support _ fun b' hb' => ⟨fun e => (same b' hb' e).2, congrArg _⟩
    · rw [zero_mul]; exact Law.pr_eq_zero_iff.2 fun b' hb' h => e (same b' hb' h).1
  refine eq_uniformOn (fun c hc => ?_) fun c c' hc hc' => (mass c hc).trans (mass c' hc').symm
  obtain ⟨a, ha, hc⟩ := Law.mem_support_bind.1 hc
  obtain ⟨b, hb, rfl⟩ := Law.mem_support_map.1 hc
  exact maps a b (first.1 ha) ((second (first.1 ha)).1 hb)

/-- A choice is uniform if the coins that give one result can be turned into coins that give any other. -/
theorem by_symmetry [Finite Ω] [Nonempty Ω] {P : α → Prop} {X : Ω → α} (maps : ∀ ω, P (X ω))
    (turn : ∀ a b, P a → P b → ∃ e : Ω → Ω, e.Injective ∧ ∀ ω, X ω = a → X (e ω) = b) : law X = uniformOn P := by
  have le a b (ha : P a) (hb : P b) : (law X).mass a ≤ (law X).mass b := by
    obtain ⟨e, inj, he⟩ := turn a b ha hb
    exact (Law.pr_mono (unif Ω) he).trans (pr_unif_comp (law_bijective (Finite.injective_iff_bijective.1 inj)) (X · = b)).le
  exact eq_uniformOn (fun a ha => by obtain ⟨ω, rfl⟩ := mem_support_law.1 ha; exact maps ω)
    fun a b ha hb => le_antisymm (le a b ha hb) (le b a hb ha)
end

variable {p : ℕ} [Modulus p] {I J α β : Type} [Coordinates I] [Coordinates J] [Bits α] [Bits β] {l m n s t u : ℕ}

/-- It is enough to draw correctly when there is something to draw, and to recognize a valid result. -/
theorem when_possible [Finite β] [Inhabited β] {K : α → Law β} {P : α → β → Prop} (hK : Samples K s)
    (hP : HasCirc (fun y : α × β => P y.1 y.2) t) (size : len β ≤ l) (right : ∀ x, (∃ b, P x b) → K x = uniformOn (P x)) :
    Samples (fun x => uniformOn (P x)) (s + t + 3 * l) := by
  classical
  have : Samples (fun x => (K x).map fun b => if P x b then b else default) (s + t + 3 * l) := by circuit
  refine this.congr fun x => ?_
  by_cases h : ∃ b, P x b
  · rw [right x h, Law.map_congr_support _ fun b hb => ite_eq_left ((mem_support_uniformOn h).1 hb), Law.map_id]
  · rw [uniformOn_of_not h, Law.map_congr _ fun b => ite_eq_right (not_exists.1 h b), Law.map_const]

/-! ## Linear systems -/

theorem coset_eq (C : Code p I) (z : I → ZMod p) : uniformOn (fun v => v - z ∈ C) = law fun c => z + c ᵥ* echelon C :=
  (by_symmetry (fun c => by simpa using vecMul_echelon_mem C c) fun a b ha hb => ⟨(· + (b - a)), add_left_injective _, fun c hc => by
    rw [add_vecMul, ← add_assoc, hc, mem_iff_vecMul_echelon.1 (by simpa using C.sub_mem hb ha), add_sub_cancel]⟩).symm

@[circuit] theorem codeword_eq (C : Code p I) : uniformOn (· ∈ C) = law fun c => c ᵥ* echelon C := by simpa using coset_eq C 0

@[circuit] theorem solutions_eq (A : Matrix J I (ZMod p)) (b : J → ZMod p) : uniformOn (fun z => A *ᵥ z = b) =
    if A *ᵥ solution A b = b then law fun c => solution A b + c ᵥ* echelon (ofParityCheck A) else .pure 0 := by
  split_ifs with h
  · rw [← coset_eq]
    exact uniformOn_congr fun z => by rw [mem_ofParityCheck, mulVec_sub, h, sub_eq_zero]
  · exact uniformOn_of_not (mt mulVec_solution h)

/-! ## Permutations -/

/-- One step of the Fisher–Yates shuffle. -/
theorem shuffle_insert {A : Finset I} {a : I} (free : a ∉ A) :
    ((@uniformOn I _ ⟨a⟩ fun j : I => j ∉ A).bind fun j => (shuffle (insert a A)).map fun π => Equiv.swap a j * π) = shuffle A := by
  letI : Inhabited I := ⟨a⟩
  have stays {i j : I} (hi : i ∈ A) (hj : j ∉ A) : Equiv.swap a j i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun e => free (e ▸ hi)) fun e => hj (e ▸ hi)
  refine two_stages (fun j π => Equiv.swap a j * π) ⟨1, fun _ _ => rfl⟩ (fun j π hj hπ i hi => ?_)
    (fun j π j' π' _ hπ _ hπ' e => ?_) (fun π hπ => ?_) fun _ _ _ _ => le_rfl
  · rw [Equiv.Perm.mul_apply, hπ i (by simp [hi]), stays hi hj]
  · obtain rfl : j = j' := by simpa [hπ a, hπ' a] using congrArg (· a) e
    exact ⟨rfl, mul_left_cancel e⟩
  · have image : π a ∉ A := fun h => free (π.injective (hπ _ h) ▸ h)
    refine ⟨π a, Equiv.swap a (π a) * π, image, Finset.forall_mem_insert _ _ _ |>.2 ⟨by simp, fun i hi => ?_⟩, by ext; simp⟩
    rw [Equiv.Perm.mul_apply, hπ i hi, stays hi image]

/-- The step can be undone, which makes a uniform permutation leave one more coordinate in place. -/
theorem shuffle_fix (A : Finset I) (a : I) : ((shuffle A).map fun π => Equiv.swap a (π a) * π) = shuffle (insert a A) := by
  have fixed {B : Finset I} {π} (h : π ∈ (shuffle B).support) : ∀ i ∈ B, π i = i := (mem_support_uniformOn ⟨1, fun _ _ => rfl⟩).1 h
  by_cases h : a ∈ A
  · rw [Finset.insert_eq_of_mem h]
    exact (Law.map_congr_support _ fun π hπ => by ext; simp [fixed hπ a h]).trans (Law.map_id _)
  · rw [← shuffle_insert h, Law.bind_map]
    refine (Law.bind_congr _ fun j => ?_).trans (Law.bind_const _ _)
    rw [Law.map_map]
    exact (Law.map_congr_support _ fun π hπ => by ext; simp [fixed hπ a]).trans (Law.map_id _)

theorem shuffle_empty : shuffle (∅ : Finset I) = unif (Equiv.Perm I) :=
  (uniformOn_eq_cond ⟨1, by simp⟩).trans (Law.cond_eq_self (by simp))

/-- A uniform permutation that leaves a given set in place. -/
@[circuit] theorem shuffle [Bits I] [Faithful I] {A : α → Finset I} (hA : HasCirc A u) (size : card I ≤ n) (length : len I ≤ l)
    (exchange : HasCirc (fun x : I × I × Equiv.Perm I => Equiv.swap x.1 x.2.1 * x.2.2) s)
    (mend : ∀ a, HasCirc (fun x : Finset I × Equiv.Perm I => if a ∈ x.1 then Equiv.swap a (x.2 a) * x.2 else x.2) t) :
    Samples (fun x => EKEX.shuffle (A x)) (n * (n * (4003 + 3 * l) + s) + n * t + u) := by
  have grow (T : Finset I) : Samples (fun _ : Finset I => EKEX.shuffle Tᶜ) (T.card * (n * (4003 + 3 * l) + s)) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ((pure (Circuit.const 1)).mono (by omega)).congr fun _ => (eq_uniformOn (by simp [Law.support_pure]) ?_).symm
      exact fun π σ hπ hσ => congrArg _ (Equiv.ext fun i => (hπ i (by simp)).trans (hσ i (by simp)).symm)
    | insert a T new ih =>
      letI : Inhabited I := ⟨a⟩
      rw [← shuffle_insert (a := a) (by simp), Finset.insert_compl_insert new]
      refine ((const _ size length).bind ((ih.after _ Circuit.fst).map (exchange.comp ((Circuit.const a).prodMk
        ((Circuit.second Circuit.fst).prodMk Circuit.snd))))).mono (by rw [Finset.card_insert_of_notMem new]; linarith)
  have shrink (T : Finset I) : Samples (fun B : Finset I => EKEX.shuffle (T ∩ B)) (n * (n * (4003 + 3 * l) + s) + T.card * t) := by
    induction T using Finset.induction_on with
    | empty => simpa using (grow .univ).mono (Nat.mul_le_mul_right _ size)
    | insert a T new ih =>
      refine ((ih.map (f := fun B π => if a ∈ B then Equiv.swap a (π a) * π else π) (mend a)).mono
        (by rw [Finset.card_insert_of_notMem new]; linarith)).congr fun B => ?_
      split_ifs with h
      · rw [shuffle_fix, Finset.insert_inter_of_mem h]
      · rw [Law.map_id, Finset.insert_inter_of_notMem h]
  exact (((shrink .univ).after A hA).mono (by have := Nat.mul_le_mul_right t size; rw [Finset.card_univ]; omega)).congr (by simp)

@[circuit] theorem permutation_eq : unif (Equiv.Perm I) = EKEX.shuffle (∅ : Finset I) := shuffle_empty.symm

/-! ## Noise -/

theorem lee_eq_iff {x y : ZMod p} : lee x = lee y ↔ ∃ b, y = sign b * x := by
  rw [eq_comm, lee, lee, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]
  simp [sign]

/-- A noise vector is a fixed one under a uniform mask. -/
theorem noise_eq (n ℓ₁ ℓ₂ : ℕ) : ∃ e : Fin n → ZMod p, EKEX.noise p n ℓ₁ ℓ₂ = law fun (g : Mask n) i => sign (g.2 i) * e (g.1 i) := by
  let count (e : Fin n → ZMod p) (k : ℕ) : ℕ := (Finset.univ.filter fun i => lee (e i) = k).card
  by_cases possible : ∃ e : Fin n → ZMod p, (∀ i, lee (e i) ≤ 2) ∧ count e 1 = ℓ₁ ∧ count e 2 = ℓ₂
  swap
  · exact ⟨0, (uniformOn_of_not possible).trans ((law_const _).symm.trans (law_congr fun g => funext fun i => (mul_zero _).symm))⟩
  obtain ⟨e, small, ones, twos⟩ := possible
  have signed (b : Bool) (x : ZMod p) : lee (sign b * x) = lee x := (lee_eq_iff.2 ⟨b, rfl⟩).symm
  have moved (π : Equiv.Perm (Fin n)) k : count (fun i => e (π i)) k = count e k := by
    simp only [count, Finset.card_filter]; exact Equiv.sum_comp π fun i => if lee (e i) = k then 1 else 0
  refine ⟨e, (by_symmetry (fun g => ?_) fun a b ha hb => ?_).symm⟩
  · simp only [signed]; exact ⟨fun i => small _, (moved g.1 1).trans ones, (moved g.1 2).trans twos⟩
  have total {a : Fin n → ZMod p} (h : ∀ i, lee (a i) ≤ 2) : count a 0 + count a 1 + count a 2 = n ∧ ∀ k, count a (k + 3) = 0 := by
    simp only [count, Finset.card_filter, ← Finset.sum_add_distrib]
    exact ⟨(Finset.sum_congr rfl (g := fun _ => 1) fun i _ => by have := h i; split_ifs <;> omega).trans (by simp),
      fun k => Finset.sum_eq_zero fun i _ => ite_eq_right (by have := h i; omega)⟩
  have same : ∀ k, count b k = count a k
    | 0 => by have := (total ha.1).1; have := (total hb.1).1; simp only [count] at *; omega
    | 1 => hb.2.1.trans ha.2.1.symm
    | 2 => hb.2.2.trans ha.2.2.symm
    | k + 3 => ((total hb.1).2 k).trans ((total ha.1).2 k).symm
  have fibres k : {i // lee (b i) = k} ≃ {i // lee (a i) = k} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact same k)
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fibres
  choose u hu using fun i => lee_eq_iff.1 (Equiv.ofFiberEquiv_map fibres i)
  refine ⟨fun g => (g.1 * σ, fun i => xor (u i) (g.2 (σ i))), fun g g' h => ?_, fun g hg => funext fun i => ?_⟩
  · exact Prod.ext (mul_right_cancel (congrArg Prod.fst h)) (funext fun i => by simpa using congrArg (·.2 (σ.symm i)) h)
  · change sign (xor (u i) (g.2 (σ i))) * e (g.1 (σ i)) = b i
    rw [hu i, ← congrFun hg (σ i)]
    cases u i <;> cases g.2 (σ i) <;> simp [sign]

@[circuit] theorem noise {ℓ₁ ℓ₂ : ℕ}
    (h : ∀ e : Fin n → ZMod p, Samples (fun _ : α => law fun (g : Mask n) i => sign (g.2 i) * e (g.1 i)) s) :
    Samples (fun _ : α => EKEX.noise p n ℓ₁ ℓ₂) s := by
  obtain ⟨e, he⟩ := noise_eq (p := p) n ℓ₁ ℓ₂
  exact he ▸ h e

end Samples
end EKEX
