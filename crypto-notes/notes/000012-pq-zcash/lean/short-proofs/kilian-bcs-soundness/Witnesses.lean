import InteractiveBCS
/-! An instance of `kilian`, and variants of `kilian` and `ibcs` that are false. -/
open Finset Classical
noncomputable section
namespace ForkRerunSoundness
def unif (X : Type) [Fintype X] : X → ℝ := fun _ => 1 / Fintype.card X
lemma unif_law (X : Type) [Fintype X] [Nonempty X] : Law (unif X) :=
  ⟨fun _ => by unfold unif; positivity, by simp [unif]⟩
lemma Pr_true {X : Type} [Fintype X] {p : X → ℝ} (h : Law p) {A : X → Prop} (k : ∀ x, A x) : Pr p A = 1 := by
  unfold Pr; simp only [fun x => ind_t (k x)]; exact E_const h 1
lemma Pr_none {X : Type} [Fintype X] {p : X → ℝ} (h : Law p) {A : X → Prop} (k : ∀ x, ¬A x) : Pr p A = 0 := by
  unfold Pr; simp only [fun x => ind_f (k x)]; exact E_const h 0

/-- The statement of `kilian` with the right side as a parameter f ε ℓ conflict. -/
def Kil (A P : Type) [Fintype A] [Fintype P] [Nonempty A] (Cm : Type) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (C : PCP Unit A P Bool) (ε : ℝ), 0 ≤ ε → (∀ π, Pr (unif A) (fun ρ => C.Vf () ρ π) ≤ ε) →
  ∀ (chk : Cm → (P → Option Bool) → Unit → Prop) (cm : Cm) (rs : A → (P → Option Bool) × Unit),
    Pr (unif A) (fun ρ => KAcc C chk () cm ρ (rs ρ)) ≤ f ε (Fintype.card P) (E (unif A) fun ρ => Pr (unif A) fun ρ' =>
      chk cm (rs ρ).1 (rs ρ).2 ∧ chk cm (rs ρ').1 (rs ρ').2 ∧ Cf (rs ρ).1 (rs ρ').1)

theorem kil_true (A P Cm : Type) [Fintype A] [Fintype P] [Nonempty A] : Kil A P Cm fun ε l c => ε + √(l * c) := by
  intro C ε e0 snd chk cm rs
  have := kilian (K := Unit) (unif Unit) (unif_law _) (unif A) (unif_law _) C (fun _ => False) ε e0
    (fun _ π _ => snd π) (fun _ => chk) (fun _ => ()) (fun _ => cm) (fun _ => rs)
  simpa [E_const (unif_law Unit)] using this

/-- A perfectly binding commitment (the string itself) gives exactly the PCP's error. -/
theorem binding_gives_eps {A P : Type} [Fintype A] [Fintype P] [Nonempty A] (C : PCP Unit A P Bool) (ε : ℝ) (e0 : 0 ≤ ε)
    (snd : ∀ π, Pr (unif A) (fun ρ => C.Vf () ρ π) ≤ ε) (cm : P → Bool) (rs : A → (P → Option Bool) × Unit) :
    Pr (unif A) (fun ρ => KAcc C (fun t o _ => Agr t o) () cm ρ (rs ρ)) ≤ ε := by
  have := kil_true A P (P → Bool) C ε e0 snd (fun t o _ => Agr t o) cm rs
  have z : ∀ ρ, (Pr (unif A) fun ρ' => Agr cm (rs ρ).1 ∧ Agr cm (rs ρ').1 ∧ Cf (rs ρ).1 (rs ρ').1) = 0 := fun ρ =>
    Pr_none (unif_law _) fun ρ' ⟨a, b, q, c, d, e⟩ => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 c
      obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 d
      exact e (by rw [hv, hv', ← a q v hv, ← b q v' hv'])
  simpa [z, E_const (unif_law A)] using this

/-- Read one of four positions and compare it with a random bit. -/
def spot : PCP Unit (Fin 4 × Bool) (Fin 4) Bool where
  Vf _ ρ π := π ρ.1 = ρ.2
  qs _ ρ _ := {ρ.1}
  loc _ ρ π π' h a := by rw [h _ rfl]; exact a
lemma spot_snd (π : Fin 4 → Bool) : Pr (unif _) (fun ρ => spot.Vf () ρ π) ≤ 1 / 2 := by
  simp only [Pr, E, unif, spot, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, ind]
  rcases Bool.eq_false_or_eq_true (π 0) with a | a <;> rcases Bool.eq_false_or_eq_true (π 1) with b | b <;>
    rcases Bool.eq_false_or_eq_true (π 2) with c | c <;> rcases Bool.eq_false_or_eq_true (π 3) with d | d <;> simp [a, b, c, d] <;> norm_num

/-- Without the length under the root the bound is false. -/
theorem no_length_false : ¬ Kil (Fin 4 × Bool) (Fin 4) Unit fun ε _ c => ε + √c := by
  intro h
  have := h spot (1 / 2) (by norm_num) spot_snd (fun _ _ _ => True) () fun ρ => (fun q => if q = ρ.1 then some ρ.2 else none, ())
  rw [Pr_true (unif_law _) fun ρ => ⟨trivial, fun _ => ρ.2, fun q hq => by simp [show q = ρ.1 from hq], rfl⟩] at this
  have c : ∀ ρ ρ' : Fin 4 × Bool, Cf (fun q => if q = ρ.1 then some ρ.2 else none) (fun q => if q = ρ'.1 then some ρ'.2 else none) ↔
      (ρ.1 = ρ'.1 ∧ ρ.2 ≠ ρ'.2) := by unfold Cf; decide
  simp only [true_and, c, Pr, E, unif, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, ind] at this
  norm_num [Fin.ext_iff] at this
  have : √(1 / 8 : ℝ) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp at *; linarith

/-- One position; two of four challenges accept, each for one value. -/
def rare : PCP Unit (Fin 4) Unit Bool where
  Vf _ ρ π := (ρ = 0 ∧ π () = false) ∨ (ρ = 1 ∧ π () = true)
  qs _ _ _ := Set.univ
  loc _ ρ π π' h a := by rw [h () trivial]; exact a
/-- Without the square root the bound is false. -/
theorem no_root_false : ¬ Kil (Fin 4) Unit Unit fun ε l c => ε + l * c := by
  intro h
  have := h rare (1 / 4) (by norm_num) (fun π => by
      simp only [Pr, E, unif, rare, Fin.sum_univ_four, ind]; rcases Bool.eq_false_or_eq_true (π ()) with a | a <;> simp [a] <;> norm_num [Fin.ext_iff])
    (fun _ _ _ => True) () fun ρ => (fun _ => if ρ = 0 then some false else if ρ = 1 then some true else none, ())
  have a : ∀ ρ : Fin 4, KAcc rare (fun (_ : Unit) _ (_ : Unit) => True) () () ρ
      (fun _ => if ρ = 0 then some false else if ρ = 1 then some true else none, ()) ↔ ρ = 0 ∨ ρ = 1 := by
    intro ρ; simp only [KAcc, rare, true_and, Set.mem_univ, forall_const]; revert ρ; decide
  have c : ∀ ρ ρ' : Fin 4, Cf (fun _ : Unit => if ρ = 0 then some false else if ρ = 1 then some true else none)
      (fun _ => if ρ' = 0 then some false else if ρ' = 1 then some true else none) ↔
      (ρ = 0 ∧ ρ' = 1 ∨ ρ = 1 ∧ ρ' = 0) := by unfold Cf; decide
  simp only [true_and, a, c, Pr, E, unif, Fin.sum_univ_four, ind] at this
  norm_num [Fin.ext_iff] at this

/-- `ibcs` is false if a commitment may read its own challenge, even for one round and a perfectly binding check. -/
theorem no_causal_false : ¬ ∀ (C : PCP Unit (Fin 1 → Bool) (Σ _ : Fin 1, Unit) Bool) (ε : ℝ), 0 ≤ ε →
    (∀ x (π : (Fin 1 → Bool) → (Σ _ : Fin 1, Unit) → Bool), (∀ ρ ρ' z, (∀ i < z.1, ρ i = ρ' i) → π ρ z = π ρ' z) →
      Pr (pi fun _ => unif Bool) (fun ρ => C.Vf x ρ (π ρ)) ≤ ε) →
    ∀ (chk : Fin 1 → Bool → (Unit → Option Bool) × Unit → Prop) (cm : Fin 1 → (Fin 1 → Bool) → Bool)
      (rs : (Fin 1 → Bool) → Fin 1 → (Unit → Option Bool) × Unit),
    (Pr (pi fun _ => unif Bool) fun ρ => (∀ j, chk j (cm j ρ) (rs ρ j)) ∧
        ∃ π, (∀ z ∈ C.qs () ρ π, (rs ρ z.1).1 z.2 = some (π z)) ∧ C.Vf () ρ π) ≤
      ε + ∑ j, √(Fintype.card Unit * E (pi fun _ => unif Bool) fun ρ => Pr (pi fun _ => unif Bool) fun ρ' =>
        chk j (cm j ρ) (rs ρ j) ∧ chk j (cm j ρ) (rs (sp (· < j) ρ ρ') j) ∧ Cf (rs ρ j).1 (rs (sp (· < j) ρ ρ') j).1) := by
  intro h
  have Lw : Law (pi fun _ : Fin 1 => unif Bool) := by convert pi_law (I := Fin 1) fun _ => unif_law Bool
  have := h ⟨fun _ ρ π => π ⟨0, ()⟩ = ρ 0, fun _ _ _ => Set.univ, fun _ ρ π π' h a => by rw [h _ trivial]; exact a⟩ (1 / 2)
    (by norm_num) (fun _ π hπ => by
      have e : ∀ ρ, π ρ ⟨0, ()⟩ = π default ⟨0, ()⟩ := fun ρ => hπ _ _ _ fun i hi => by simp at hi
      simp only [e]
      have := marg (I := Fin 1) (w := fun _ => unif Bool) (fun _ => unif_law Bool) 0 (fun b => ind (π default ⟨0, ()⟩ = b))
      refine le_of_eq_of_le (b := E (unif Bool) fun b => ind (π default ⟨0, ()⟩ = b)) (by unfold Pr; convert this) ?_
      generalize π default ⟨0, ()⟩ = u
      cases u <;> simp [E, unif, ind])
    (fun _ c o => o.1 () = some c) (fun _ ρ => ρ 0) (fun ρ _ => (fun _ => some (ρ 0), ()))
  rw [Pr_true Lw fun ρ => ⟨fun _ => rfl, fun _ => ρ 0, fun _ _ => rfl, rfl⟩] at this
  have z : ∀ (j : Fin 1) ρ, (Pr (pi fun _ : Fin 1 => unif Bool) fun ρ' => (some (ρ 0) = some (ρ 0)) ∧
      some (sp (· < j) ρ ρ' 0) = some (ρ 0) ∧ Cf (fun _ : Unit => some (ρ 0)) fun _ => some (sp (· < j) ρ ρ' 0)) = 0 :=
    fun j ρ => Pr_none Lw fun ρ' ⟨_, b, _, _, _, e⟩ => e b.symm
  simp only [eq_self, true_and] at z this
  simp only [z, E_const Lw] at this
  norm_num at this
#print axioms binding_gives_eps
#print axioms no_length_false
#print axioms no_root_false
#print axioms no_causal_false
end ForkRerunSoundness
