import Vrf.Vole.Proof.Quantum.Plan
/-! # Tools for hidden paths: programs within a set of points, uniform tables and tables filled after a lazy run -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Fintype Function Late
open scoped ENNReal
variable {Z α β ι : Type} {V : Z → Type} {I : Z → Prop}

theorem within_pure (a : α) : Within I (pure a : Prog Z V α) := ⟨trivial, fun _ _ _ => rfl⟩
theorem within_call {z : Z} (h : I z) : Within I (call z : Prog Z V (V z)) := ⟨noDraw_call z, fun _ _ e => e z h⟩
theorem Within.bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Within I p) (hf : ∀ a, Within I (f a)) : Within I (p >>= f) :=
  ⟨noDraw_bind hp.1 fun a => (hf a).1, fun g g' e => by rw [val_bind, val_bind, hp.2 g g' e, (hf _).2 g g' e]⟩
theorem Within.map {p : Prog Z V α} (f : α → β) (hp : Within I p) : Within I (f <$> p) := hp.bind fun _ => within_pure _
theorem Within.mono {J : Z → Prop} {p : Prog Z V α} (hp : Within I p) (h : ∀ z, I z → J z) : Within J p :=
  ⟨hp.1, fun g g' e => hp.2 g g' fun z hz => e z (h z hz)⟩
theorem within_ite {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : c → Within I p) (h' : ¬ c → Within I p') :
    Within I (if c then p else p') := by split <;> simp_all
theorem within_all [Fintype ι] {f : ι → Prog Z V α} (h : ∀ i, Within I (f i)) : Within I (all f) :=
  ⟨noDraw_all fun i => (h i).1, fun g g' e => by rw [val_all, val_all]; exact funext fun i => (h i).2 g g' e⟩
theorem within_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} (h : ∀ i, Within I (f i)) : Within I (allD f) :=
  ⟨noDraw_allD fun i => (h i).1, fun g g' e => by rw [val_allD, val_allD]; exact funext fun i => (h i).2 g g' e⟩

theorem pi_unifs [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype ((i : ι) → A i)] :
    pi (fun i => unif (A i)) = unif ((i : ι) → A i) := by
  ext y
  rw [pi_apply, unif_apply, ← Nat.card_eq_fintype_card, Nat.card_pi, Nat.cast_prod,
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ => .inr (by simp))]
  simp only [unif_apply, Nat.card_eq_fintype_card]
theorem mean_update [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype ((i : ι) → A i)] (i : ι)
    (f : ((i : ι) → A i) → ℝ≥0∞) : mean (unif _) f = mean (unif _) fun y => mean (unif (A i)) fun v => f (update y i v) := by
  rw [← pi_unifs, Tape.pi_update _ i, mean_comm]
theorem mean_unif_one [Fintype α] [Nonempty α] {E : α → Prop} (h : ∀ a b, E a → E b → a = b) :
    mean (unif α) (fun a => ind (E a)) ≤ .ofReal (1 / card α) := by
  refine (mean_unif_set {a | E a} 1 (Set.encard_le_one_iff.2 h)).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]; simp
/-- An event that holds for one value of the entry i at most. -/
theorem mean_hit [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype ((i : ι) → A i)] (i : ι)
    {E : ((i : ι) → A i) → Prop} (h : ∀ y y', (∀ j ≠ i, y j = y' j) → E y → E y' → y i = y' i) :
    mean (unif _) (fun y => ind (E y)) ≤ .ofReal (1 / card (A i)) := by
  rw [mean_update i]; exact mean_le _ fun y _ => mean_unif_one fun a b ha hb => by
    simpa using h _ _ (fun j n => by simp [update_of_ne n]) ha hb

/-- A change of tables that loses nothing, given the old values in B, keeps the uniform law. -/
theorem unif_swap {Y A B T : Type} [Fintype Y] [Fintype A] [Fintype B] [Fintype T] [Nonempty Y] [Nonempty A] [Nonempty B]
    [Nonempty T] (f : Y → T → A × T) (old : Y → T → B) (n : card Y = card A * card B)
    (inj : ∀ y g y' g', f y g = f y' g' → old y g = old y' g' → y = y' ∧ g = g') :
    ((unif Y).bind fun y => (unif T).map (f y)) = (unif A).bind fun a => (unif T).map (a, ·) := by
  have b : Bijective fun x : Y × T => (f x.1 x.2, old x.1 x.2) := (bijective_iff_injective_and_card _).2
    ⟨fun x x' e => Prod.ext_iff.2 (inj _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)), by simp [n]; ring⟩
  refine ext_mean fun φ => ?_
  have := mean_unif_congr (Equiv.ofBijective _ b) fun x => φ x.1
  simpa only [mean_unif_prod, mean_const, mean_bind, mean_map, Equiv.ofBijective_apply] using this
theorem law_swapPaths {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} [Fintype (Pt R X)] {Y A B : Type} [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty Y] [Nonempty A] [Nonempty B] (f : Y → Tab X R → A × Tab X R) (old : Y → Tab X R → B)
    (n : card Y = card A * card B) (inj : ∀ y g y' g', f y g = f y' g' → old y g = old y' g' → y = y' ∧ g = g') :
    ((unif Y).bind fun y => (pi Pt.law).map (f y)) = (unif A).bind fun a => (pi Pt.law).map (a, ·) := by
  have e : pi (Pt.law (R := R) (X := X)) = unif _ := pi_unifs
  rw [e]; exact unif_swap f old n inj

/-- A lazy run, with the rest of the table filled in, leaves a table drawn whole. -/
theorem lazy_fill [Fintype Z] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Common.Tab V) (φ : Qrom.Table V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun r => mean (pi ν) fun g => φ (fill r.2 g)) = mean (pi ν) fun g => φ (fill T g) := by
  induction p generalizing T with
  | ret a => exact mean_pure _ _
  | draw p k ih => simp only [lawWith, mean_bind, ih, mean_const]
  | ask z k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases h : T z with _ | v
    · rw [ro_none ν h, mean_map, Tape.pi_update ν z]
      refine mean_congr _ fun v _ => mean_congr _ fun g _ => congrArg φ (funext fun y => ?_)
      by_cases e : y = z
      · subst e; simp [fill, h]
      · simp [fill, update_of_ne e]
    · rw [ro_some ν h, mean_pure]
end Vrf.Vole
