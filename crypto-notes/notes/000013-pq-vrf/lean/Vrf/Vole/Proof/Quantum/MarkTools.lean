import Vrf.Vole.Proof.Quantum.PathTools
/-! # Fibres of maps that are read from a random table -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Function
open Finset hiding pi
open scoped ENNReal
variable {Z A Y C : Type} {V : Z → Type}

/-- Each value is taken B times at most. -/
def Fib [Fintype A] (f : A → Y) (B : ℕ) : Prop := ∀ y, #{a | f a = y} ≤ B
theorem Fib.comp [Fintype A] [Fintype Y] {f : A → Y} {h : Y → C} {a b : ℕ} (hf : Fib f a) (hh : Fib h b) :
    Fib (fun x => h (f x)) (a * b) := fun c =>
  (card_le_mul_card_image_of_maps_to (f := f) (t := {y | h y = c}) (fun x hx => by simpa using hx) a fun y _ =>
    (card_le_card fun x hx => by simpa using (mem_filter.1 hx).2).trans (hf y)).trans (Nat.mul_le_mul_left _ (hh c))
theorem Fib.le [Fintype A] {f : A → Y} {B : ℕ} (h : Fib f B) (y) {_ : DecidablePred (f · = y)} : #{a | f a = y} ≤ B := by
  convert h y
theorem Fib.of_comp [Fintype A] {f : A → Y} (h : Y → C) {B : ℕ} (e : Fib (fun a => h (f a)) B) : Fib f B := fun y =>
  (card_le_card fun _ ha => mem_filter.2 ⟨mem_univ _, congrArg h (mem_filter.1 ha).2⟩).trans (e (h y))
theorem fib_id [Fintype A] : Fib (fun a : A => a) 1 := fun _ =>
  card_le_one.2 fun _ ha _ hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
theorem mean_unif_card [Fintype A] [Nonempty A] {E : A → Prop} {s : Finset A} {k : ℕ} (h : ∀ a, E a → a ∈ s) (n : #s ≤ k) :
    mean (unif A) (fun a => ind (E a)) ≤ .ofReal (k / Fintype.card A) := by
  refine (mean_unif_set {a | E a} k ((Set.encard_le_encard (show {a | E a} ⊆ ↑s from h)).trans ?_)).trans_eq ?_
  · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast n
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]; simp
theorem mean_some_le {ι α : Type} [Fintype ι] (p : PMF α) {E : ι → α → Prop} {ε : ℝ≥0∞}
    (h : ∀ i, mean p (fun a => ind (E i a)) ≤ ε) : mean p (fun a => ind (∃ i, E i a)) ≤ Fintype.card ι * ε := by
  refine (mean_ind_mono _ fun _ _ ⟨i, e⟩ => ⟨i, mem_univ _, e⟩).trans ((mean_ind_exists_le univ ..).trans ?_)
  rw [← card_univ, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i _ => h i

variable [Fintype Z] (ν : (z : Z) → PMF (V z)) {ρ : ℝ≥0∞}
/-- Events that each have an entry of their own. -/
theorem all_le (pt : A → Z) (E : A → ((z : Z) → V z) → Prop) (s : Finset A)
    (h : ∀ a ∈ s, ∀ g, mean (ν (pt a)) (fun v => ind (E a (update g (pt a) v))) ≤ ρ)
    (apart : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ g v, E a (update g (pt b) v) → E a g) :
    mean (pi ν) (fun g => ind (∀ a ∈ s, E a g)) ≤ ρ ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | insert a s n ih =>
    rw [Tape.pi_update ν (pt a), mean_comm, card_insert_of_notMem n, pow_succ]
    refine le_trans (mean_mono _ (g' := fun g => ind (∀ b ∈ s, E b g) * ρ) fun g _ => ?_) ?_
    · refine le_trans (mean_mono _ (g' := fun v => ind (∀ b ∈ s, E b g) * ind (E a (update g (pt a) v))) fun v _ => ?_) ?_
      · rw [← ind_and]
        exact ind_mono fun e => ⟨fun b hb => apart b (mem_insert_of_mem hb) a (mem_insert_self ..) (fun e => n (e ▸ hb)) g v
          (e b (mem_insert_of_mem hb)), e a (mem_insert_self ..)⟩
      · rw [mean_mul]; exact mul_le_mul_right (h a (mem_insert_self ..) g) _
    · rw [mean_mul_const]
      exact mul_le_mul_left (ih (fun b hb => h b (mem_insert_of_mem hb)) fun b hb c hc =>
        apart b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)) _
/-- The value at a depends on the entry pt a and on the rest of the table, and is spread on tables that meet G. -/
theorem fib_rare [Fintype A] (pt : A → Z) (f : ((z : Z) → V z) → A → Y) (G : ((z : Z) → V z) → Prop)
    (hG : ∀ g a v, G (update g (pt a) v) → G g) (hf : ∀ g a b v, a ≠ b → f (update g (pt b) v) a = f g a)
    (hit : ∀ g a y, G g → mean (ν (pt a)) (fun v => ind (f (update g (pt a) v) a = y)) ≤ ρ) (B : ℕ) :
    mean (pi ν) (fun g => ind (G g ∧ ¬ Fib (f g) B)) ≤ (Fintype.card A).choose (B + 1) * ρ ^ B := by
  refine (mean_ind_mono _ (E' := fun g => ∃ s ∈ powersetCard (B + 1) (univ : Finset A), G g ∧ ∀ a ∈ s, ∀ b ∈ s, f g a = f g b)
    ?_).trans ((mean_ind_exists_le ..).trans ?_)
  · rintro g _ ⟨e, n⟩
    obtain ⟨y, hy⟩ := not_forall.1 n
    obtain ⟨s, sub, c⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 hy))
    exact ⟨s, mem_powersetCard.2 ⟨subset_univ _, c⟩, e, fun a ha b hb => (mem_filter.1 (sub ha)).2.trans (mem_filter.1 (sub hb)).2.symm⟩
  rw [← card_univ, ← card_powersetCard, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun s hs => ?_
  have c := (mem_powersetCard.1 hs).2
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #s by omega)
  have := all_le ν pt (fun b g => G g ∧ f g b = f g a) (s.erase a) (ρ := ρ) (fun b hb g => by
    by_cases e : G g
    · exact (mean_ind_mono _ fun v _ h => h.2.trans (hf g a b v (ne_of_mem_erase hb).symm)).trans (hit g b _ e)
    · exact mean_le _ fun v _ => (ind_neg fun h => e (hG _ _ _ h.1)).trans_le zero_le) fun b _ c hc n g v h =>
    ⟨hG _ _ _ h.1, by rw [← hf g b c v n, h.2, hf g a c v (ne_of_mem_erase hc).symm]⟩
  rw [card_erase_of_mem ha, c] at this
  exact (mean_ind_mono _ fun g _ h b hb => ⟨h.1, h.2 b (mem_of_mem_erase hb) a ha⟩).trans this

/-- The commitments at one leaf. -/
theorem leaf_rare {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} [Fintype (Pt R X)] (σ i j) (B : ℕ) :
    mean (pi Pt.law) (fun g : Tab X R => ind (¬ Fib (fun s => (g (.leaf σ i j s)).1) B)) ≤
      (Fintype.card S.Seed).choose (B + 1) * ENNReal.ofReal (1 / Fintype.card S.Com) ^ B := by
  refine le_trans (mean_ind_mono _ fun g _ h => ⟨trivial, h⟩) (fib_rare Pt.law (.leaf σ i j) _ (fun _ => True)
    (fun _ _ _ _ => trivial) (fun g a b v n => by rw [update_of_ne fun e => n (by injection e)]) (fun g a y _ => ?_) B)
  simp only [update_self]
  exact (mean_unif_prod fun v : S.Com × _ => ind (v.1 = y)).trans_le (by
    simp only [mean_const]; exact mean_unif_one fun _ _ e e' => e.trans e'.symm)
end Vrf.Vole
