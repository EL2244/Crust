import Vrf.Vole.Aes.Proof.Model
/-! # Independent uniform permutations are spread -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Finset Function Equiv
open scoped BigOperators
variable {K B ι A Com : Type} [Fintype K] [Fintype B] [Fintype ι] [Fintype A] [DecidableEq K] [DecidableEq ι] [DecidableEq A]

theorem pr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {E : Ω → Prop} {E' : Ω' → Prop} (h : ∀ ω, E ω ↔ E' (e ω)) :
    pr E = pr E' := Fintype.expect_equiv e _ _ fun ω => by simp [h]
theorem pr_eq_card {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] : pr E = #{ω | E ω} / Fintype.card Ω := by
  rw [pr, expect_eq_sum_div_card, card_univ, card_filter]; push_cast; congr!
/-- The entries of ω' at the places in S, and those of ω elsewhere. -/
def mx (S : K → Prop) (ω ω' : K → B) : K → B := fun k => if S k then ω' k else ω k

theorem expect_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) : 𝔼 x : α × β, f x.1 = 𝔼 a, f a := by
  rw [← univ_product_univ, expect_product]; simp
/-- The entries in S may be drawn again. -/
theorem expect_mix [Nonempty B] (S : K → Prop) (f : (K → B) → ℝ) :
    𝔼 ω, f ω = 𝔼 ω, 𝔼 ω', f (mx S ω ω') := by
  let m (x : (K → B) × (K → B)) : (K → B) × (K → B) := (mx S x.1 x.2, mx S x.2 x.1)
  have i : Involutive m := fun x => by ext k <;> by_cases h : S k <;> simp [m, mx, h]
  rw [← expect_fst (β := K → B) f, ← expect_product' (f := fun ω ω' => f (mx S ω ω')), univ_product_univ]
  exact (Fintype.expect_equiv i.toPerm _ _ fun _ => rfl).symm
/-- The entries at distinct places are independent and uniform. -/
theorem expect_comp [Nonempty B] (e : ι ↪ K) (f : (ι → B) → ℝ) : 𝔼 ω : K → B, f (ω ∘ e) = 𝔼 ω, f ω := by
  let q := (piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => B).trans
    (prodCongr (arrowCongr e.toEquivRange.symm (.refl B)) (.refl _))
  rw [← expect_fst (β := {k // k ∉ Set.range e} → B) f]
  exact Fintype.expect_equiv q _ _ fun _ => rfl
theorem expect_eval [Nonempty B] (k : K) (f : B → ℝ) : 𝔼 ω : K → B, f (ω k) = 𝔼 b, f b := by
  rw [← expect_fst (β := {j // j ≠ k} → B) f]
  exact Fintype.expect_equiv (funSplitAt k B) _ _ fun _ => rfl
theorem pr_eval [Nonempty B] (k : K) (E : B → Prop) : pr (fun ω : K → B => E (ω k)) = pr E :=
  expect_eval k fun b => if E b then 1 else 0
theorem pr_comp [Nonempty B] (e : ι ↪ K) (E : (ι → B) → Prop) : pr (fun ω : K → B => E (ω ∘ e)) = pr E :=
  expect_comp e fun b => if E b then 1 else 0
theorem pr_indep [Nonempty B] (S : K → Prop) {E E' : (K → B) → Prop}
    (h : ∀ ω ω', E (mx S ω ω') ↔ E ω) (h' : ∀ ω ω', E' (mx S ω ω') ↔ E' ω') :
    pr (fun ω => E ω ∧ E' ω) = pr E * pr E' := by
  unfold pr
  rw [expect_mix S, expect_mul_expect]
  refine expect_congr rfl fun ω _ => expect_congr rfl fun ω' _ => ?_
  by_cases a : E ω <;> by_cases b : E' ω' <;> simp [h, h', a, b]

theorem card_fixing (s : Finset A) : #{π : Perm A | ∀ a ∈ s, π a = a} = (Fintype.card A - #s).factorial := by
  have := Fintype.card_congr (Perm.subtypeEquivSubtypePerm (· ∉ s))
  simp only [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe, not_not] at this
  rw [this, Fintype.card_subtype]
theorem spread_perm {k : ℕ} (hk : k < Fintype.card A) : Spread (fun π : Perm A => π) (1 / (Fintype.card A - k)) k := by
  intro s y hs
  have pos : (0 : ℝ) < Fintype.card A - k := sub_pos.2 (Nat.cast_lt.2 hk)
  by_cases ex : ∃ π₀ : Perm A, ∀ a ∈ s, π₀ a = y a
  swap
  · rw [pr_false fun π h => ex ⟨π, h⟩]; positivity
  obtain ⟨π₀, h₀⟩ := ex
  have e : pr (fun π : Perm A => ∀ a ∈ s, π a = y a) = pr fun π : Perm A => ∀ a ∈ s, π a = a :=
    (pr_equiv (Equiv.mulLeft π₀) fun π => forall₂_congr fun a ha => by simp [← h₀ a ha]).symm
  rw [e, pr_eq_card, card_fixing, Fintype.card_perm]
  have f := Nat.factorial_mul_pow_sub_le_factorial (n := Fintype.card A - #s) (m := Fintype.card A) (by omega)
  rw [show Fintype.card A - (Fintype.card A - #s) = #s by omega] at f
  have f' : ((Fintype.card A - #s).factorial : ℝ) * (Fintype.card A - #s) ^ #s ≤ (Fintype.card A).factorial := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast f
  rw [one_div, inv_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ f'
  have : (#s : ℝ) ≤ k := Nat.cast_le.2 hs
  gcongr
omit [Fintype A] [DecidableEq A] in
theorem Spread.mono {Ω : Type} [Fintype Ω] {g : Ω → A → Com} {p : ℝ} {k k' : ℕ} (h : Spread g p k) (l : k' ≤ k) : Spread g p k' :=
  fun s y hs => h s y (hs.trans l)
variable {p : ℝ} {k : ℕ} (h : Spread (fun π : Perm A => π) p k)
include h
theorem spread_eval (i : K) : Spread (fun ω : K → Perm A => ω i) p k := fun s y hs =>
  (pr_eval i fun π : Perm A => ∀ a ∈ s, π a = y a).le.trans (h s y hs)
/-- Prescribed values of one permutation, beside an event of the others. -/
theorem pr_and_le (i : K) {E : (K → Perm A) → Prop} {t : (K → Perm A) → A → A} (s : Finset A) (hs : #s ≤ k)
    (hE : ∀ ω ω', E (mx (· = i) ω ω') ↔ E ω) (ht : ∀ ω ω', t (mx (· = i) ω ω') = t ω) :
    pr (fun ω => E ω ∧ ∀ a ∈ s, ω i a = t ω a) ≤ pr E * p ^ #s := by
  rw [pr, expect_mix (· = i), pr, expect_mul]
  refine expect_le_expect fun ω _ => ?_
  by_cases a : E ω
  · rw [if_pos a, one_mul]
    exact (pr_mono (E := fun ω' => E (mx (· = i) ω ω') ∧ ∀ a ∈ s, mx (· = i) ω ω' i a = t (mx (· = i) ω ω') a)
      fun ω' e => by simpa [ht, mx] using e.2).trans (spread_eval h i s (t ω) hs)
  · simp [hE, a]
/-- The commitment, cut from E_0 + E_1 and E_0 + E_2. -/
theorem spread_cut [AddCommGroup A] (hp : 0 ≤ p) {i₀ i₁ i₂ : K} (n₁ : i₀ ≠ i₁) (n₂ : i₀ ≠ i₂) (n₃ : i₁ ≠ i₂) (cut : A × A → Com)
    {n : ℝ} (hn : ∀ y, (#{z | cut z = y} : ℝ) ≤ n) :
    Spread (fun (ω : K → Perm A) a => cut (ω i₀ a + ω i₁ a, ω i₀ a + ω i₂ a)) (n * p ^ 2) k := by
  intro s y hs
  refine (pr_union_le (Fintype.piFinset fun a : s => ({z | cut z = y a} : Finset _)) (r := p ^ #s * p ^ #s)
    (fun z ω => ∀ a : s, (ω i₀ a + ω i₁ a, ω i₀ a + ω i₂ a) = z a) (fun ω e => ⟨_, by simpa using e, fun _ => rfl⟩)
    fun z _ => ?_).trans ?_
  · let z' (a : A) : A × A := if h : a ∈ s then z ⟨a, h⟩ else 0
    have a1 := pr_and_le h i₁ (E := fun _ => True) (t := fun ω a => (z' a).1 - ω i₀ a) s hs (by simp) (by simp [mx, n₁])
    have a2 := pr_and_le h i₂ (E := fun ω => True ∧ ∀ a ∈ s, ω i₁ a = (z' a).1 - ω i₀ a) (t := fun ω a => (z' a).2 - ω i₀ a) s hs
      (by simp [mx, n₂, n₃]) (by simp [mx, n₂])
    refine le_trans (pr_mono fun ω e => ?_) (a2.trans ?_)
    refine ⟨⟨trivial, fun a ha => ?_⟩, fun a ha => ?_⟩
    · simp [z', ha, ← e ⟨a, ha⟩]
    · simp [z', ha, ← e ⟨a, ha⟩]
    · gcongr; exact a1.trans (by simp [pr])
  · rw [Fintype.card_piFinset, Nat.cast_prod, mul_pow, ← pow_mul, mul_comm 2, pow_mul, sq]
    gcongr
    simpa using prod_le_prod₀ (s := (univ : Finset s)) (g := fun _ => n) (fun _ _ => Nat.cast_nonneg _) fun a _ => hn (y a)
end Vrf.Vole.Aes
