import Vrf.Symmetric.Keys.Proof.Steps
/-! # Commitments of two calls: two keys and two columns give four places of the cipher -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Ideal Finset
open scoped ENNReal
variable {κ X : Type} [AddCommGroup X]

/-- Call `i` of the key `k` at the seed `s` reads the place `cell s i k` and adds `off k`. -/
structure Grid (κ X : Type) [AddCommGroup X] where
  (S K : Type) [finS : Fintype S] [finK : Fintype K] (good : S → Prop) (cell : S → Bool → K → κ × X) (off : K → X)
  apart : ∀ s i k k', good s → cell s i k ≠ cell s (!i) k'
  inj : ∀ s i, (cell s i).Injective
  inj' : ∀ s i k k', (cell s i k).1 = (cell s i k').1 → off k = off k' → k = k'
attribute [instance] Grid.finS Grid.finK
namespace Grid
variable (G : Grid κ X)
def val (E : κ → Equiv.Perm X) (s : G.S) (i : Bool) (k : G.K) : X := E (G.cell s i k).1 (G.cell s i k).2 + G.off k
def amb (E : κ → Equiv.Perm X) (c : G.S × (Bool → X)) : Prop := G.good c.1 ∧ Twice fun k => ∀ i, G.val E c.1 i k = c.2 i
/-- No two keys agree in both columns with both places of one column read. -/
def Clean (T : Entries κ X) (E : κ → Equiv.Perm X) : Prop := ¬ ∃ s i k k', G.good s ∧ k ≠ k' ∧
  In T (G.cell s i k) ∧ In T (G.cell s i k') ∧ ∀ j, G.val E s j k = G.val E s j k'
/-- The calls that can read the place `u`. -/
def users (u : κ × X) : Finset (G.S × Bool) := univ.filter fun c => G.good c.1 ∧ ∃ k, G.cell c.1 c.2 k = u
theorem mem_users {u c} : c ∈ G.users u ↔ G.good c.1 ∧ ∃ k, G.cell c.1 c.2 k = u := by simp [users]
theorem users_le (h : ∀ s i k s' i' k', G.good s → G.good s' → G.cell s i k = G.cell s' i' k' → (s, i) = (s', i')) (u) :
    ((G.users u).card : ℝ≥0∞) ≤ 1 := Nat.cast_le_one.2 (card_le_one.2 fun _ ha _ hb =>
  have ⟨g, k, e⟩ := G.mem_users.1 ha; have ⟨g', k', e'⟩ := G.mem_users.1 hb; h _ _ k _ _ k' g g' (e.trans e'.symm))
variable [Fintype κ] [Fintype X] [Nonempty X] {T : Entries κ X}
theorem link (hT : Valid T) {s i k k'} (ne : k ≠ k') (h : ¬ (In T (G.cell s i k) ∧ In T (G.cell s i k'))) {d : ℕ}
    (hd : T.length + 1 ≤ d) : mean (posterior T) (fun E => ind (G.val E s i k = G.val E s i k')) ≤ rest X d := by
  wlog out : ¬ In T (G.cell s i k') generalizing k k'
  · simpa only [eq_comm] using this ne.symm (fun x => h x.symm) fun x => h ⟨x, not_not.1 out⟩
  refine le_trans (mean_ind_mono _ fun E _ e => ?_) (post_link hT out ((G.inj s i).ne ne) (· + G.off k - G.off k') hd)
  exact eq_sub_of_add_eq e.symm
theorem step (hT : Valid T) (z) {μ : ℝ≥0∞} (hμ : ∀ u, (G.users u).card ≤ μ) {d : ℕ} (hd : T.length + 2 ≤ d) :
    mean (posterior T) (fun E => ind (G.Clean T E ∧ ¬ G.Clean (entry z (answer E z) :: T) E)) ≤
      T.length * (μ * (rest X d * rest X d)) := by
  by_cases hz : New T z
  swap
  · refine le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun E hE ⟨c, n⟩ => n fun ⟨s, i, k, k', g, ne, a, b, v⟩ => ?_) zero_le
    have back {u} (h : In (entry z (answer E z) :: T) u) : In T u :=
      h.imp fun y hy => (List.mem_cons.1 hy).elim (fun e => by rw [e]; exact listed (fits_of_mem hT hE) hz) id
    exact c ⟨s, i, k, k', g, ne, back a, back b, v⟩
  let ev (x : κ × X × X) (c : G.S × Bool) (E : κ → Equiv.Perm X) : Prop := ∃ k k', G.cell c.1 c.2 k' = (x.1, x.2.1) ∧ k ≠ k' ∧
    entry z (answer E z) = ((G.cell c.1 c.2 k).1, (G.cell c.1 c.2 k).2, x.2.2 + G.off k' - G.off k) ∧
    ¬ (In T (G.cell c.1 (!c.2) k) ∧ In T (G.cell c.1 (!c.2) k')) ∧ G.val E c.1 (!c.2) k = G.val E c.1 (!c.2) k'
  refine le_trans (mean_ind_mono _ (E' := fun E => ∃ x ∈ T.toFinset, ∃ c ∈ G.users (x.1, x.2.1), ev x c E) fun E hE ⟨c, n⟩ => ?_)
    ((mean_union _ _ _ fun x _ => (mean_union _ _ _ (c := rest X d * rest X d) fun c hc => ?_).trans
      (mul_le_mul_left (hμ _) _)).trans (mul_le_mul_left (Nat.cast_le.2 T.toFinset_card_le) _))
  · have fit := fits_of_mem hT hE
    obtain ⟨s, i, k, k', g, ne, a, b, v⟩ := not_not.1 n
    wlog out : ¬ In T (G.cell s i k) generalizing k k'
    · exact this k' k ne.symm b a (fun j => (v j).symm) fun x => c ⟨s, i, k, k', g, ne, not_not.1 out, x, v⟩
    obtain ⟨y, hy⟩ := a
    have new := (List.mem_cons.1 hy).resolve_right fun h => out ⟨y, h⟩
    obtain ⟨y', hy'⟩ := b
    have old := (List.mem_cons.1 hy').resolve_left fun h => ne (G.inj s i
      (Prod.ext (congrArg (·.1) (new.trans h.symm)) (congrArg (·.2.1) (new.trans h.symm))))
    refine ⟨_, List.mem_toFinset.2 old, (s, i), mem_filter.2 ⟨mem_univ _, g, k', rfl⟩, k, k', rfl, ne, ?_,
      fun h => c ⟨s, !i, k, k', g, ne, h.1, h.2, v⟩, v _⟩
    have e₁ : E _ _ = y := fits_cons.2 ⟨fit, rfl⟩ _ hy
    have e₂ : E _ _ = y' := fit _ old
    have := v i
    rw [val, val, e₁, e₂] at this
    rw [← new, ← this, add_sub_cancel_right]
  · by_cases some : ∃ E, ev x c E
    swap
    · exact le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun E _ h => some ⟨E, h⟩) zero_le
    obtain ⟨E₀, k, k', at', ne, new, out, -⟩ := some
    refine le_trans (mean_ind_mono _ ?_) (post_then hT hz (answer E₀ z)
      (fun E => G.val E c.1 (!c.2) k = G.val E c.1 (!c.2) k') (by omega) fun ok => G.link ok ne ?_ hd)
    · intro E _ ⟨l, l', at₂, _, new₂, _, v⟩
      obtain rfl := G.inj _ _ (at'.trans at₂.symm)
      generalize answer E z = r at *; generalize answer E₀ z = r₀ at *
      rcases z with ⟨a, z | z⟩ <;> simp only [entry, Prod.mk.injEq] at new new₂
      · obtain rfl := G.inj _ _ (Prod.ext (new.1.symm.trans new₂.1) (new.2.1.symm.trans new₂.2.1))
        exact ⟨new₂.2.2.trans new.2.2.symm, v⟩
      · obtain rfl := G.inj' _ _ _ _ (new.1.symm.trans new₂.1) (sub_right_injective (new.2.2.symm.trans new₂.2.2))
        exact ⟨new₂.2.1.trans new.2.1.symm, v⟩
    · have back {l} (h : In (entry z (answer E₀ z) :: T) (G.cell c.1 (!c.2) l)) : In T (G.cell c.1 (!c.2) l) :=
        h.imp fun y hy => (List.mem_cons.1 hy).resolve_left fun e => G.apart c.1 c.2 k l (mem_filter.1 hc).2.1
          (Prod.ext (congrArg (·.1) (e.trans new)).symm (congrArg (·.2.1) (e.trans new)).symm)
      exact fun h => out ⟨back h.1, back h.2⟩
theorem last (hT : Valid T) (c : G.S × (Bool → X)) {h : ℕ} (hh : T.length ≤ h) :
    mean (posterior T) (fun E => ind (G.Clean T E ∧ G.amb E c)) ≤
      ((Fintype.card G.K + h ^ 2 / 4 : ℕ) : ℝ≥0∞) * (rest X (h + 1) * rest X (h + 1)) := by
  by_cases g : G.good c.1
  swap
  · exact le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun E _ h => g h.2.1) zero_le
  let ent (i k) : κ × X × X := ((G.cell c.1 i k).1, (G.cell c.1 i k).2, c.2 i - G.off k)
  let R (i) := univ.filter fun k => ent i k ∈ T
  have small : (R true).card * (R false).card ≤ h ^ 2 / 4 := by
    have inj (i) : Function.Injective (ent i) := fun k k' e => G.inj _ i (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e))
    have : ((R true).image (ent true) ∪ (R false).image (ent false)).card ≤ h :=
      (card_le_card (t := T.toFinset) (by simp +contextual [R, union_subset_iff, image_subset_iff])).trans (T.toFinset_card_le.trans hh)
    rw [card_union_of_disjoint, card_image_of_injective _ (inj _), card_image_of_injective _ (inj _)] at this
    · rw [Nat.le_div_iff_mul_le (by decide)]
      nlinarith [sq_nonneg (((R true).card : ℤ) - (R false).card), Nat.pow_le_pow_left this 2]
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨k, _, rfl⟩ := mem_image.1 hx; obtain ⟨k', _, e⟩ := mem_image.1 hx'
      exact G.apart c.1 false k' k g (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e))
  refine le_trans (mean_ind_mono _ (E' := fun E => ∃ r ∈ univ.diag ∪ R true ×ˢ R false, ¬ In T (G.cell c.1 false r.1) ∧
      ¬ In T (G.cell c.1 true r.2) ∧ G.val E c.1 false r.1 = c.2 false ∧ G.val E c.1 true r.2 = c.2 true) fun E hE ⟨cl, _, k, k', ne, a, b⟩ => ?_)
    ((mean_union _ _ _ fun r _ => ?_).trans (mul_le_mul_left (Nat.cast_le.2 ((card_union_le _ _).trans ?_)) _))
  · have col (i) : ¬ (In T (G.cell c.1 i k) ∧ In T (G.cell c.1 i k')) := fun h =>
      cl ⟨c.1, i, k, k', g, ne, h.1, h.2, fun j => (a j).trans (b j).symm⟩
    have mem {i l} (v : G.val E c.1 i l = c.2 i) (h : In T (G.cell c.1 i l)) : l ∈ R i := by
      obtain ⟨y, hy⟩ := h
      have : E _ _ = y := fits_of_mem hT hE _ hy
      rw [val, this] at v
      exact mem_filter.2 ⟨mem_univ _, by simp only [ent]; rwa [← v, add_sub_cancel_right]⟩
    have c0 := col false; have c1 := col true
    by_cases p : In T (G.cell c.1 false k) <;> by_cases q : In T (G.cell c.1 true k)
    · exact ⟨(k', k'), by simp, by tauto, by tauto, b _, b _⟩
    · by_cases q' : In T (G.cell c.1 true k')
      · exact ⟨(k', k), mem_union_right _ (mem_product.2 ⟨mem (b _) q', mem (a _) p⟩), by tauto, q, b _, a _⟩
      · exact ⟨(k', k'), by simp, by tauto, q', b _, b _⟩
    · by_cases p' : In T (G.cell c.1 false k')
      · exact ⟨(k, k'), mem_union_right _ (mem_product.2 ⟨mem (a _) q, mem (b _) p'⟩), p, by tauto, a _, b _⟩
      · exact ⟨(k', k'), by simp, p', by tauto, b _, b _⟩
    · exact ⟨(k, k), by simp, p, q, a _, a _⟩
  · by_cases o : ¬ In T (G.cell c.1 false r.1) ∧ ¬ In T (G.cell c.1 true r.2)
    · exact le_trans (mean_ind_mono _ fun E _ h => ⟨eq_sub_of_add_eq h.2.2.1, eq_sub_of_add_eq h.2.2.2⟩)
        (post_two hT o.1 o.2 (G.apart _ false _ _ g) _ _ (by omega))
    · exact le_of_eq_of_le ((mean_ind_eq_zero _ _).2 fun E _ h => o ⟨h.1, h.2.1⟩) zero_le
  · rw [diag_card, card_univ, card_product]; omega
end Grid
end Vrf.Symmetric.Keys
