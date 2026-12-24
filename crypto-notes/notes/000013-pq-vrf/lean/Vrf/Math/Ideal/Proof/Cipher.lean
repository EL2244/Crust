import Vrf.Math.Ideal.Proof.Lazy
import Vrf.Math.Ideal.Proof.UnifOn
/-! # An ideal cipher drawn as it is read -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {K B : Type} [Fintype K] [Fintype B]

/-- The cipher has the listed entries. -/
def Fits (T : Entries K B) (E : K → Equiv.Perm B) : Prop := ∀ e ∈ T, E e.1 e.2.1 = e.2.2
/-- The ciphers that have the listed entries. -/
def fitting (T : Entries K B) : Finset (K → Equiv.Perm B) := Finset.univ.filter (Fits T)
/-- The law of the cipher given the entries. -/
def posterior (T : Entries K B) : PMF (K → Equiv.Perm B) := unifOn (fitting T)
/-- Some cipher has the listed entries. -/
def Valid (T : Entries K B) : Prop := ∃ E, Fits T E
/-- The answer of a cipher to a call. -/
abbrev answer (E : K → Equiv.Perm B) (z : K × (B ⊕ B)) : B := (World.cipher K B).g E z
/-- No entry answers the call. -/
def New (T : Entries K B) (z : K × (B ⊕ B)) : Prop := ∀ b, entry z b ∉ T

theorem mem_fitting {T : Entries K B} {E} : E ∈ fitting T ↔ Fits T E := by simp [fitting]
theorem fits_entry (z : K × (B ⊕ B)) (b : B) (E : K → Equiv.Perm B) :
    E (entry z b).1 (entry z b).2.1 = (entry z b).2.2 ↔ answer E z = b := by
  rcases z with ⟨k, x | y⟩
  · rfl
  · exact ((E k).symm_apply_eq.trans eq_comm).symm
theorem fits_cons {T : Entries K B} {z b E} : Fits (entry z b :: T) E ↔ Fits T E ∧ answer E z = b := by
  rw [Fits, List.forall_mem_cons, fits_entry, and_comm]; rfl
theorem fitting_cons (T : Entries K B) (z b) : fitting (entry z b :: T) = (fitting T).filter (answer · z = b) := by
  ext E; simp [mem_fitting, fits_cons]
omit [Fintype K] in
theorem allowed_listed {T : Entries K B} {z} (h : ¬ New T z) {b} : b ∈ allowed T z ↔ entry z b ∈ T := by
  simp only [New, not_forall, not_not] at h
  rcases z with ⟨k, x | y⟩ <;> simp only [entry] at h <;> simp [allowed, h, entry]
omit [Fintype K] in
theorem allowed_new_inl {T : Entries K B} {k x} (h : New T (k, .inl x)) {y} :
    y ∈ allowed T (k, .inl x) ↔ ∀ x', (k, x', y) ∉ T := by
  have : ¬ ∃ y, (k, x, y) ∈ T := fun ⟨y, hy⟩ => h y hy
  simp [allowed, this]
omit [Fintype K] in
theorem allowed_new_inr {T : Entries K B} {k y} (h : New T (k, .inr y)) {x} :
    x ∈ allowed T (k, .inr y) ↔ ∀ y', (k, x, y') ∉ T := by
  have : ¬ ∃ x, (k, x, y) ∈ T := fun ⟨x, hx⟩ => h x hx
  simp [allowed, this]
theorem Fits.answer_eq {T : Entries K B} {E} (hE : Fits T E) {z b} (h : entry z b ∈ T) : answer E z = b :=
  (fits_entry z b E).1 (hE _ h)
theorem answer_allowed {T : Entries K B} {E} (hE : Fits T E) (z) : answer E z ∈ allowed T z := by
  by_cases h : New T z
  · rcases z with ⟨k, x | y⟩
    · refine (allowed_new_inl h).2 fun x' hx => h (E k x) ?_
      obtain rfl : x' = x := (E k).injective (hE _ hx)
      exact hx
    · refine (allowed_new_inr h).2 fun y' hy => h ((E k).symm y) ?_
      obtain rfl : y = y' := ((E k).apply_symm_apply y).symm.trans (hE _ hy)
      exact hy
  · rw [allowed_listed h]
    obtain ⟨b, hb⟩ := not_forall.1 h
    rw [hE.answer_eq (not_not.1 hb)]; exact not_not.1 hb
theorem Valid.allowed_nonempty {T : Entries K B} (h : Valid T) (z) : (allowed T z).Nonempty :=
  h.elim fun _ hE => ⟨_, answer_allowed hE z⟩
/-- A listed call has one answer. -/
theorem Valid.allowed_eq {T : Entries K B} (h : Valid T) {z b} (hb : entry z b ∈ T) : allowed T z = {b} := by
  obtain ⟨E, hE⟩ := h
  ext c
  rw [allowed_listed fun hn => hn b hb, Finset.mem_singleton]
  exact ⟨fun hc => (hE.answer_eq hc).symm.trans (hE.answer_eq hb), fun e => e ▸ hb⟩

theorem fibre_le {T : Entries K B} (z) {b b' : B} (hb : b ∈ allowed T z) (hb' : b' ∈ allowed T z) :
    ((fitting T).filter (answer · z = b)).card ≤ ((fitting T).filter (answer · z = b')).card := by
  by_cases h : New T z
  · rcases z with ⟨k, x | y⟩
    · rw [allowed_new_inl h] at hb hb'
      refine Finset.card_le_card_of_injOn (fun E => update E k (Equiv.swap b b' * E k)) (fun E hE => ?_) fun E _ E' _ e => ?_
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_fitting] at hE ⊢
        refine ⟨fun ⟨k', x', y'⟩ he => ?_, ?_⟩
        · have := hE.1 _ he
          by_cases hk : k' = k
          · subst hk
            simp only [update_self, Equiv.Perm.mul_apply] at this ⊢
            rw [this, Equiv.swap_apply_of_ne_of_ne (a := b) (b := b') (x := y') (fun e => hb x' (e ▸ he)) fun e => hb' x' (e ▸ he)]
          · simpa only [update_of_ne hk] using this
        · have : E k x = b := hE.2
          simp [answer, this]
      · funext k'
        have := congrFun e k'
        by_cases hk : k' = k
        · subst hk; simpa using this
        · simpa only [update_of_ne hk] using this
    · rw [allowed_new_inr h] at hb hb'
      refine Finset.card_le_card_of_injOn (fun E => update E k (E k * Equiv.swap b b')) (fun E hE => ?_) fun E _ E' _ e => ?_
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_fitting] at hE ⊢
        refine ⟨fun ⟨k', x', y'⟩ he => ?_, ?_⟩
        · have := hE.1 _ he
          by_cases hk : k' = k
          · subst hk
            simp only [update_self, Equiv.Perm.mul_apply] at this ⊢
            rw [Equiv.swap_apply_of_ne_of_ne (a := b) (b := b') (x := x') (fun e => hb y' (e ▸ he)) fun e => hb' y' (e ▸ he), this]
          · simpa only [update_of_ne hk] using this
        · have : E k b = y := ((E k).symm_apply_eq.1 hE.2).symm
          simp [answer, Equiv.symm_apply_eq, this]
      · funext k'
        have := congrFun e k'
        by_cases hk : k' = k
        · subst hk; simpa using this
        · simpa only [update_of_ne hk] using this
  · rw [allowed_listed h] at hb hb'
    refine Finset.card_le_card fun E hE => ?_
    simp only [Finset.mem_filter, mem_fitting] at hE ⊢
    exact ⟨hE.1, hE.1.answer_eq hb'⟩

theorem Valid.fitting_nonempty {T : Entries K B} (h : Valid T) : (fitting T).Nonempty :=
  h.elim fun E hE => ⟨E, mem_fitting.2 hE⟩
theorem Valid.cons {T : Entries K B} (h : Valid T) {z b} (hb : b ∈ allowed T z) : Valid (entry z b :: T) := by
  obtain ⟨E, hE⟩ := fibre_nonempty h.fitting_nonempty (answer · z) (fun E hE => answer_allowed (mem_fitting.1 hE) z)
    (fun b hb b' hb' => le_antisymm (fibre_le z hb hb') (fibre_le z hb' hb)) hb
  exact ⟨E, mem_fitting.1 (fitting_cons T z b ▸ hE)⟩
omit [Fintype K] [Fintype B] in
theorem valid_nil : Valid ([] : Entries K B) := ⟨fun _ => 1, fun _ h => nomatch h⟩

variable (K B)
theorem cipher_post_nil : posterior ([] : Entries K B) = (World.cipher K B).μ := by
  refine .trans ?_ unifOn_univ; unfold posterior; congr 1; ext E; simp [fitting, Fits]
variable [Nonempty B]
/-- The ideal cipher, drawn as it is read: the record is the list of entries. -/
@[reducible] def Lazy.cipher : Lazy (World.cipher K B) where
  τ := Entries K B
  start := .pure []
  upd z b T := entry z b :: T
  ans z T := unifOn (allowed T z)
  post := posterior
  Ok := Valid
  ok_start T h := by rw [(PMF.mem_support_pure_iff _ _).1 h]; exact valid_nil
  post_start := by
    rw [PMF.pure_bind]; exact cipher_post_nil K B
  ok_upd z T h b hb := h.cons ((mem_unifOn (h.allowed_nonempty z)).1 hb)
  step z T h φ := by
    simp only [posterior, fitting_cons]
    exact mean_unifOn_fibres h.fitting_nonempty (answer · z) (fun E hE => answer_allowed (mem_fitting.1 hE) z)
      (fun b hb b' hb' => le_antisymm (fibre_le z hb hb') (fibre_le z hb' hb)) φ
theorem cipher_lazy : (Lazy.cipher K B).lazy = lazyCipher := rfl
theorem cipher_read : (Lazy.cipher K B).read = readCipher := rfl

theorem lazyCipher_holds : LazyCipher := fun K B _ _ _ _ p => ext_mean fun g => by
  rw [mean_bind, ← cipher_post_nil]
  simpa only [mean_const, cipher_lazy, cipher_read] using (Lazy.cipher K B).joint p valid_nil fun r _ => g r
end Vrf.Ideal
