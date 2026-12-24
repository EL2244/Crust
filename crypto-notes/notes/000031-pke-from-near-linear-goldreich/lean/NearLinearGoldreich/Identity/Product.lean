import NearLinearGoldreich.Identity.Product.TwoToOne
import NearLinearGoldreich.Identity.Product.ThreeToTwo

/-! # A product of a few factors (Lemma 13.1)

Three factors are replaced by two until only two are left, and these are replaced by one. Each step divides the number
of ignored bits by 3u + 1, where u can be an arbitrarily small power of the length. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {Ω Z ι Seen : Type} [Fintype ι] {u f l a n : ℕ} {S : Setting Ω (Z × Team u f)} {see : ι → Ω → Seen}

/-- The products of one member of each class. -/
def Class.prod {t : ℕ} (G : Fin t → Class Ω) : Class Ω :=
  fun e h => ∃ (d : Fin t → ℕ) (g : Fin t → Ω → F2), ∑ i, d i = e ∧ (∀ i, G i (d i) (g i)) ∧ h = ∏ i, g i

/-- The induction. Two factors, which ignore c₀ and c₁, are being worked on, and t more are waiting. -/
theorem reduces_product (players : S.HasPlayers see) (referee : ∀ l, 0 < l → l ≤ a → HasReferee u l) (hu : 0 < u) (hl : 0 < l)
    (hf : f ≤ l) (t : ℕ) (ht : t ≤ 3) {α : Type} {b m : ℕ} (c₀ c₁ : Z → V b) (r : Z → α) (c : Z → Fin t → V a) (G : Fin t → Class Ω)
    (long : (3 * u + 1) ^ (t + 2) * l ≤ b) (le : b ≤ a) (fits : Fits Prod.snd m fun p : Z × Team u f => r p.1)
    (short : 2 * b + m + t * a ≤ n + l)
    (waiting : ∀ i e g, G i e g → g ∈ S.View e fun p => (c₀ p.1, c₁ p.1, r p.1, without i (c p.1), p.2)) :
    Reduces S see n ((2 * u + 1) ^ (t + 2)) (.prod G)
      ((S.Of fun p => (c₁ p.1, r p.1, c p.1, p.2)).mul (S.Of fun p => (c₀ p.1, r p.1, c p.1, p.2))) := by
  induction t generalizing α b m with
  | zero =>
    have none (z z' : Z) : c z = c z' := funext fun i => i.elim0
    obtain ⟨J, _, list, few, eq⟩ := ((two_to_one (n := n) players (fun l pos h => referee l pos (h.trans le)) hu hl hf
      (le_trans (le_of_eq (by ring)) long) c₀ c₁ fits (by omega)).mono (N' := (2 * u + 1) ^ (0 + 2)) (le_of_eq (by ring))).views
      (v' := fun p => (c₁ p.1, r p.1, c p.1, p.2)) (w' := fun p => (c₀ p.1, r p.1, c p.1, p.2)) (by read_off) (by read_off)
    exact ⟨J, _, list, few, fun e e' g h hg ⟨_, _, _, _, hh⟩ => eq e e' g h hg (hh.trans (by simp))⟩
  | succ t ih =>
    replace ih := @ih (Nat.le_of_succ_le ht)
    rw [pow_succ', mul_assoc] at long
    have shorter : (3 * u + 1) ^ (t + 2) * l ≤ a := ((Nat.le_mul_of_pos_left _ (by omega)).trans long).trans le
    have shorter' : (3 * u + 1) ^ (t + 2) * l ≤ b := (Nat.le_mul_of_pos_left _ (by omega)).trans long
    rw [add_one_mul] at short
    obtain ⟨tail, all, first, later⟩ : ∃ tail : Z → Fin t → V a, (∀ z z', c z 0 = c z' 0 → tail z = tail z' → c z = c z') ∧
        (∀ z z', tail z = tail z' → without 0 (c z) = without 0 (c z')) ∧
        ∀ (i : Fin t) z z', c z 0 = c z' 0 → without i (tail z) = without i (tail z') → without i.succ (c z) = without i.succ (c z') :=
      ⟨fun z i => c z i.succ, fun z z' h h' => funext (Fin.cases h (congrFun h')),
        fun z z' h => without_eq.2 (Fin.cases (fun h => absurd rfl h) fun j _ => congrFun h j),
        fun i z z' h h' => without_eq.2 (Fin.cases (fun _ => h) fun j hj => without_eq.1 h' j fun e => hj (e ▸ rfl))⟩
    obtain ⟨J, _, list, few, eq⟩ := three_to_two (S := S) (see := see) (n := n) (N := (2 * u + 1) ^ (t + 2))
      (H := .prod fun i => G i.succ) (m' := 2 * b + a + m - 2 * ((3 * u + 1) ^ (t + 2) * l))
      (referee _ (by positivity) shorter) hu long (long.trans le) c₀ c₁ (c · 0) (fun p => (tail p.1, p.2)) fits (by omega)
      fun d₀ d₁ r' fits' det => ih d₀ d₁ r' tail _ le_rfl shorter fits' (by omega) fun i e g hg =>
        view_imp (waiting i.succ e g hg) fun p q h => by
          have := det p.1 q.1
          have := later i p.1 q.1
          clear ih det later waiting
          simp only [Prod.mk.injEq] at *
          grind
    clear ih later
    rw [← pow_succ'] at few eq
    refine ⟨J, _, list, few, ?_⟩
    rintro e _ _ _ ⟨e₁, e₂, P, Q, le, hP, hQ, rfl⟩ ⟨d, g, rfl, hg, rfl⟩
    have hR := waiting 0 _ _ (hg 0)
    have key := eq (e + d 0) (∑ i : Fin t, d i.succ) (P * Q * g 0) (∏ i : Fin t, g i.succ)
    clear eq waiting
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ← mul_assoc, ← add_assoc e]
    exact key ⟨e, d 0, _, _, le_rfl, ⟨e₁, e₂, P, Q, le, view_imp hP (by clear key; read_off), view_imp hQ (by clear key; read_off), rfl⟩,
      view_imp hR (by clear key; read_off), rfl⟩ ⟨fun i => d i.succ, fun i => g i.succ, rfl, fun i => hg i.succ, rfl⟩

/-- **Lemma 13.1**, for t + 2 ≤ 5 factors. Factor i ignores part i of the address. Then there are a few lists,
each l bits shorter than the address, such that the product is a sum of functions of one list and the blocks, plus a few
cylinder intersections. -/
theorem few_factors (players : S.HasPlayers see) (referee : ∀ l, 0 < l → l ≤ a → HasReferee u l) (hu : 0 < u) (hl : 0 < l)
    (hf : f ≤ l) {t m : ℕ} (ht : t ≤ 3) {α : Type} (part : Z → Fin (t + 2) → V a) (r : Z → α) (long : (3 * u + 1) ^ (t + 2) * l ≤ a)
    (fits : Fits Prod.snd m fun p : Z × Team u f => r p.1) (short : (t + 2) * a + m ≤ n + l) :
    ∃ (J : Type) (_ : Fintype J) (list : J → Z × Team u f → V n), Fintype.card J ≤ (2 * u + 1) ^ (t + 2) ∧
      ∀ (e : ℕ) (g : Fin (t + 2) → Ω → F2), (∀ i, g i ∈ S.View e fun p => (without i (part p.1), r p.1, p.2)) →
        ∃ v ∈ ⨆ j, S.View ((t + 2) * e) fun p => (list j p, p.2), ∃ c, SumOf (IsCylinder see) ((2 * u + 1) ^ (t + 2)) c ∧
          ∏ i, g i = v + c := by
  obtain ⟨J, _, list, few, eq⟩ := reduces_product (n := n) players referee hu hl hf t ht (part · 0) (part · (Fin.succ 0)) r
    (fun z i => part z i.succ.succ) (fun i => S.Of fun p => (without i.succ.succ (part p.1), r p.1, p.2)) long le_rfl fits
    (by rw [add_mul] at short; omega) fun i e g hg => view_imp hg fun p q h => by
      simp only [Prod.mk.injEq, without_eq] at h ⊢
      exact ⟨Fin.cases (fun _ => h.1) (Fin.cases (fun _ => h.2.1) fun j hj => h.2.2.2.1 j fun e => hj (e ▸ rfl)), h.2.2.1, h.2.2.2.2⟩
  refine ⟨J, _, list, few, fun e g hg => ?_⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc, show (t + 2) * e = e + e + t * e by ring]
  refine eq _ _ _ _ ⟨e, e, _, _, le_rfl, view_imp (hg _) fun p q h => ?_, view_imp (hg _) fun p q h => ?_, rfl⟩
    ⟨fun _ => e, _, by simp, fun i => hg _, rfl⟩
  all_goals simp only [Prod.mk.injEq, without_eq] at h ⊢
  · exact ⟨Fin.cases (fun h => absurd rfl h) (Fin.cases (fun _ => h.1) fun j _ => congrFun h.2.2.1 j), h.2.1, h.2.2.2⟩
  · exact ⟨Fin.cases (fun _ => h.1) (Fin.cases (fun h => absurd rfl h) fun j _ => congrFun h.2.2.1 j), h.2.1, h.2.2.2⟩

end NearLinearGoldreich.Shortening
