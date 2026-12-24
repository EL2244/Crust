import FlatLedger.AcceptedViewReach
/-! The uniform-view property as a statement on laws; the count of theta. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace FlatLedger.PaymentProof
open TapeTheorems

theorem uniform_map {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (f : α → β) (N : ℕ)
    (h : ∀ b, #{a | f a = b} = N) (g : β → ℝ) : (Law.uniform α).E (fun a => g (f a)) = (Law.uniform β).E g := by
  have s : ∀ g : β → ℝ, ∑ a, g (f a) = N * ∑ b, g b := fun g => by
    rw [← sum_fiberwise' univ f g, mul_sum]
    exact sum_congr rfl fun b _ => by rw [sum_const, h, nsmul_eq_mul]
  have c : (Fintype.card α : ℝ) = N * Fintype.card β := by simpa using s fun _ => 1
  have a0 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Law.E, Law.uniform, ← mul_sum, s]
  rw [c] at a0 ⊢
  have := left_ne_zero_of_mul a0
  have := right_ne_zero_of_mul a0
  field_simp

/-- If every proper divisor of [K:k] divides g, all but |k|^g elements have full degree. -/
theorem card_full {k K : Type} [Field k] [Field K] [Algebra k K] [Fintype k] [Fintype K] {g : ℕ} (g0 : g ≠ 0)
    (h : ∀ d, d ∣ Module.finrank k K → d ≠ Module.finrank k K → d ∣ g) :
    Fintype.card K ≤ Fintype.card {θ : K // (minpoly k θ).natDegree = Module.finrank k K} + Fintype.card k ^ g := by
  haveI : Module.Finite k K := Module.Finite.of_finite
  have q1 : 1 < Fintype.card k ^ g := Nat.one_lt_pow g0 Fintype.one_lt_card
  have := roots_sub (fun θ : K => ¬ (minpoly k θ).natDegree = Module.finrank k K) (FiniteField.X_pow_card_sub_X_ne_zero K q1)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K q1, filter_true_of_mem, card_univ, Fintype.card_subtype_compl] at this
  · omega
  rintro ⟨θ, hθ⟩ -
  have hi : IsIntegral k θ := Algebra.IsIntegral.isIntegral θ
  obtain ⟨m, hm⟩ := h _ (minpoly.degree_dvd hi) hθ
  haveI : Fintype (IntermediateField.adjoin k {θ}) := Fintype.ofFinite _
  have e := FiniteField.pow_card_pow m (⟨θ, IntermediateField.mem_adjoin_simple_self k θ⟩ : IntermediateField.adjoin k {θ})
  rw [Module.card_eq_pow_finrank (K := k), IntermediateField.adjoin.finrank hi, ← pow_mul, ← hm] at e
  simpa [sub_eq_zero] using congrArg Subtype.val e

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Finite B] {P : Par k B K F Inst}

/-- Each message of the prover reads earlier challenges only. -/
theorem causal (X : Inst) (ω : P.Orc) (ρ ρ' : P.Coins) (a : ρ.α = ρ'.α) (u : ρ.u = ρ'.u) :
    (P.view X ρ ω).g = (P.view X ρ' ω).g ∧ (P.view X ρ ω).p 0 = (P.view X ρ' ω).p 0 ∧ (ρ.r 0 = ρ'.r 0 →
      (P.view X ρ ω).p 1 = (P.view X ρ' ω).p 1 ∧ (ρ.r 1 = ρ'.r 1 → (P.view X ρ ω).p 2 = (P.view X ρ' ω).p 2 ∧ (ρ.r = ρ'.r →
        (P.view X ρ ω).v = (P.view X ρ' ω).v ∧ (P.view X ρ ω).v0 = (P.view X ρ' ω).v0 ∧ (ρ.θ = ρ'.θ → ρ.ξ = ρ'.ξ →
          (P.view X ρ ω).z = (P.view X ρ' ω).z)))) := by
  simp only [view, TT, Matrix.cons_val, a, u, true_and]
  exact fun h => ⟨by rw [h], fun h' => ⟨by rw [h, h'], fun e => ⟨by rw [e], by rw [e], fun b c => by rw [e, b, c]⟩⟩⟩

namespace Hid
variable (H : P.Hid) {X : Inst} {wt : P.Wit}
theorem fibre (rel : P.Rel X wt) {ρ : P.Coins} {V : P.View} (acc : P.Accept X ρ V) :
    {ω | H.Hon wt ω ∧ P.view X ρ ω = V}.ncard = {δ | H.Ker ρ δ}.ncard := by
  obtain ⟨ω, h, rfl⟩ := H.reach rel acc
  rw [← Set.ncard_image_of_injective {δ | H.Ker ρ δ} (add_right_injective ω)]
  congr 1
  ext ω'
  constructor
  · rintro ⟨h', e⟩
    exact ⟨ω' - ω, (H.view_add X ρ ω (h'.sub h)).1 (by rwa [add_sub_cancel]), add_sub_cancel _ _⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨h.add hδ.1, (H.view_add X ρ ω hδ.1).2 hδ⟩
instance hon_finite : Finite {ω // H.Hon wt ω} := by
  haveI : Finite (degreeLT B P.kk) := Finite.of_equiv _ (degreeLTEquiv B P.kk).toEquiv.symm
  exact Finite.of_injective (β := (Option P.I → degreeLT B P.kk) × (P.S → degreeLT B P.kk))
    (fun ω => (fun i => ⟨_, mem_degreeLT.2 (ω.2.df i)⟩, fun s => ⟨_, mem_degreeLT.2 (ω.2.du s)⟩)) fun a b e =>
      Subtype.ext (Prod.ext (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i))
        (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd e) i)))
theorem hon_nonempty (rel : P.Rel X wt) : Nonempty {ω // H.Hon wt ω} := by
  let W : P.Tab := Sum.elim (Sum.elim wt 0) 0
  have z : (0 : B[X]).degree < P.kk := (PolyMultLevels.deg_lt_iff _ _).2 (Or.inl rfl)
  have t : P.tab (fun i => i.elim 0 (P.pack W)) = W := funext fun row => by
    cases e : P.loc row with
    | some ic => simp only [tab, e, Option.elim]; exact H.pack_loc W e
    | none =>
      simp only [tab, e, Option.elim]
      rcases row with (a | b) | b
      exacts [(rel.1 a e).symm, rfl, rfl]
  refine ⟨(fun i => i.elim 0 (P.pack W), 0), ?_, fun _ => z, fun a j _ => by rw [t]; rfl,
    fun i c n j _ => congrFun (pack_free W n) j, fun b j _ => by rw [t]; rfl, fun e b j _ => by rw [t]; rfl, ?_⟩
  · rintro (_ | i)
    exacts [z, H.pack_deg W i]
  · rw [t]; simp [Par.pad, Ψ, w0, wide, W]
include H in
theorem acc_ok (rel : P.Rel X wt) (ρ : P.Coins) : Finite {V // P.Accept X ρ V} ∧ Nonempty {V // P.Accept X ρ V} :=
  ⟨Finite.of_surjective (fun ω : {ω // H.Hon wt ω} => ⟨_, H.complete rel ω.2 ρ⟩) fun V =>
    let ⟨ω, h, e⟩ := H.reach rel V.2; ⟨⟨ω, h⟩, Subtype.ext e⟩,
   (H.hon_nonempty rel).map fun ω => ⟨_, H.complete rel ω.2 ρ⟩⟩

/-- **Uniform view**, for all challenges: on any witness, the view of a uniform honest oracle is uniform on the
accepted views, a set fixed by instance and challenges. (Both sets are finite and not empty: hon_finite,
hon_nonempty, acc_ok.) -/
theorem uniform_view_form (rel : P.Rel X wt) (ρ : P.Coins) [Fintype {ω // H.Hon wt ω}] [Nonempty {ω // H.Hon wt ω}]
    [Fintype {V // P.Accept X ρ V}] [Nonempty {V // P.Accept X ρ V}] (g : P.View → ℝ) :
    (Law.uniform {ω // H.Hon wt ω}).E (fun ω => g (P.view X ρ ω)) = (Law.uniform {V // P.Accept X ρ V}).E fun V => g V := by
  refine uniform_map (β := {V // P.Accept X ρ V}) (fun ω : {ω // H.Hon wt ω} => ⟨_, H.complete rel ω.2 ρ⟩)
    {δ | H.Ker ρ δ}.ncard (fun V => ?_) fun V => g V
  rw [← H.fibre rel V.2, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext ω
  simp [Subtype.ext_iff, and_comm]
end Hid
end Par
end FlatLedger.PaymentProof
