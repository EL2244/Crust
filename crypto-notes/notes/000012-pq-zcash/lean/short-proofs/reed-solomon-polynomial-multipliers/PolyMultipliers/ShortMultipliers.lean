import PolyMultipliers.ShortMultipleIndependence
/-! Lemmas used by the main theorem for short multipliers. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
lemma fr_map (A : Submodule K V) [FiniteDimensional K A] (f : V →ₗ[K] V') :
    finrank K (A.map f) + finrank K (A ⊓ LinearMap.ker f : Submodule K V) = finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← finrank_map_subtype_eq,
    map_comap_subtype] at h

lemma rank_link [FiniteDimensional K V'] (A : Submodule K V) [FiniteDimensional K A] (f : V →ₗ[K] V')
    (N : Submodule K V') : finrank K (N ⊔ A.map f : Submodule K V') +
      finrank K (A ⊓ N.comap f : Submodule K V) = finrank K N + finrank K A := by
  have h1 := fr_map A (N.mkQ ∘ₗ f)
  have h2 := fr_map (N ⊔ A.map f) N.mkQ
  rw [LinearMap.ker_comp, ker_mkQ, Submodule.map_comp] at h1
  rw [ker_mkQ, Submodule.map_sup, mkQ_map_self, bot_sup_eq, inf_eq_right.2 le_sup_left] at h2
  omega
end

variable {B E : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {M W : Type} [Fintype W]
  {S T : Finset Dom} {κ n e : ℕ} {α : E}

/-- a point `α` off the domain such that no word `β / (X - α)` lies in `F` -/
lemma regular [Infinite E] [Fintype M] {N ν : ℕ} (F : Submodule E (M → Dom → E)) (hN : RS N S ≤ F)
    (hr : finrank E F ≤ finrank E (RS N S : Submodule E (M → Dom → E)) + ν) (hS : N + ν < #S) :
    ∃ α : E, ∀ n ≤ N, ∀ v ∈ F, pm (X - C α) v ∈ RS (n + 1) S → v ∈ RS n S := by
  obtain ⟨A, hA, hc⟩ := (Dom.image (algebraMap B E)).finite_toSet.infinite_compl.exists_subset_card_eq
    (ν + 1)
  by_contra h
  push Not at h
  have h1 : ∀ α, ∃ u ∈ F, ∃ β : M → E, (∀ c, ∀ x ∈ S, ev (X - C α) x * u c x = β c) ∧
      (α ∈ A → ∃ c, β c ≠ 0) := fun α => by
    obtain ⟨n, hn, v, hv, ⟨P, hP⟩, h0⟩ := h α
    have hd : ∀ c, (P c /ₘ (X - C α)).degree < n := fun c => by
      have := (deg_lt_iff _ _).1 (hP c).1
      rw [deg_lt_iff, natDegree_divByMonic _ (monic_X_sub_C α), natDegree_X_sub_C,
        divByMonic_eq_zero_iff (monic_X_sub_C α), degree_X_sub_C, ← Nat.cast_one, deg_lt_iff]
      rcases this with h | h
      · exact Or.inl (Or.inl h)
      · by_cases h' : (P c).natDegree < 1
        · exact Or.inl (Or.inr h')
        · right; omega
    have he : ∀ c, ∀ x ∈ S, ev (X - C α) x * (v c x - ev (P c /ₘ (X - C α)) x) = (P c).eval α :=
      fun c x hx => by
        have := congrArg (ev · x) (modByMonic_add_div (P c) (X - C α))
        simp only [modByMonic_X_sub_C_eq_C_eval, ev_add, ev_C, ev_mul, ← (hP c).2 x hx,
          pm_apply] at this
        linear_combination -this
    refine ⟨v - fun c x => ev (P c /ₘ (X - C α)) x, sub_mem hv (hN (RS_mono hn
      ⟨_, fun c => ⟨hd c, fun _ _ => rfl⟩⟩)), fun c => (P c).eval α, he, fun hα => ?_⟩
    by_contra hz
    push Not at hz
    refine h0 ⟨_, fun c => ⟨hd c, fun x hx => sub_eq_zero.1 ((mul_eq_zero.1
      ((he c x hx).trans (hz c))).resolve_left fun q => hA hα ?_)⟩⟩
    rw [ev_sub, ev_X, ev_C, sub_eq_zero] at q
    exact mem_coe.2 (mem_image.2 ⟨x, x.2, q⟩)
  choose u hu β hβ hne using h1
  have := rank_of_indep u (RS N S) A (fun d ⟨Q, hQ⟩ a ha => by
    obtain ⟨c, hc'⟩ := hne a ha
    have hd : ∀ A' : Finset E, (∏ b ∈ A', (X - C b)).natDegree = #A' := fun A' =>
      natDegree_finsetProd_X_sub_C_eq_card A' id
    have h2 : ∑ a ∈ A, (∏ b ∈ A.erase a, (X - C b)) * C (d a * β a c) -
        (∏ b ∈ A, (X - C b)) * Q c = 0 := by
      refine eq_zero_of_ev (S := S) (deg_sub_lt (deg_sum_lt _ fun a ha => deg_mul_lt (n := 1)
        (hd _).le degree_C_lt (by rw [card_erase_of_mem ha]; omega))
        (deg_mul_lt (hd _).le (hQ c).1 (by omega))) fun x hx => ?_
      rw [ev_sub, ev_sum, ev_mul, ← (hQ c).2 x hx, Finset.sum_apply, Finset.sum_apply, mul_sum,
        sub_eq_zero]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_prod_erase A _ ha, ← hβ a c x hx]
      simp only [ev_mul, ev_C, Pi.smul_apply, smul_eq_mul]; ring
    have h3 := congrArg (eval a) h2
    rw [eval_sub, eval_finsetSum, sum_eq_single_of_mem a ha fun b _ hb => by
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨hb.symm, ha⟩) (by simp), zero_mul],
      eval_mul, eval_mul, eval_prod, eval_prod, prod_eq_zero ha (by simp), zero_mul, sub_zero, eval_C,
      eval_zero, mul_eq_zero, mul_eq_zero] at h3
    refine (h3.resolve_left (prod_ne_zero_iff.2 fun b hb => ?_)).resolve_right hc'
    simpa [sub_eq_zero] using (mem_erase.1 hb).1.symm) F hN fun a _ => hu a
  omega

/-- tuples of polynomials of degree below `n` -/
noncomputable def Pd (n : ℕ) : Submodule E (W → E[X]) := Submodule.pi Set.univ fun _ => degreeLT E n
lemma mem_Pd {ψ : W → E[X]} : ψ ∈ Pd n ↔ ∀ i, (ψ i).degree < n := by simp [Pd, mem_degreeLT]
instance : FiniteDimensional E (Pd n : Submodule E (W → E[X])) :=
  Module.Finite.iff_fg.2 (fg_pi fun _ => Module.Finite.iff_fg.1 (.of_basis (degreeLT.basis E n)))
noncomputable def dot (V : W → M → Dom → E) : (W → E[X]) →ₗ[E] M → Dom → E where
  toFun ψ := ∑ i, pm (ψ i) (V i)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]
variable {V : W → M → Dom → E}
lemma dot_smul (p : E[X]) (ψ : W → E[X]) : dot V (p • ψ) = pm p (dot V ψ) := by
  simp [dot]
lemma dot_pm (Z : E[X]) (ψ : W → E[X]) : dot (fun i => pm Z (V i)) ψ = pm Z (dot V ψ) := by
  show ∑ i, _ = pm Z (∑ i, _)
  simp only [map_sum, pm_pm, mul_comm]
lemma dot_single (i : W) (p : E[X]) : dot V (Pi.single i p) = pm p (V i) := by
  show ∑ i, _ = _
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
lemma single_Pd (i : W) {p : E[X]} (hp : p.degree < n) : Pi.single i p ∈ (Pd n : Submodule E _) :=
  mem_Pd.2 fun j => by
    by_cases h : j = i
    · rwa [h, Pi.single_eq_same]
    · simp [h]
/-- the relations `R_(n-1)(S)` -/
noncomputable def Rel (κ n : ℕ) (S : Finset Dom) (V : W → M → Dom → E) : Submodule E (W → E[X]) :=
  Pd n ⊓ (RS (κ + n) S).comap (dot V)
instance : FiniteDimensional E (Rel κ n S V) := finiteDimensional_of_le inf_le_left
lemma Rel_smul {ψ : W → E[X]} (h : ψ ∈ Rel κ n S V) {p : E[X]} {a : ℕ} (hp : p.natDegree ≤ a)
    (he : a + n ≤ e) : p • ψ ∈ Rel κ e S V :=
  ⟨mem_Pd.2 fun i => deg_mul_lt hp (mem_Pd.1 h.1 i) (by omega), by
    rw [SetLike.mem_coe, mem_comap, dot_smul]; exact pm_mem h.2 hp (by omega)⟩
noncomputable def evA (α : E) : (W → E[X]) →ₗ[E] W → E := (leval α).compLeft W

lemma div_Pd {ψ : W → E[X]} (h : ψ ∈ Pd (n + 1)) (h0 : evA α ψ = 0) :
    ∃ φ ∈ (Pd n : Submodule E (W → E[X])), (X - C α) • φ = ψ := by
  choose φ hφ using fun i => dvd_iff_isRoot.2 (show (ψ i).IsRoot α from congrFun h0 i)
  refine ⟨φ, mem_Pd.2 fun i => ?_, funext fun i => (hφ i).symm⟩
  have := mem_Pd.1 h i
  rw [hφ, degree_mul, degree_X_sub_C, add_comm, Nat.cast_add, Nat.cast_one] at this
  exact lt_of_add_lt_add_right this

lemma fr_le {A A' : Submodule E (W → E[X])} [FiniteDimensional E A]
    (h1 : ∀ φ ∈ A', (X - C α) • φ ∈ A) : finrank E A' + finrank E (A.map (evA α)) ≤ finrank E A ∧
    ((∀ ψ ∈ A, evA α ψ = 0 → ∃ φ ∈ A', (X - C α) • φ = ψ) →
      finrank E A = finrank E A' + finrank E (A.map (evA α))) := by
  have h := fr_map A (evA α)
  let ℓ : (W → E[X]) →ₗ[E] W → E[X] := (LinearMap.mulLeft E (X - C α)).compLeft W
  have e : A'.map ℓ ≤ A ⊓ LinearMap.ker (evA α) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨h1 φ hφ, funext fun i => by simp [evA, ℓ]⟩
  have := finrank_mono e
  rw [(equivMapOfInjective ℓ (smul_right_injective _ (X_sub_C_ne_zero α)) A').finrank_eq]
  refine ⟨by omega, fun h2 => ?_⟩
  rw [le_antisymm e fun ψ ⟨a, b⟩ => h2 ψ a b]
  omega

lemma fr_step {A A' : Submodule E (W → E[X])} [FiniteDimensional E A]
    (h1 : ∀ φ ∈ A', (X - C α) • φ ∈ A) (h2 : ∀ ψ ∈ A, evA α ψ = 0 → ∃ φ ∈ A', (X - C α) • φ = ψ) :
    finrank E A = finrank E A' + finrank E (A.map (evA α)) := (fr_le h1).2 h2

lemma fr_Pd (n : ℕ) : finrank E (Pd (n + 1) : Submodule E (W → E[X])) =
    finrank E (Pd n : Submodule E (W → E[X])) + Fintype.card W := by
  rw [fr_step (α := 0) (A' := Pd n) (fun φ hφ => mem_Pd.2 fun i =>
    deg_mul_lt (natDegree_X_sub_C _).le (mem_Pd.1 hφ i) le_rfl) fun ψ => div_Pd,
    show (Pd (n + 1)).map (evA (0 : E)) = ⊤ from eq_top_iff.2 fun a _ => ⟨fun i => C (a i),
      mem_Pd.2 fun i => deg_lt_mono (n := 1) degree_C_lt (by omega), funext fun i => by simp [evA]⟩]
  simp

/-- the relations generated by those of length `n` -/
noncomputable def Span (κ n e : ℕ) (S : Finset Dom) (V : W → M → Dom → E) :
    Submodule E (W → E[X]) :=
  span E {φ | ∃ a, ∃ ψ ∈ Rel κ n S V, a + n ≤ e ∧ φ = (X ^ a : E[X]) • ψ}
lemma Span_le : Span κ n e S V ≤ Rel κ e S V := span_le.2 (by
  rintro _ ⟨a, ψ, h, ha, rfl⟩
  exact Rel_smul h (natDegree_X_pow a).le ha)

/-- parts of the lemma on relations, in the form the main theorem uses -/
lemma types {r : ℕ} (hα : ∀ n < e, ∀ φ ∈ (Pd n : Submodule E (W → E[X])),
      (X - C α) • φ ∈ Rel κ (n + 1) S V → φ ∈ Rel κ n S V)
    (hr : finrank E (Pd e : Submodule E (W → E[X])) ≤ finrank E (Rel κ e S V) + r)
    (hre : r + 2 ≤ 2 * e) (hE : (Rel κ e S V).map (evA α) ≠ ⊤) :
    (∀ j, finrank E (Pd (e + j) : Submodule E (W → E[X])) ≤ finrank E (Rel κ (e + j) S V) + r + j) ∧
    ∃ ω, e + ω ≤ r ∧ Span κ (ω + 1) e S V = Rel κ e S V ∧
      finrank E (Pd (ω + 1) : Submodule E (W → E[X])) ≤
        finrank E (Rel κ (ω + 1) S V) + (2 * ω + 1) := by
  have hdiv : ∀ n < e, ∀ ψ ∈ Rel κ (n + 1) S V, evA α ψ = 0 →
      ∃ φ ∈ Rel κ n S V, (X - C α) • φ = ψ := fun n hn ψ hψ h0 => by
    obtain ⟨φ, hφ, rfl⟩ := div_Pd hψ.1 h0
    exact ⟨φ, hα n hn φ hφ hψ, rfl⟩
  have mono : ∀ {n m}, n ≤ m → Rel κ n S V ≤ Rel κ m S V := fun h ψ hψ => by
    simpa using Rel_smul hψ natDegree_one.le ((zero_add _).trans_le h)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = finrank E (Rel κ n S V) := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ n, p n = finrank E (Pd n : Submodule E (W → E[X])) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℕ, ∀ n, ε n = finrank E ((Rel κ n S V).map (evA α)) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ n < e, a (n + 1) = a n + ε (n + 1) := fun n hn => by
    rw [ha, ha, hε]
    exact fr_step (fun φ hφ => Rel_smul hφ (natDegree_X_sub_C _).le (by omega)) (hdiv n hn)
  have h2 : ∀ n, p (n + 1) = p n + Fintype.card W := fun n => by rw [hp, hp, fr_Pd]
  have h3 : ∀ {n m}, n ≤ m → ε n ≤ ε m := fun h => by
    rw [hε, hε]; exact finrank_mono (Submodule.map_mono (mono h))
  have h4 : ε e < Fintype.card W := by
    rw [hε]; simpa using finrank_lt hE
  have h0 : a 0 ≤ p 0 := by rw [ha, hp]; exact finrank_mono inf_le_left
  have h5 : ∀ n d, n + d ≤ e → p n + a (n + d) + d ≤ p (n + d) + a n := fun n d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro h
      have := h1 (n + d) (by omega); have := h2 (n + d); have := h3 h; have := ih (by omega)
      simp only [← add_assoc] at *
      omega
  have h6 : ∀ n ≤ e, ε n + 2 ≤ Fintype.card W → ∀ m ≤ n, a m + 2 * m ≤ p m := fun n hn h m => by
    induction m with
    | zero => omega
    | succ m ih =>
      intro h'
      have := h1 m (by omega); have := h2 m; have := h3 h'; have := ih (by omega)
      omega
  have h7 : ∀ n ≤ e, p n + a e + (e - n) ≤ p e + a n := fun n hn => by
    simpa [Nat.add_sub_cancel' hn] using h5 n (e - n) (by omega)
  simp only [← ha, ← hp] at hr ⊢
  have h8 := h7 0 (Nat.zero_le _)
  obtain ⟨ω, hω⟩ : ∃ ω, p e = a e + (e + ω) := ⟨p e - a e - e, by omega⟩
  refine ⟨fun j => ?_, ω, by omega, le_antisymm Span_le fun ψ hψ => ?_,
    by have := h7 (ω + 1) (by omega); omega⟩
  · induction j with
    | zero => exact hr
    | succ j ih =>
      have := (fr_le (α := α) (A := Rel κ (e + j + 1) S V) (A' := Rel κ (e + j) S V)
        fun φ hφ => Rel_smul hφ (natDegree_X_sub_C _).le (by omega)).1
      rw [← ha, ← ha, ← hε] at this
      have := h2 (e + j); have := h3 (show e ≤ e + j + 1 by omega)
      have := fun h => h6 e le_rfl h e le_rfl
      simp only [← add_assoc]
      omega
  have h9 : ∀ n, ω + 1 ≤ n → ∀ ψ ∈ Rel κ n S V, ∀ b, b + n ≤ e →
      (X ^ b : E[X]) • ψ ∈ Span κ (ω + 1) e S V := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact fun ψ hψ b hb => subset_span ⟨b, ψ, hψ, hb, rfl⟩
    | succ n hn ih =>
      intro ψ hψ b hb
      have hE : (Rel κ n S V).map (evA α) = (Rel κ (n + 1) S V).map (evA α) := by
        refine eq_of_le_of_finrank_le (Submodule.map_mono (mono (Nat.le_succ _))) ?_
        rw [← hε, ← hε]
        by_contra hc
        have := h3 (show n + 1 ≤ e by omega)
        have := h6 n (by omega) (by omega) n le_rfl
        have := h7 n (by omega)
        omega
      obtain ⟨ψ₁, h₁, e₁⟩ := hE.ge (mem_map_of_mem hψ)
      obtain ⟨φ, hφ, e₂⟩ := hdiv n (by omega) (ψ - ψ₁) (sub_mem hψ (mono (Nat.le_succ _) h₁))
        (by rw [map_sub, e₁, sub_self])
      have : (X ^ b : E[X]) • ψ = (X ^ b : E[X]) • ψ₁ + ((X ^ (b + 1) : E[X]) • φ -
          α • (X ^ b : E[X]) • φ) := by
        rw [← sub_add_cancel ψ ψ₁, ← e₂]
        funext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, smul_eq_C_mul]; ring
      rw [this]
      exact add_mem (ih _ h₁ _ (by omega)) (sub_mem (ih _ hφ _ (by omega))
        (smul_mem _ _ (ih _ hφ _ (by omega))))
  simpa using h9 e (by omega) ψ hψ 0 (by omega)

variable [Fintype M]
lemma Gn_link : finrank E (Gn (κ + n) S n V) + finrank E (Rel κ n S V) =
    finrank E (RS (κ + n) S : Submodule E (M → Dom → E)) +
      finrank E (Pd n : Submodule E (W → E[X])) := by
  rw [← rank_link (Pd n) (dot V), Gn, show span E _ = (Pd n).map (dot V) from le_antisymm
    (span_le.2 ?_) ?_, Rel]
  · rintro _ ⟨i, p, hp, rfl⟩
    exact ⟨Pi.single i p, single_Pd i hp, dot_single i p⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact Submodule.sum_mem _ fun i _ => subset_span ⟨i, _, mem_Pd.1 hψ i, rfl⟩

/-- the lemma on relations: either a common denominator of degree at most `ν` with a nonsingular matrix of relations, or relations generated at a shorter length -/
lemma dichotomy [Infinite E] {t ν : ℕ} (hν : ν ≤ 2 * t) (hS : κ + (t + 1) + ν < #S)
    (h2 : finrank E (Pd (t + 1) : Submodule E (W → E[X])) ≤ finrank E (Rel κ (t + 1) S V) + ν) :
    ((∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ i, pm D (V i) ∈ RS (κ + 1 + ν) S) ∧
      ∃ Γ : Matrix W W E[X], Γ.det ≠ 0 ∧ ∀ l, Γ l ∈ Rel κ (t + 1) S V) ∨
    (∀ j, finrank E (Pd (t + 1 + j) : Submodule E (W → E[X])) ≤
      finrank E (Rel κ (t + 1 + j) S V) + ν + j) ∧
    ∃ ω, t + 1 + ω ≤ ν ∧ Span κ (ω + 1) (t + 1) S V = Rel κ (t + 1) S V ∧
      finrank E (Pd (ω + 1) : Submodule E (W → E[X])) ≤
        finrank E (Rel κ (ω + 1) S V) + (2 * ω + 1) := by
  have h1 := Gn_link (κ := κ) (n := t + 1) (S := S) (V := V)
  rw [show κ + (t + 1) = κ + 1 + t by omega] at h1 hS
  have hdot : ∀ φ ∈ (Pd (t + 1) : Submodule E (W → E[X])), dot V φ ∈ Gn (κ + 1 + t) S (t + 1) V :=
    fun φ hφ => Submodule.sum_mem _ fun i _ => mem_Gn i (mem_Pd.1 hφ i)
  obtain ⟨α, hα⟩ := regular (Gn (κ + 1 + t) S (t + 1) V) le_sup_left (by omega) hS
  by_cases hE : (Rel κ (t + 1) S V).map (evA α) = ⊤
  swap
  · exact Or.inr (types (fun n hn φ hφ h => ⟨hφ, hα _ (by omega) _ (hdot φ (mem_Pd.2 fun i =>
      deg_lt_mono (mem_Pd.1 hφ i) hn.le)) (by rw [← dot_smul]; exact h.2)⟩) h2 (by omega) hE)
  choose Γ hΓ hev using fun i : W => hE.ge (mem_top (x := Pi.single i 1))
  have hev' : ∀ i j, (Γ i j).eval α = (Pi.single i 1 : W → E) j := fun i j => congrFun (hev i) j
  refine Or.inl ⟨rel (α := α) hS (by omega) fun i => ?_, Matrix.of Γ, fun e => ?_, hΓ⟩
  · have : V i = dot V (Γ i) - pm (X - C α) (dot V fun j => Γ i j /ₘ (X - C α)) := by
      show _ = ∑ j, _ - pm _ (∑ j, _)
      rw [sum_congr rfl fun j _ => pm_split (Γ i j) α _, sum_add_distrib, map_sum,
        add_sub_cancel_right]
      simp [hev', Pi.single_apply]
    rw [this]
    exact sub_mem (mem_sup_left (RS_mono (by omega) (hΓ i).2)) (mem_sup_right (mem_map_of_mem
      (hdot _ (mem_Pd.2 fun j => (degree_divByMonic_le _ _).trans_lt (mem_Pd.1 (hΓ i).1 j)))))
  · have := (evalRingHom α).map_det (Matrix.of Γ)
    rw [e, map_zero, show (evalRingHom α).mapMatrix (Matrix.of Γ) = 1 from Matrix.ext fun i j => by
      simp [hev', Pi.single_apply, Matrix.one_apply, eq_comm]] at this
    simp at this

/-- a nonsingular matrix of relations fixes the fractions -/
lemma unique_of_rel {U : W → M → Dom → B} {t r : ℕ} (hS : κ + 1 + t + r ≤ #S) {Γ : Matrix W W E[X]}
    (hdet : Γ.det ≠ 0) (hΓ : ∀ l, Γ l ∈ Rel κ (t + 1) S (lift E U)) : UniqueFrac (κ + 1) r U S := by
  intro D D' P P' hP hP' i c
  choose Q hQ using fun i => (hΓ i).2
  have key : ∀ (D : B[X]) (P : W → M → B[X]), (∀ i, Frac (κ + 1) r S (U i) D (P i)) → ∀ l,
      ∑ j, Γ l j * (P j c).map (algebraMap B E) = D.map (algebraMap B E) * Q l c :=
    fun D P hP l => by
      refine sub_eq_zero.1 (eq_zero_of_ev (S := S) (deg_sub_lt (deg_sum_lt _ fun j _ => deg_mul_lt
        (d := t) ?_ (by rw [degree_map]; exact (hP j).degP c) (by omega)) (deg_mul_lt
          (natDegree_map_le.trans (hP l).degD) (hQ l c).1 (by omega))) fun x hx => ?_)
      · rcases (deg_lt_iff _ _).1 (mem_Pd.1 (hΓ l).1 j) with h | h
        · simp [h]
        · omega
      · rw [ev_sub, ev_mul, ← (hQ l c).2 x hx, ev_sum, sub_eq_zero]
        show _ = _ * (∑ j, _ : M → Dom → E) c x
        rw [Finset.sum_apply, Finset.sum_apply, mul_sum]
        exact sum_congr rfl fun j _ => by
          rw [ev_mul, ev_map, ev_map, ← (hP j).eq c x hx, map_mul, pm_apply, lift]; ring
  have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet
    (v := fun j => (D * P' j c - D' * P j c).map (algebraMap B E)) (funext fun l => by
      simp only [Matrix.mulVec, dotProduct, Polynomial.map_sub,
        Polynomial.map_mul, mul_sub, sum_sub_distrib, mul_left_comm (Γ l _), ← mul_sum,
        key D P hP, key D' P' hP', Pi.zero_apply]
      ring)) i
  exact sub_eq_zero.1 ((Polynomial.map_eq_zero _).1 this)

lemma RS_small {N : ℕ} (h : #T ≤ N) (v : M → Dom → E) : v ∈ RS N T :=
  have inj : Set.InjOn (fun x : Dom => algebraMap B E x) T :=
    ((algebraMap B E).injective.comp Subtype.val_injective).injOn
  ⟨fun c => Lagrange.interpolate T (fun x => algebraMap B E x) (v c), fun _ =>
    ⟨deg_lt_mono (Lagrange.degree_interpolate_lt _ inj) h, fun _ hx =>
      (Lagrange.eval_interpolate_at_node _ inj hx).symm⟩⟩

/-- multiplying the rows by `Z` adds at most `m deg Z` relations -/
lemma Rel_mul {Z : E[X]} {f : ℕ} (hZ : Z ≠ 0) (hf : Z.natDegree ≤ f) (hS : κ + n + f ≤ #S) :
    finrank E (Rel (κ + f) n S fun i => pm Z (V i)) ≤
      finrank E (Rel κ n S V) + Fintype.card M * f := by
  obtain ⟨T₁, a1, a2, a3⟩ := exists_subsuperset_card_eq (n := f) (filter_subset (ev Z · = 0) S)
    (by_contra fun h => hZ (eq_zero_of_ev ((deg_lt_iff _ _).2 (Or.inr (hf.trans_lt (not_le.1 h))))
      fun x hx => (mem_filter.1 hx).2)) (by omega)
  obtain ⟨T₀, b1, b2, b3⟩ := exists_subsuperset_card_eq (n := κ + n + f) a2 (by omega) hS
  have h1 := rank_link (Rel (κ + f) n S fun i => pm Z (V i)) (dot V) (RS (κ + n) T₀)
  have h2 := finrank_mono (show (Rel (κ + f) n S fun i => pm Z (V i)) ⊓
      (RS (κ + n) T₀).comap (dot V) ≤ Rel κ n S V from fun ψ ⟨⟨h, P, hP⟩, Q, hQ⟩ => by
    rw [dot_pm] at hP
    refine ⟨h, Q, fun c => ⟨(hQ c).1, fun x hx => ?_⟩⟩
    by_cases h0 : ev Z x = 0
    · exact (hQ c).2 x (b1 (a1 (mem_filter.2 ⟨hx, h0⟩)))
    · have : P c - Z * Q c = 0 := eq_zero_of_ev (S := T₀) (deg_sub_lt (deg_lt_mono (hP c).1
        (by omega)) (deg_mul_lt hf (hQ c).1 b3.ge)) fun y hy => by
          rw [ev_sub, ev_mul, ← (hP c).2 y (b2 hy), ← (hQ c).2 y hy, pm_apply, sub_self]
      exact mul_left_cancel₀ h0 (by rw [← ev_mul, ← sub_eq_zero.1 this, ← (hP c).2 x hx, pm_apply]))
  obtain ⟨σ, hσ⟩ : ∃ σ : (M × T₁ → E) →ₗ[E] M → Dom → E,
      ∀ y c x, σ y c x = if h : x ∈ T₁ then y (c, ⟨x, h⟩) else 0 :=
    ⟨⟨⟨fun y c x => if h : x ∈ T₁ then y (c, ⟨x, h⟩) else 0, fun _ _ => by
      funext c x; by_cases h : x ∈ T₁ <;> simp [h]⟩, fun _ _ => by
      funext c x; by_cases h : x ∈ T₁ <;> simp [h]⟩, fun _ _ _ => rfl⟩
  have h3 := (finrank_mono (show RS (κ + n) T₀ ⊔ (Rel (κ + f) n S fun i => pm Z (V i)).map (dot V) ≤
      RS (κ + n) T₀ ⊔ LinearMap.range σ from fun v _ => by
    obtain ⟨Q, hQ⟩ := RS_small (T := T₀ \ T₁) (N := κ + n) (by rw [card_sdiff_of_subset b1]; omega) v
    rw [← sub_add_cancel v (σ fun p => v p.1 p.2 - ev (Q p.1) p.2.1)]
    refine add_mem_sup ⟨Q, fun c => ⟨(hQ c).1, fun x hx => ?_⟩⟩ ⟨_, rfl⟩
    by_cases h : x ∈ T₁
    · simp [hσ, h]
    · simpa [hσ, h] using (hQ c).2 x (mem_sdiff.2 ⟨hx, h⟩))).trans
    (finrank_add_le_finrank_add_finrank _ _)
  have h4 := σ.finrank_range_le
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, a3] at h4
  omega
end PolyMultLevels
