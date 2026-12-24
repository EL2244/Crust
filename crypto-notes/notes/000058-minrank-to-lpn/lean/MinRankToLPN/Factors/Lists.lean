import MinRankToLPN.Factors.Keyed
import MinRankToLPN.Factors.Key
import Shared.Probability.RandomLinear

/-!
# Lists with a common column space (Lemmas 9.7 and 9.8)

We want any polynomial number of short pseudorandom lists of matrices. Each list has a secret combination that equals a given matrix,
up to one thin space that is common to all lists.

Take a pad whose mode `X` and column index `A` are tiny, and let each slice be a list. One secret vector on `X` cancels the forms in all
slices. That leaves a few products in each slice, and a vector on `A`, chosen for that slice, cancels those.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K X A O B Y R κ : Type} [Field K] [Algebra F2 K] [Finite K] [Fintype X] [Fintype A] [Fintype O] [Finite B] [Fintype Y]
  [Fintype R] [Fintype κ] {u f r n w : ℕ} {𝒟 : Tests} {ε ε' δ : ℝ}

/-- A contraction of the mode `X` leaves only products and a thin term. -/
def HasSecret (R : Type) [Fintype R] (n w : ℕ) (T : X → A × O × B → Y → K) : Prop :=
  ∃ s ≠ 0, ∃ (N : Submodule K (Y → K)) (α : A × O × R → F2) (β : O → R → B → Y → K),
    IsThin N n w ∧ ∀ c, codeword T s c + mix β α c ∈ N

/-- Substitute a key for the bilinear forms. This does the work of **Lemma 9.7**, but contracts only one of the two modes. The other stays,
and the forms become part of the thin term along it. -/
theorem HasKeyedPad.exists_secret (pad : HasKeyedPad K X A O B Y R u f n w 𝒟 ε) (key : HasKey Y X (Fin f) r (1 + u) 𝒟 ε') :
    ∃ ν : Law (X → A × O × B → Y → K), 𝒟.Near (ε' + ε) ν (unif _) ∧ ∀ T ∈ ν.support, HasSecret R (r + n) w T := by
  obtain ⟨Ω, μ, p, Υ, thin, near⟩ := pad
  obtain ⟨Ω', μ', W, -, near', vanish⟩ := key
  have transposed := near_unif_map near' (fun W (i : X) (q : Fin f) (j : Y) => W j q i) (fun _ _ => rfl)
    fun P => ⟨fun j q i => P i q j, rfl⟩
  refine ⟨μ.bind fun ω => (unif _).bind fun U => μ'.bind fun ω' => law fun U' =>
    (p ω).tensor U (fun i q j => W ω' U' j q i) (Υ ω), .trans (.bind _ fun ω _ => .bind _ fun U _ => ?_) near, ?_⟩
  · exact transposed.map (fun P => (p ω).tensor U P (Υ ω)) ((p ω).affineIn_tensor (.const _) (.refl _) (.const _))
  simp only [Law.mem_support_bind, mem_support_law]
  rintro _ ⟨ω, -, U, -, ω', -, U', rfl⟩
  obtain ⟨V, large, vanish⟩ := vanish ω'
  obtain ⟨Z, hZ, zeros⟩ := exists_zeros U
  obtain ⟨Z', hZ', zeros'⟩ := exists_zeros U'
  obtain ⟨N, hN, mem⟩ := thin ω
  rw [Fintype.card_fin] at hZ hZ'
  obtain ⟨s, hV, hs, ne⟩ := Submodule.exists_mem_ne_zero_of_finrank_lt_add (S := V) (T := Z)
    (by rw [finrank_fintype_fun_eq_card]; unfold CodimLE at hZ; omega)
  refine ⟨s, ne, _, _, _, ((IsThin.of_codimLE hZ').sup hN).mono le_rfl (by omega),
    (p ω).contract_mem _ mem (zeros s hs) fun y hy q => Eq.trans ?_ (vanish U' y (zeros' y hy) s hV q)⟩
  simp only [codeword, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Each list `Z o` has a combination that equals `β o`, up to a common thin space. -/
def Carries (n w : ℕ) (β : O → B → Y → K) (Z : O → κ → B → Y → K) : Prop :=
  ∃ N : Submodule K (Y → K), IsThin N n w ∧ ∀ o, ∃ s, ∀ b, codeword (Z o) s b + β o b ∈ N

/-- The lists are the slices of `T`, with the messages added along `t`. -/
def lists (β : O → B → Y → K) (t : X → A → F2) (T : X → A × O × B → Y → K) : O → X × A → B → Y → K :=
  (fun o k b => T k.1 (k.2, o, b)) + fun o k b => t k.1 k.2 • β o b

theorem pr_mem_code_le (α : R → A → F2) : ((unif (A → F2)).pr (· ∈ code α)) ≤ 2 ^ card R / 2 ^ card A := by
  classical
  refine ((unif (A → F2)).pr_exists_le_card_mul_const (E := fun z x => codeword α z = x)
    fun z => ((Law.pr_congr _ fun _ => eq_comm).trans (_root_.pr_unif_eq _)).le).trans ?_
  simp [div_eq_mul_inv]

omit [Finite K] [Finite B] in
/-- Almost always, each list has a secret that is not orthogonal to `t`. -/
theorem HasSecret.pr_not_carries {T : X → A × O × B → Y → K} (h : HasSecret R n w T) (β : O → B → Y → K) :
    ((unif _).pr fun t => ¬Carries n w β (lists β t T)) ≤ card O * (2 ^ card R / 2 ^ card A) := by
  obtain ⟨s, ne, N, α, β', thin, mem⟩ := h
  refine le_trans (Law.pr_mono _ fun t bad => ?_) ((unif (X → A → F2)).pr_exists_le_card_mul_const
    (E := fun o t => codeword t s ∈ code fun ι a => α (a, o, ι))
    fun o => (pr_unif_comp (law_sum_smul (V := A → F2) ne) (· ∈ code fun ι a => α (a, o, ι))).trans_le (pr_mem_code_le _))
  by_contra! outside
  refine bad ⟨N, thin, fun o => ?_⟩
  obtain ⟨z, perp, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (outside o)
  refine ⟨fun k => z k.2 * s k.1, fun b => ?_⟩
  have list : codeword (lists β t T o) (fun k => z k.2 * s k.1) b =
      codeword (fun a => codeword T s (a, o, b) + codeword t s a • β o b) z := by
    simp only [codeword, lists, Fintype.sum_prod_type_right, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_smul,
      ← Finset.sum_add_distrib, Finset.smul_sum, smul_eq_mul, mul_smul, smul_add]
  have products : codeword (fun a => mix β' α (a, o, b)) z = 0 := by
    simp only [codeword, mix_apply, Finset.smul_sum]
    exact Finset.sum_comm.trans (Finset.sum_eq_zero fun ι _ => (codeword_smul_const _ z _).trans (by
      rw [Submodule.mem_perp.1 perp _ (self_mem_code _ ι), zero_smul]))
  have sum : codeword (fun a => codeword T s (a, o, b) + mix β' α (a, o, b)) z ∈ N :=
    N.sum_mem fun a _ => N.smul_of_tower_mem _ (mem _)
  rw [codeword_fun_add, products, add_zero] at sum
  rwa [list, codeword_fun_add, codeword_smul_const, one, one_smul, add_add_cancel_right]

variable (K O B Y κ) in
/-- Pseudorandom lists, indexed by `κ`, can carry any messages. -/
def HasLists (n w : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∀ β, ∃ ν : Law (O → κ → B → Y → K), 𝒟.Near ε ν (unif _) ∧ ∀ Z ∈ ν.support, Carries n w β Z

/-- **Lemma 9.8,** over the field and with the messages already added, as in equation (10.3). A thin space stands for the column space. -/
theorem HasKeyedPad.hasLists [Nonempty X] [Nonempty A] (pad : HasKeyedPad K X A O B Y R u f n w 𝒟 ε)
    (key : HasKey Y X (Fin f) r (1 + u) 𝒟 ε') (rare : card O * (2 ^ card R / 2 ^ card A) ≤ δ) :
    HasLists K O B Y (X × A) (r + n) w 𝒟 (δ + (ε' + ε)) := by
  classical
  intro β
  obtain ⟨ν, near, secret⟩ := pad.exists_secret key
  have rearranged := near_unif_map near (fun T (o : O) (k : X × A) (b : B) => T k.1 (k.2, o, b)) (fun _ _ => rfl)
    fun Z => ⟨fun i c => Z c.2.1 (i, c.1) c.2.2, rfl⟩
  refine exists_near_forall (μ := (unif _).bind fun t => ν.map (lists β t)) (x₀ := fun o _ => β o)
    (near_bind _ fun t => near_unif_add rearranged _) ?_
    ⟨⊥, (IsThin.of_finrank (w := w) (by simp)).mono (Nat.zero_le _) le_rfl, fun o => ⟨Pi.single (Classical.arbitrary _) 1,
      fun b => by rw [codeword_single, F2.module_add_self]; exact zero_mem _⟩⟩
  rw [show ((unif _).bind fun t => ν.map (lists β t)) = ν.bind fun T => law (lists β · T) from Law.bind_comm ..]
  exact ν.ex_le_const_support fun T hT => ((secret T hT).pr_not_carries β).trans rare

end MinRankToLPN.Factors
