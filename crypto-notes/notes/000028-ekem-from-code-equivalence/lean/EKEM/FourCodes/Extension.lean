import EKEM.FourCodes.Extension.Vectors
import EKEM.FourCodes.Experiment
import EKEM.Scheme.FirstObject
import Shared.Algebra.QuadraticSpaces.Witt

/-! # Completing a code to a self-dual one

The dual of a code of the instance contains `G` orthogonal vectors whose squares are -1. They can be chosen greedily,
and they give the anti-isometry of Lemma 9.1(b). -/

noncomputable section
namespace EKEM
open Complexity Submodule Module Problem
set_option synthInstance.maxSize 2048

variable {N m : ℕ}

/-- The vectors `f i` lie in `S`, are orthogonal, and have the square -1. -/
def NegativeFrame (S : Code N) (f : Fin m → Fin N → F) : Prop :=
  (∀ i, f i ∈ S) ∧ ∀ i j, f i ⬝ᵥ f j = if i = j then -1 else 0

theorem exists_negativeFrame {Y : Code N} (hY : Y ≤ Y.dual) (room : 2 * Y.dim + m ≤ N) :
    ∃ f : Fin m → Fin N → F, NegativeFrame Y.dual f := by
  obtain ⟨e, inj, dot⟩ := exists_isometric (ι := (Fin Y.dim ⊕ Fin Y.dim) ⊕ Fin m) (ι' := Fin N) (by simp; omega)
  let double : (Fin Y.dim → F) →ₗ[F] (Fin Y.dim ⊕ Fin Y.dim) ⊕ Fin m → F :=
    .pi (Sum.elim (Sum.elim .proj fun i => (6 : F) • .proj i) 0)
  have neg (a b : F) : 6 * a * (6 * b) = -(a * b) := by rw [mul_mul_mul_comm, six_mul_six, neg_one_mul]
  obtain ⟨g, hg⟩ := QuadraticSpace.exists_smul_eq (X := LinearMap.range (e ∘ₗ double)) (Y := Y)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
        exact (dot _ _).trans (by simp [double, dotProduct, neg])) hY
    (by rw [LinearMap.finrank_range_of_inj (f := e ∘ₗ double)
          fun u v eq => funext fun i => congrFun (@inj (double u) (double v) eq) (.inl (.inl i))]; simp)
  refine ⟨fun i => g (e (Pi.single (.inr i) 6)), fun i c hc => ?_, fun i j => ?_⟩
  · obtain ⟨u, hu⟩ := QuadraticSpace.Orthogonal.mem_smul.1 (hg.ge hc)
    rw [← g.apply_inv_self c, ← hu]
    exact (g.form_map _ _).trans ((dot _ _).trans (by simp [double]))
  · refine (g.form_map _ _).trans ((dot _ _).trans ?_)
    by_cases h : i = j <;> simp [h, six_mul_six]

/-- A reflection in a vector of `S` takes the first of the vectors to `v` or `-v`. -/
theorem NegativeFrame.shrink {S : Code N} {f : Fin (m + 1) → Fin N → F} (hf : NegativeFrame S f)
    {v : Fin N → F} (hv : v ∈ S)
    (square : v ⬝ᵥ v = -1) : ∃ f' : Fin m → Fin N → F, NegativeFrame (orthogonalTo S v) f' := by
  obtain ⟨ε, sign, ne⟩ : ∃ ε : F, ε * ε = 1 ∧ 1 - ε * (v ⬝ᵥ f 0) ≠ 0 := by
    by_cases h : v ⬝ᵥ f 0 = 1
    exacts [⟨-1, by ring, by rw [h]; decide⟩, ⟨1, by ring, by simpa [sub_eq_zero] using Ne.symm h⟩]
  obtain ⟨c, hc⟩ : ∃ c : Fin m → F, ∀ i, v ⬝ᵥ f i.succ = c i * (1 - ε * (v ⬝ᵥ f 0)) :=
    ⟨_, fun i => (div_mul_cancel₀ _ ne).symm⟩
  refine ⟨fun i => f i.succ + c i • (v + ε • f 0), fun i => mem_orthogonalTo.2
    ⟨add_mem (hf.1 _) (smul_mem _ _ (add_mem hv (smul_mem _ _ (hf.1 _)))), ?_⟩, fun i j => ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hc, square]
    ring
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (f _) v, hc,
      square, hf.2, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ite_false, ite_true, Fin.succ_inj]
    linear_combination -(c i * c j) * sign

/-- The greedy choice. -/
def greedy (find : Code N → Fin N → F) : (m : ℕ) → Code N → Fin m → Fin N → F
  | 0, _ => Fin.elim0
  | m + 1, S => Fin.cons (find S) (greedy find m (orthogonalTo S (find S)))

theorem negativeFrame_greedy {find : Code N → Fin N → F}
    (spec : ∀ S, find S ∈ S ∧ ∀ v ∈ S, v ⬝ᵥ v = -1 → find S ⬝ᵥ find S = -1) {S : Code N} {f : Fin m → Fin N → F}
    (hf : NegativeFrame S f) : NegativeFrame S (greedy find m S) := by
  induction m generalizing S with
  | zero => exact ⟨(·.elim0), (·.elim0)⟩
  | succ m ih =>
    have square := (spec S).2 _ (hf.1 0) (by simpa using hf.2 0 0)
    obtain ⟨f', hf'⟩ := hf.shrink (spec S).1 square
    obtain ⟨mem, products⟩ := ih hf'
    simp only [mem_orthogonalTo] at mem
    simp [NegativeFrame, greedy, Fin.forall_fin_succ, (spec S).1, mem, products, square, dotProduct_comm _ (find S),
      (Fin.succ_ne_zero _).symm]

theorem straight_greedy (hN : N = 15922) {find : Code N → Fin N → F} (cost : Straight find (2 ^ 66)) (m : ℕ) :
    Straight (greedy find m) (m * 2 ^ 68) := by
  induction m with
  | zero => exact .const _
  | succ m ih =>
    exact ((cost.pair (ih.comp (cost.bind (straight_orthogonalTo hN)))).then_free
      fun r => (Fin.cons r.1 r.2 : Fin (m + 1) → Fin N → F)).mono (by omega)

/-- A block, in a basis in which its form is the dot product. -/
theorem exists_spelling : ∃ e : Block →ₗ[F] Fin G → F, ∀ y y', e y ⬝ᵥ e y' = form y y' := by
  let x : Block →ₗ[F] Fin w → F := .fst F _ _
  let z : Block →ₗ[F] Fin w → F := .snd F _ _
  refine ⟨(isLinear_append (f := fun y : Block => y.1 + (19 : F) • y.2) (g := fun y => (6 : F) • (y.1 - (19 : F) • y.2))
    (x + (19 : F) • z).isLinear ((6 : F) • (x - (19 : F) • z)).isLinear).mk' _, fun y y' => ?_⟩
  simp only [IsLinearMap.mk'_apply, append_dotProduct_append, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, form_block, blockDot]
  linear_combination (y.1 ⬝ᵥ y'.1 + 361 * y.2 ⬝ᵥ y'.2 - 18 * y.1 ⬝ᵥ y'.2 - 18 * y.2 ⬝ᵥ y'.1) *
    (by decide : (37 : F) = 0)

/-- A word of the instance followed by a block. -/
def attach : (Fin (n + 1 + ℓ) → F) × Block →ₗ[F] Long := toLong.coprod (.inl F _ _ ∘ₗ .inr F _ _)

theorem form_attach (p q : (Fin (n + 1 + ℓ) → F) × Block) : form (attach p) (attach q) = form p q := by
  have apply (p) : attach p = ((p.1 ∘ Fin.castAdd ℓ, p.2), p.1 ∘ Fin.natAdd (n + 1)) :=
    Prod.ext (Prod.ext (add_zero _) (zero_add _)) (add_zero _)
  rw [apply, apply]
  exact (add_right_comm _ (form p.2 q.2) _).trans
    (congrArg (· + form p.2 q.2) (Fin.sum_univ_add fun i => p.1 i * q.1 i).symm)

/-- The words `(c + φ y, y)` with `c ∈ Y`. -/
def glue (Y : Code (n + 1 + ℓ)) (φ : Block →ₗ[F] Fin (n + 1 + ℓ) → F) : Submodule F Long :=
  (Y.map (.inl F _ Block) ⊔ (⊤ : Submodule F Block).map (φ.prod .id)).map attach

theorem isExtension_glue {Y : Code (n + 1 + ℓ)} (hY : Y ≤ Y.dual) (dim : Y.dim = k)
    {φ : Block →ₗ[F] Fin (n + 1 + ℓ) → F}
    (mem : ∀ y, φ y ∈ Y.dual) (anti : ∀ y y', φ y ⬝ᵥ φ y' = -form y y') : IsExtension Y (glue Y φ) := by
  let ψ : Y × Block →ₗ[F] (Fin (n + 1 + ℓ) → F) × Block := (LinearMap.inl F _ Block ∘ₗ Y.subtype).coprod (φ.prod .id)
  have apply (p) : ψ p = (p.1.1 + φ p.2, p.2) := by simp [ψ]
  have inj : Function.Injective ψ := fun p q h => by
    obtain ⟨first, second⟩ := Prod.mk.inj ((apply p).symm.trans (h.trans (apply q)))
    exact Prod.ext (Subtype.ext (add_right_cancel (second ▸ first))) second
  have inj' := QuadraticSpace.injective_of_form form_attach
  rw [show glue Y φ = LinearMap.range (attach ∘ₗ ψ) by simp [glue, ψ, LinearMap.range_comp, LinearMap.range_coprod]]
  refine ⟨selfDual_of_finrank ?_ ?_, Submodule.ext fun c => ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, form_attach, apply, apply, form_prod, form_pi]
    simp [anti, hY p.1.2 _ q.1.2, mem p.2 _ q.1.2, dotProduct_comm (φ q.2) p.1.1, mem q.2 _ p.1.2]
  · rw [LinearMap.finrank_range_of_inj (f := attach ∘ₗ ψ) (inj'.comp inj)]
    simp only [finrank_prod, finrank_fin_fun, dim, n_eq, w_eq, ℓ_def, k_def]
  · rw [mem_comap, show toLong c = attach (c, 0) by simp [attach]]
    simp [inj'.eq_iff, apply]

theorem Straight.glue {α : Type} [Bits α] {s t : ℕ} {Y : α → Code (n + 1 + ℓ)} {φ : α → Block →ₗ[F] Fin (n + 1 + ℓ) → F}
    (hY : Straight Y s) (hφ : Straight φ t) : Straight (fun x => glue (Y x) (φ x)) (s + t + 2 ^ 52) := by
  have codewords := hY.mapSubspace (const (LinearMap.inl F (Fin (n + 1 + ℓ) → F) Block)) (by add_up [ℓ_def])
  have graph := hφ.prodLinear (const (.id : Block →ₗ[F] Block))
  have blocks := (const (α := α) (⊤ : Submodule F Block)).mapSubspace graph
  have glued := (codewords.sup blocks (by add_up [ℓ_def])).mapSubspace (const attach) (by add_up [ℓ_def])
  exact glued.mono (by add_up [ℓ_def])

/-- Every code of the instance can be extended in 2⁸⁰ steps. This is done only once. -/
theorem exists_extend : ∃ extend : Code (n + 1 + ℓ) → Submodule F Long, Straight extend (2 ^ 80) ∧
    ∀ Y : Code _, Y ≤ Y.dual → Y.dim = k → IsExtension Y (extend Y) := by
  have hN : n + 1 + ℓ = 15922 := by rw [n_eq, ℓ_def]
  obtain ⟨find, cost, spec⟩ := exists_finder hN
  obtain ⟨e, dot⟩ := exists_spelling
  refine ⟨fun Y => glue Y (ofRows (V := Fin G → F) (greedy find G Y.dual) ∘ₗ e), ?_, fun Y hY dim => ?_⟩
  · have input := Straight.free fun Y : Code (n + 1 + ℓ) => Y
    have φ := (((straight_greedy hN cost G).comp (input.dual (by omega))).ofRows (V := Fin G → F)).compLinear (.const e)
    have glued := input.glue φ
    exact glued.mono (by add_up [ℓ_def])
  obtain ⟨f, hf⟩ := exists_negativeFrame (m := G) hY (by rw [dim, k_def, G_eq, hN])
  obtain ⟨mem, products⟩ := negativeFrame_greedy spec hf
  refine isExtension_glue hY dim (fun y => ?_) fun y y' => ?_
  · exact Y.dual.sum_mem (t := .univ) fun i _ => Y.dual.smul_mem (e y i) (mem i)
  change (∑ i : Fin G, e y i • greedy find G Y.dual i) ⬝ᵥ (∑ i : Fin G, e y' i • greedy find G Y.dual i) = _
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, products, ← dot]
  simp [dotProduct, mul_comm]

end EKEM
