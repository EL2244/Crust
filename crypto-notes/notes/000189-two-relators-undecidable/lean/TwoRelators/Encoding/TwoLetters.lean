import TwoRelators.Encoding.Solution
import TwoRelators.Encoding.TwoCycles

/-!
# A solution in two letters (Lemmas 4.3 and 4.5)

We pack the solution `αᵢ, βᵢ ∈ M` into two elements of `M ≀ Sym(Ω)`. The element `a = α σ` carries the `αᵢ` along the
cycle of `τ`, and `b = β τ` carries the `βᵢ` along the cycle of `σ`. The words `Aᵢ` and `Bᵢ` rotate `αᵢ` and `βᵢ` to the
common point `o`, and at every other point one of the two families is trivial. Finally a stable letter `ℓ` conjugates `b`
to `a`.
-/

namespace TwoRelators

open Function Subgroup SemidirectProduct Equiv

variable {M Ω : Type} [Group M] {k u v : ℕ} {R : List (Word k)} {w : Word k} {σ τ : Perm Ω} {o : Ω} {α β : Ω → M}

/-! ## Packing -/

/-- The nontrivial entries of `α` lie on the cycle of `τ`, away from `o`. -/
def LiesOn (α : Ω → M) (τ : Perm Ω) (o : Ω) : Prop := ∀ ω, ω = o ∨ τ ω = ω → α ω = 1

/-- Fewer than `v` elements can be laid out along the `v`-cycle. -/
theorem TwoCycles.exists_packed (h : TwoCycles u v σ τ o) {m e : ℕ} (hm : m < v) (y : Fin m → M) (hy : ∀ i, y i ^ e = 1) :
    ∃ α : Ω → M, LiesOn α τ o ∧ α ^ e = 1 ∧ ∀ i : Fin m, α ((τ ^ (i.val + 1)) o) = y i := by
  let place (i : Fin m) : Ω := (τ ^ (i.val + 1)) o
  have distinct : Injective place := fun i j e => by
    have := fun hij => h.symm.visits_once (i := i + 1) (j := j + 1) hij (by omega) e
    have := fun hji => h.symm.visits_once (i := j + 1) (j := i + 1) hji (by omega) e.symm
    grind
  refine ⟨extend place y 1, fun ω hω => extend_apply' _ _ _ ?_, funext fun ω => ?_, distinct.extend_apply y 1⟩
  · rintro ⟨i, hi⟩
    obtain rfl : ω = o := hω.elim id fun fixed =>
      (τ ^ (i.val + 1)).injective ((Perm.pow_apply_eq_self_of_apply_eq_self fixed _).trans hi.symm)
    exact Nat.succ_ne_zero _ (h.right_returns _ (by omega) hi)
  · by_cases hω : ∃ i, place i = ω
    · obtain ⟨i, rfl⟩ := hω
      simp [distinct.extend_apply, hy]
    · simp [extend_apply' _ _ _ hω]

/-- The element `α σ` of the wreath product. -/
def pack (α : Ω → M) (σ : Perm Ω) : WreathProduct M (Perm Ω) Ω := inl α * inr σ

theorem right_pack_pow (i : ℕ) : (pack α σ ^ i).right = σ ^ i := by
  simpa [pack] using map_pow rightHom (pack α σ) i

/-- `σ` fixes the support of `α` pointwise, so the two commute. -/
theorem TwoCycles.pack_pow (h : TwoCycles u v σ τ o) (hα : LiesOn α τ o) (i : ℕ) : pack α σ ^ i = pack (α ^ i) (σ ^ i) := by
  have moved (ω) (e : σ ω ≠ ω) : α ω = 1 := hα ω (or_iff_not_imp_left.2 fun ho => (h.meet ω ho).resolve_left e)
  have commute : Commute (inl α : WreathProduct M (Perm Ω) Ω) (inr σ) := by
    rw [← conj_eq_self, inl_conj_inr]
    refine congrArg inl (funext fun ω => show α (σ ω) = α ω from ?_)
    by_cases e : σ ω = ω
    · rw [e]
    · rw [moved ω e, moved (σ ω) (σ.injective.ne e)]
  rw [pack, pack, commute.mul_pow, map_pow, map_pow]

/-- `aᵘ = α`. -/
theorem TwoCycles.pack_pow_order (h : TwoCycles u v σ τ o) (hα : LiesOn α τ o) {e : ℕ} (he : α ^ e = 1) (hu : u % e = 1) :
    pack α σ ^ u = inl α := by
  rw [h.pack_pow hα, h.left_order, pow_eq_pow_mod u he, hu]
  simp [pack]

/-- `α` and `β` have disjoint supports, so conjugation by `b` only rotates `α`. -/
theorem TwoCycles.conj_pack_pow (h : TwoCycles u v σ τ o) (hα : LiesOn α τ o) (hβ : LiesOn β σ o) (i : ℕ) :
    inl α ^ᶜ (pack β τ ^ i) = inl fun ω => α ((τ ^ i) ω) := by
  have commute : Commute α β := funext fun ω => by
    obtain e | e : α ω = 1 ∨ β ω = 1 := by have := hα ω; have := hβ ω; have := h.meet ω; tauto
    all_goals simp [e]
  rw [h.symm.pack_pow hβ, pack, ← conj_conj, conj_eq_self.2 ((commute.pow_right i).map inl), inl_conj_inr]
  rfl

/-! ## Letters that matter in one coordinate only -/

/-- The letters `y` have the entries `x` at `o`, and are degenerate at every other point. -/
structure Letters.IsConcentrated (y : Letters k (Ω → M)) (o : Ω) (x : Letters k M) : Prop where
  here : y.map (Pi.evalMonoidHom _ o) = x
  elsewhere : ∀ ω ≠ o, (y.map (Pi.evalMonoidHom _ ω)).IsDegenerate

namespace Letters.IsConcentrated

variable {y : Letters k (Ω → M)} {x : Letters k M} (h : y.IsConcentrated o x)
include h

theorem satisfy (hx : x.Satisfy R) : y.Satisfy R := fun r hr => comm_eq_one.1 <| funext fun ω => by
  refine (y.satisfy_map_iff (Pi.evalMonoidHom _ ω)).1 ?_ r hr
  by_cases e : ω = o
  · rwa [e, h.here]
  · exact (h.elsewhere ω e).satisfy

/-- A word `F` that vanishes on degenerate letters has an entry only at `o`. -/
theorem eq_coordinate (F : Letters k M → M) (hF : ∀ z : Letters k M, z.IsDegenerate → F z = 1) {g : Ω → M}
    (hg : ∀ ω, F (y.map (Pi.evalMonoidHom _ ω)) = g ω) : inl g = coordinate (Perm Ω) o (F x) := by
  rw [coordinate_apply]
  refine congrArg inl (funext fun ω => ?_)
  split_ifs with e
  · rw [← hg, e, h.here]
  · rw [← hg, hF _ (h.elsewhere ω e)]

theorem f_eq : (y.map inl).f = coordinate (Perm Ω) o ∘ x.f := (y.map_f _).trans <| funext fun i =>
  h.eq_coordinate (·.f i) (fun _ hz => hz.f_eq_one i) fun _ => congrFun (y.map_f _) i

theorem sixConjugates_eq : (y.map inl).sixConjugates w = coordinate (Perm Ω) o (x.sixConjugates w) :=
  (y.map_sixConjugates _).trans <| h.eq_coordinate (·.sixConjugates w)
    (fun _ hz => by simp [sixConjugates, hz.testWord_eq_one]) fun _ => y.map_sixConjugates _

end Letters.IsConcentrated

/-! ## The groups `E` and `E⁺` -/

/-- At `a` and `b`, all layers vanish, `Q'` embeds, and `C_w` is central and has infinite order. -/
structure IsModel {E : Type} [Group E] (R : List (Word k)) (w : Word k) (a b : E) : Prop where
  satisfy : (twoLetters k a b).Satisfy R
  embeds : EmbedsProduct R (twoLetters k a b).f
  central : middleWord w a b ∈ center E
  infinite : ¬IsOfFinOrder (middleWord w a b)

/-- **Lemma 4.3.** If `w ≠ 1` in `Q`, there is a model with `aⁿ = bⁿ⁺¹ = 1`. -/
theorem exists_model (hw : w ∉ Complexity.wordProblem R) :
    ∃ (E : Type) (_ : Group E) (a b : E), a ^ expN k = 1 ∧ b ^ (expN k + 1) = 1 ∧ IsModel R w a b := by
  obtain ⟨M, _, x, hx⟩ := exists_solution hw
  obtain ⟨Ω, σ, τ, o, h⟩ := @exists_twoCycles (expU k) (expV k) ⟨by simp [expU]⟩ ⟨by simp [expV]⟩
  obtain ⟨α, hα, square, α_eq⟩ := h.exists_packed (by unfold expV; omega) x.A hx.square
  obtain ⟨β, hβ, cube, β_eq⟩ := h.symm.exists_packed (by unfold expU; omega) x.B hx.cube
  have a_pow := h.pack_pow_order hα square (by unfold expU; omega)
  have b_pow := h.symm.pack_pow_order hβ cube (by unfold expV; omega)
  -- The words `Aᵢ` and `Bᵢ` are rotations of `α` and `β`.
  let y : Letters k (Ω → M) := ⟨fun i ω => α ((τ ^ (i.val + 1)) ω), fun i ω => β ((σ ^ (i.val + 1)) ω)⟩
  have letters : twoLetters k (pack α σ) (pack β τ) = y.map inl := by
    simp only [twoLetters, a_pow, b_pow, h.conj_pack_pow hα hβ, h.symm.conj_pack_pow hβ hα]
    rfl
  have hy : y.IsConcentrated o x := by
    refine ⟨Letters.ext (funext α_eq) (funext β_eq), fun ω e i j g g' => ?_⟩
    obtain fixed | fixed := h.meet ω e
    · simp [y, Perm.pow_apply_eq_self_of_apply_eq_self fixed, hβ ω (.inr fixed)]
    · simp [y, Perm.pow_apply_eq_self_of_apply_eq_self fixed, hα ω (.inr fixed)]
  -- The conjugations in `C_w` move `o` to each point exactly once.
  have spread : middleWord w (pack α σ) (pack β τ) ∈ center _ ∧ ¬IsOfFinOrder (middleWord w (pack α σ) (pack β τ)) := by
    rw [middleWord, letters, hy.sixConjugates_eq]
    refine conjProduct_coordinate hx.central hx.infinite (fun ω => ?_) fun ω => ?_
    · obtain ⟨i, hi, e⟩ | ⟨_ | j, hj, e⟩ := h.cover ω
      · exact ⟨pack α σ ^ i, List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi)), by rwa [right_pack_pow]⟩
      · exact ⟨pack α σ ^ 0, List.mem_append_left _ (List.mem_map_of_mem (by simp [expU])), e⟩
      · exact ⟨pack β τ ^ (j + 1), List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩),
          by rwa [right_pack_pow]⟩
    · simp only [List.pairwise_append, List.pairwise_map, List.forall_mem_map, right_pack_pow, List.mem_range]
      refine ⟨List.pairwise_lt_range.imp_of_mem fun _ hj hij => h.arrives_once hij (List.mem_range.1 hj),
        List.pairwise_lt_range.imp_of_mem fun _ hj hij => h.symm.arrives_once (by omega) (by grind), fun i _ j hj e e' => ?_⟩
      obtain rfl := h.eq_of_arrives e e'
      exact Nat.succ_ne_zero _ (h.right_returns _ (by omega) e')
  refine ⟨_, _, pack α σ, pack β τ, ?_, ?_, letters ▸ (hy.satisfy hx.satisfy).map _, ?_, spread.1, spread.2⟩
  · rw [expN, pow_mul', a_pow, ← map_pow, square, map_one]
  · rw [expN_succ, pow_mul', b_pow, ← map_pow, cube, map_one]
  · rw [letters, hy.f_eq]
    exact hx.embeds.map (coordinate_injective o)

variable {E : Type} [Group E] {a b : E}

/-- All of our words are products of commutators, so `a` and `b` may be given any second coordinates in `ℤ`. -/
theorem middleWord_pair (m n : Multiplicative ℤ) : middleWord w (a, m) (b, n) = (middleWord w a b, 1) := by
  have abelian : middleWord w m n = 1 := middleWord_eq_one (Letters.IsDegenerate.testWord_eq_one fun _ _ _ _ => .all _ _)
  apply Prod.ext
  · simpa using map_middleWord (w := w) (a := (a, m)) (b := (b, n)) (.fst E (Multiplicative ℤ))
  · simpa [abelian] using map_middleWord (w := w) (a := (a, m)) (b := (b, n)) (.snd E (Multiplicative ℤ))

@[inherit_doc middleWord_pair]
theorem IsModel.pair (h : IsModel R w a b) (m n : Multiplicative ℤ) : IsModel R w (a, m) (b, n) := by
  have lifts (x : Letters k (E × Multiplicative ℤ)) (fst : x.map (.fst E (Multiplicative ℤ)) = twoLetters k a b) :
      x.Satisfy R ∧ EmbedsProduct R x.f := by
    have snd : (x.map (.snd E (Multiplicative ℤ))).IsDegenerate := fun _ _ _ _ => .all _ _
    have f_eq : x.f = MonoidHom.inl E (Multiplicative ℤ) ∘ (x.map (.fst E (Multiplicative ℤ))).f :=
      funext fun i => Prod.ext rfl (snd.f_eq_one i)
    refine ⟨fun r hr => comm_eq_one.1 (Prod.ext ?_ ?_), ?_⟩
    · exact (x.satisfy_map_iff (.fst E (Multiplicative ℤ))).1 (fst ▸ h.satisfy) r hr
    · exact (x.satisfy_map_iff _).1 snd.satisfy r hr
    · rw [f_eq, fst]
      exact h.embeds.map fun _ _ => congrArg Prod.fst
  obtain ⟨satisfy, embeds⟩ := lifts (twoLetters k (a, m) (b, n)) (by simp [← twoLetters_map])
  refine ⟨satisfy, embeds, ?_, ?_⟩
  · rw [middleWord_pair]
    exact mem_center_iff.2 fun g => Prod.ext (mem_center_iff.1 h.central g.1) (mul_comm _ _)
  · rw [middleWord_pair]
    exact mt IsOfFinOrder.fst h.infinite

/-- **Lemma 4.5.** If `w ≠ 1` in `Q`, there is a model with `b = t` and `a = t^ℓ` in which the Baumslag–Solitar relation
holds, and `ℓ` and `C_w` generate a free abelian group of rank two. -/
theorem exists_model_baumslagSolitar (hw : w ∉ Complexity.wordProblem R) :
    ∃ (E : Type) (_ : Group E) (t ℓ : E),
      BaumslagSolitar (expN k) t ℓ ∧ IsModel R w (t ^ᶜ ℓ) t ∧ HasRankTwo ℓ (middleWord w (t ^ᶜ ℓ) t) := by
  obtain ⟨E, _, a₀, b₀, ha, hb, h₀⟩ := exists_model hw
  -- Give `a` and `b` infinite order, keeping `aⁿ = bⁿ⁺¹`.
  let a := (a₀, Multiplicative.ofAdd (expN k + 1 : ℤ))
  let b := (b₀, Multiplicative.ofAdd (expN k : ℤ))
  have h : IsModel R w a b := h₀.pair _ _
  have powers : a ^ expN k = b ^ (expN k + 1) :=
    Prod.ext (ha.trans hb.symm) (Multiplicative.toAdd.injective (by simp [a, b, -ofAdd_add]; ring))
  have rankTwo (g : E) {m : ℤ} (hm : m ≠ 0) : HasRankTwo (g, Multiplicative.ofAdd m) (middleWord w a b) :=
    .of_quotient (mem_center_iff.1 h.central _) h.infinite (.snd _ _) (congrArg Prod.snd (middleWord_pair _ _))
      (not_isOfFinOrder_ofAdd hm)
  -- Now they can be made conjugate.
  obtain ⟨E', _, φ, ℓ, hφ, relation, central, hℓ⟩ := exists_stableLetter (x := b) (y := a) h.central
    (rankTwo _ (by unfold expN expU; omega)) (rankTwo _ (by omega))
  refine ⟨E', _, φ b, ℓ, by rw [BaumslagSolitar, pow_conj, relation, ← map_pow, powers, map_pow], ?_⟩
  rw [map_middleWord] at central hℓ
  rw [relation]
  refine ⟨⟨?_, ?_, central, hℓ.symm.left⟩, hℓ⟩ <;> rw [twoLetters_map]
  · exact h.satisfy.map φ
  · exact Letters.map_f _ φ ▸ h.embeds.map hφ

end TwoRelators
