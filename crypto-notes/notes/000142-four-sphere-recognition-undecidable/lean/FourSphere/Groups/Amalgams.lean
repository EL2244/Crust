import FourSphere.Groups.Basic
import FourSphere.Groups.Conjugation

/-!
# What we need of HNN extensions and amalgams

Each theorem here says that a group embeds in a larger one, in which some new relations hold. They all follow from two facts
about HNN extensions that Mathlib proves: the base group embeds, and Britton's lemma.
-/
namespace FourSphere

open Function HNNExtension

variable {A B C G : Type} [Group A] [Group B] [Group C] [Group G]

open QuotientGroup in
/-- **HNN extensions.** Isomorphic subgroups become conjugate. -/
theorem exists_conjugator (f g : C →* G) (ker : ∀ c, f c = 1 ↔ g c = 1) :
    ∃ (E : Type) (_ : Group E) (i : G →* E) (t : E), Injective i ∧ ∀ c, i (f c) ^ᶜ t = i (g c) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : f.range ≃* g.range, ∀ c : C, φ (quotientKerEquivRange f c) = g c :=
    ⟨(quotientKerEquivRange f).symm.trans ((quotientMulEquivOfEq (Subgroup.ext ker)).trans (quotientKerEquivRange g)),
      fun c => by rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl⟩
  refine ⟨HNNExtension G _ _ φ, inferInstance, of, t⁻¹, of_injective φ, fun c => ?_⟩
  rw [← hφ, equiv_eq_conj, conjBy, inv_inv]
  rfl

/-- **Amalgams.** Two groups with isomorphic subgroups embed in one group, in which the subgroups coincide. -/
theorem exists_amalgam (f : C →* A) (g : C →* B) (ker : ∀ c, f c = 1 ↔ g c = 1) :
    ∃ (E : Type) (_ : Group E) (i : A →* E) (j : B →* E), Injective i ∧ Injective j ∧ ∀ c, i (f c) = j (g c) := by
  obtain ⟨E, _, i, t, inj, ht⟩ :=
    exists_conjugator ((MonoidHom.inl A B).comp f) ((MonoidHom.inr A B).comp g) (by simp [ker])
  exact ⟨E, inferInstance, (MulAut.conj t).symm.toMonoidHom.comp (i.comp (.inl A B)), i.comp (.inr A B),
    fun _ _ e => congrArg Prod.fst (inj ((MulAut.conj t).symm.injective e)), fun _ _ e => congrArg Prod.snd (inj e), ht⟩

/-- An automorphism `θ` of a subgroup with `θ² = 1` becomes conjugation by an element `v` with `v² = 1`. The subgroup acts on
two copies of `G`, on the second through `θ`, and `v` exchanges the copies. -/
theorem exists_involution (f : C →* G) (θ : C →* C) (sq : ∀ c, θ (θ c) = c) (ker : ∀ c, f c = 1 → f (θ c) = 1) :
    ∃ (E : Type) (_ : Group E) (i : G →* E) (v : E), Injective i ∧ v * v = 1 ∧ ∀ c, i (f c) ^ᶜ v = i (f (θ c)) := by
  let ρ := (MulAction.toPermHom G G).comp f
  obtain ⟨E, _, i, j, inj, -, glue⟩ := exists_amalgam f ((Equiv.Perm.sumCongrHom G G).comp (ρ.prod (ρ.comp θ))) fun c =>
    ⟨fun e => by ext (_ | _) <;> simp [ρ, e, ker c e], fun e => by simpa [ρ] using DFunLike.congr_fun e (.inl 1)⟩
  refine ⟨E, inferInstance, i, j (.sumComm G G), inj, ?_, fun c => ?_⟩
  · rw [← map_mul, ← map_one j]
    exact congrArg j (Equiv.ext Sum.swap_swap)
  · rw [glue, glue, ← map_conjBy]
    exact congrArg j (by ext (_ | _) <;> simp [conjBy, sq])

/-- Every element of the free group on `a` and `b` is a power of `a`, followed by syllables `b aⁿ` or `b⁻¹ aⁿ` that do not
cancel. -/
private theorem exists_syllables (x : FreeGroup (Fin 2)) : ∃ (n : ℤ) (l : List (ℤˣ × ℤ)),
    l.IsChain (fun s s' => s.2 = 0 → s.1 = s'.1) ∧
      x = .of 0 ^ n * (l.map fun s => FreeGroup.of 1 ^ (s.1 : ℤ) * FreeGroup.of 0 ^ s.2).prod := by
  obtain ⟨w, rfl⟩ := FreeGroup.mk_surjective x
  induction w with
  | nil => exact ⟨0, [], .nil, rfl⟩
  | cons a w ih =>
    obtain ⟨n, l, chain, eq⟩ := ih
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ g : FreeGroup (Fin 2), cond a.2 g g⁻¹ = g ^ (ε : ℤ) := by
      cases a.2
      exacts [⟨-1, by simp⟩, ⟨1, by simp⟩]
    rw [FreeGroup.mk_cons, eq, hε]
    obtain h | h : a.1 = 0 ∨ a.1 = 1 := by omega
    · exact ⟨ε + n, l, chain, by rw [h, zpow_add, mul_assoc]⟩
    by_cases reduced : ((ε, n) :: l).IsChain fun s s' => s.2 = 0 → s.1 = s'.1
    · exact ⟨0, _, reduced, by simp [h, mul_assoc]⟩
    obtain _ | ⟨⟨δ, k⟩, l⟩ := l
    · simp at reduced
    obtain ⟨rfl, ne⟩ : n = 0 ∧ ε ≠ δ := by simpa [chain] using reduced
    exact ⟨k, l, chain.tail, by simp [h, Int.units_ne_iff_eq_neg.1 ne, mul_assoc]⟩

/-- By Britton's lemma, the stable letter is free from an element that has no nonzero power in the subgroup. -/
theorem freePair_stableLetter {F : Subgroup G} (φ : F ≃* F) {u : G} (outside : ∀ n : ℤ, u ^ n ∈ F → n = 0) :
    FreePair (of u : HNNExtension G F F φ) t := by
  refine (injective_iff_map_eq_one _).2 fun x one => ?_
  obtain ⟨n, l, chain, rfl⟩ := exists_syllables x
  let w : NormalWord.ReducedWord G F F := ⟨u ^ n, l.map fun s => (s.1, u ^ s.2),
    (List.isChain_map _).2 (chain.imp fun _ _ h mem => h (outside _ (by simpa [toSubgroup] using mem)))⟩
  have : w.prod φ = 1 := by simpa [w, NormalWord.ReducedWord.prod, map_list_prod, comp_def] using one
  obtain rfl : l = [] := by simpa [w] using ReducedWord.toList_eq_nil_of_mem_of_range φ w (this ▸ one_mem _)
  have : u ^ n = 1 := of_injective φ (by simpa using one)
  simp [outside n (this ▸ one_mem F)]

/-- **A new letter that centralizes a subgroup.** Let no nonzero power of `u` lie in the subgroup `F`, and let `μ ∈ F`.
Then `u` and `μ t` are free, for a new element `t` that commutes with `F`. -/
theorem exists_free_centralizer (F : Subgroup G) {μ : G} (hμ : μ ∈ F) :
    ∃ (E : Type) (_ : Group E) (i : G →* E) (t : E), (∀ f ∈ F, Commute t (i f)) ∧
      ∀ u, (∀ n : ℤ, u ^ n ∈ F → n = 0) → FreePair (i u) (i μ * t) := by
  refine ⟨HNNExtension G F F (MulAut.conj ⟨μ, hμ⟩), inferInstance, of, (of μ)⁻¹ * t, fun f hf => ?_, fun u outside => ?_⟩
  · rw [commute_iff_eq, mul_assoc, t_mul_of ⟨f, hf⟩]
    simp [mul_assoc]
  · rw [mul_inv_cancel_left]
    exact freePair_stableLetter _ outside

end FourSphere
