import PolynomialFactoring.Linear.Core
import PolynomialFactoring.Fourier.Derivatives
import PolynomialFactoring.Mixing.Mixing

/-!
# The stabilizer of a family of functionals (Lemma 14.1)

This is the stabilizer theorem in the one case that is needed: for the graph of an invariant map `ξ` from a type `T` to
the dual space. A pair `(g, γ)` is *popular* if it is the difference of two points of the graph in many ways. By mixing,
the difference of two independent popular pairs is popular. So the differences of popular pairs form a group.

The dual space is not a sort. That does no harm, because `g` determines `γ`.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω V A B C D : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] [Coding Ω D] {M : Coloring Ω} {b : B}
  {c : C}

/-- What is invariant over each of two independent objects is invariant without them. -/
theorem Invariant.of_independent [M.Short 100 A] [M.Short 100 B] [M.Short 100 C] [M.Short 100 D] {β : Type} {f : A → β}
    {d : D} (hc : M.Invariant (c, b) f) (hd : M.Invariant (d, b) f) (independent : M.rk d (c, b) = M.rk d b) :
    M.Invariant b f := by
  obtain ⟨F, hF, self⟩ := hc.exists_family
  obtain ⟨c', same, generic⟩ := M.exists_generic c (d, b) c
  have gives : M.Invariant (d, b) fun z : C => ∀ x, F (z, b) x = f x := by invariant
  have block := invariant_block (M := M) (b := b) (f := fun z : C => F (z, b)) (a := c) (x := c')
    (by simp only [funext_iff]; invariant) (self.trans (funext ((gives same).mp (congrFun self))).symm)
    (by ranks [(show M.Same (c, b) (c', b) by rearrange same).rk_eq])
  intro x y same
  obtain ⟨z, same⟩ := same.extend c
  have e : F (z, b) = F (c, b) := (block (a := c) (a' := z) (by rearrange same)).mp rfl
  rw [← self]
  exact (hF (a := ((c, b), x)) (a' := ((z, b), y)) (by rearrange same)).trans (congrFun e y)

variable [Fintype V] [AddCommGroup V] {ℓ : ℕ} [Fact ℓ.Prime]

variable (Ω) in
/-- `p` is the difference of two points of the graph of `ξ` in more than a few ways. -/
def Popular (T : Finset V) (ξ : V → V →+ ZMod ℓ) (p : V × (V →+ ZMod ℓ)) : Prop :=
  slack Ω < #{t | Grows T ξ p.1 p.2 t}

variable (Ω) in
/-- The *stabilizer* of the graph consists of the differences of two popular pairs. -/
def Stabilizes (T : Finset V) (ξ : V → V →+ ZMod ℓ) (r : V × (V →+ ZMod ℓ)) : Prop :=
  ∃ p q, Popular Ω T ξ p ∧ Popular Ω T ξ q ∧ p - q = r

variable {T : Finset V} {ξ : V → V →+ ZMod ℓ} {p q v : V × (V →+ ZMod ℓ)} {g t t' t₀ : V} {γ ω : V →+ ZMod ℓ}

theorem Popular.neg (h : Popular Ω T ξ p) : Popular Ω T ξ (-p) :=
  h.trans_le <| Nat.cast_le.2 <| card_le_card_of_injOn (· + p.1) (fun t ht => by
    obtain ⟨first, second, e⟩ := (mem_filter.1 ht).2
    simpa [Grows, first, second, ← e] using id) (add_left_injective _).injOn

variable [Coding Ω V] [M.Hides V] [M.Short 240 B] [M.Short 220 C]

/-- One generic way to write `p` as a difference is enough, if it lies in an invariant family of such ways. -/
theorem Invariant.popular {P : V → Prop} (hP : M.Invariant c P) (ht : P t) (generic : M.rk t c = 1) (shift : V)
    (grows : ∀ t, P t → Grows T ξ p.1 p.2 (t + shift)) : Popular Ω T ξ p := by
  have dense := Invariant.dense (M := M) (b := c) (S := {t | P t}) (by invariant) (by simpa using ht) generic
  refine (lt_of_mul_lt_mul_left (pow_succ (slack Ω) 2 ▸ (M.slack_pow_lt_card V 3).trans_le dense)
    (sq_nonneg _)).trans_le ?_
  exact Nat.cast_le.2 (card_le_card_of_injOn (· + shift) (fun t h => by simpa using grows t (by simpa using h))
    (add_left_injective _).injOn)

/-! ## Popular pairs are invariant -/

variable (hξ : M.Invariant b fun p : V × V => ξ p.1 p.2)
include hξ

/-- Few means one: the points at which `ξ` grows by `γ` form a set that depends only on `g`. -/
theorem invariant_grows (h : Grows (M.tp t₀ b) ξ g γ t) (h' : Grows (M.tp t₀ b) ξ g γ t')
    (generic : M.rk t' (t, g, b) = 1) : M.Invariant (g, b) (Grows (M.tp t₀ b) ξ g γ) := by
  have block := invariant_block (M := M) (b := (g, b)) (f := fun t => ξ (t + g) - ξ t)
    (by simp only [DFunLike.ext_iff, AddMonoidHom.sub_apply]; invariant) (h.2.2.trans h'.2.2.symm)
    (by ranks [M.rk_le_one t' (g, b)])
  simp only [h.2.2] at block
  unfold Grows
  invariant

theorem Popular.invariant (h : Popular Ω (M.tp t₀ b) ξ p) : M.Invariant (p.1, b) (Grows (M.tp t₀ b) ξ p.1 p.2) := by
  obtain ⟨t, ht, -⟩ := M.exists_generic_of_card b h
  obtain ⟨t', ht', generic⟩ := M.exists_generic_of_card (t, p.1, b) h
  exact invariant_grows hξ (mem_filter.1 ht).2 (mem_filter.1 ht').2 generic

/-- The vector of a popular pair determines its functional. -/
theorem Popular.invariant_snd (h : Popular Ω (M.tp t₀ b) ξ (g, γ)) : M.Invariant (g, b) fun x => γ x := by
  obtain ⟨t, ht, -⟩ := M.exists_generic_of_card b h
  have ht : Grows _ ξ g γ t := (mem_filter.1 ht).2
  have := h.invariant hξ
  intro x y same
  have value : M.Invariant (g, b) fun y => ∃ t, Grows (M.tp t₀ b) ξ g γ t ∧ ξ (t + g) y - ξ t y = γ x := by invariant
  obtain ⟨t', ht', e⟩ := (value same).mp ⟨t, ht, DFunLike.congr_fun ht.2.2 x⟩
  exact e.symm.trans (DFunLike.congr_fun ht'.2.2 y)

variable (t₀) in
/-- The values of the popular pairs can be described without mentioning functionals. -/
theorem invariant_popular (r : ZMod ℓ) :
    M.Invariant b fun p : V × V => ∃ γ, Popular Ω (M.tp t₀ b) ξ (p.1, γ) ∧ γ p.2 = r := by
  refine Invariant.congr (f := fun p : V × V => ∃ t, Popular Ω (M.tp t₀ b) ξ (p.1, ξ (t + p.1) - ξ t) ∧
    (ξ (t + p.1) - ξ t) p.2 = r) ?_ fun p => propext ⟨fun ⟨γ, h, e⟩ => ?_, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  · simp only [Popular, Grows, DFunLike.ext_iff, AddMonoidHom.sub_apply]
    invariant
  · obtain ⟨t, ht, -⟩ := M.exists_generic_of_card b h
    obtain ⟨-, -, (rfl : ξ (t + p.1) - ξ t = γ)⟩ := (mem_filter.1 ht).2
    exact ⟨t, h, e⟩

variable (t₀) in
/-- So can the values of the stabilizer. -/
theorem invariant_stabilizes (r : ZMod ℓ) :
    M.Invariant b fun p : V × V => ∃ ω, Stabilizes Ω (M.tp t₀ b) ξ (p.1, ω) ∧ ω p.2 = r := by
  have values := invariant_popular t₀ hξ
  refine Invariant.congr (f := fun p : V × V => ∃ (r' : ZMod ℓ) (g₁ g₂ : V), g₁ - g₂ = p.1 ∧
    (∃ γ, Popular Ω (M.tp t₀ b) ξ (g₁, γ) ∧ γ p.2 = r + r') ∧ ∃ γ, Popular Ω (M.tp t₀ b) ξ (g₂, γ) ∧ γ p.2 = r')
    (by invariant) fun p => propext ⟨?_, ?_⟩
  · rintro ⟨ω, ⟨p₁, p₂, h₁, h₂, e⟩, rfl⟩
    obtain rfl : p₁.2 - p₂.2 = ω := congrArg Prod.snd e
    exact ⟨p₂.2 p.2, _, _, congrArg Prod.fst e, ⟨p₁.2, h₁, by simp⟩, p₂.2, h₂, rfl⟩
  · rintro ⟨r', g₁, g₂, e, ⟨γ₁, h₁, e₁⟩, γ₂, h₂, e₂⟩
    exact ⟨γ₁ - γ₂, ⟨_, _, h₁, h₂, Prod.ext e rfl⟩, by simp [e₁, e₂]⟩

/-- If one popular pair is generic, then some popular pair is generic over any parameter. -/
theorem Popular.exists_generic (h : Popular Ω (M.tp t₀ b) ξ (g, γ)) (generic : M.rk g b = 1) (c : C) :
    ∃ v, Popular Ω (M.tp t₀ b) ξ v ∧ M.rk v.1 (b, c) = 1 := by
  obtain ⟨u, same, independent⟩ := M.exists_generic g b c
  have values := invariant_popular t₀ hξ
  have : M.Invariant b fun u : V => ∃ y, ∃ γ, Popular Ω (M.tp t₀ b) ξ (u, γ) ∧ γ y = 0 := by invariant
  obtain ⟨-, ν, hν, -⟩ := (this same).mp ⟨0, γ, h, map_zero γ⟩
  exact ⟨(u, ν), hν, independent.trans generic⟩

/-! ## The stabilizer is a group, and a graph -/

variable (deep : 2 * rounds Ω ≤ M.depth)
include deep

/-- By mixing, a generic popular pair stays generic and popular when a popular pair is subtracted. -/
theorem Popular.sub (hp : Popular Ω (M.tp t₀ b) ξ p) (finer : M.Determines c (p.1, b))
    (hv : Popular Ω (M.tp t₀ b) ξ v ∧ M.rk v.1 c = 1) : Popular Ω (M.tp t₀ b) ξ (v - p) ∧ M.rk (v - p).1 c = 1 := by
  obtain ⟨g, γ⟩ := p
  obtain ⟨u, ν⟩ := v
  obtain ⟨hv, (generic : M.rk u c = 1)⟩ := hv
  have back : M.Determines (u - g, c) u := by simpa using (by determined : M.Determines (u - g, c) (u - g + g))
  refine ⟨?_, show M.rk (u - g) c = 1 by ranks [M.rk_le_one (u - g) c]⟩
  obtain ⟨x, hx, gx⟩ := M.exists_generic_of_card (b, u) hv
  obtain ⟨y, hy, gy⟩ := M.exists_generic_of_card (b, g) hp
  have hx : Grows _ ξ u ν x := (mem_filter.1 hx).2
  have hy : Grows _ ξ g γ y := (mem_filter.1 hy).2
  obtain ⟨z, like_x, like_y, gz⟩ := mixing deep ((mem_tp.1 hx.1).symm.trans (mem_tp.1 hy.1))
    (by ranks only [gx, M.rk_le_one x b]) gx gy (by ranks only [generic, M.rk_le_one u b])
  have first := hv.invariant hξ
  have second := hp.invariant hξ
  refine Invariant.popular (P := fun t => Grows (M.tp t₀ b) ξ u ν t ∧ Grows (M.tp t₀ b) ξ g γ t) (by invariant)
    ⟨(first (by rearrange like_x)).mp hx, (second (by rearrange like_y)).mp hy⟩ gz g fun t ⟨k, k'⟩ => ?_
  change Grows _ ξ (u - g) (ν - γ) (t + g)
  rw [Grows, add_add_sub_cancel, ← k.2.2, ← k'.2.2]
  exact ⟨k'.2.1, k.2.1, by abel⟩

variable (popular : Popular Ω (M.tp t₀ b) ξ (g, γ)) (generic : M.rk g b = 1)
include popular generic

theorem Popular.stabilizes (hp : Popular Ω (M.tp t₀ b) ξ p) : Stabilizes Ω (M.tp t₀ b) ξ p :=
  let ⟨v, hv⟩ := popular.exists_generic hξ generic p.1
  ⟨v, _, hv.1, (hp.sub hξ deep (by determined) hv).1, sub_sub_cancel _ _⟩

/-- The stabilizer is a group: subtract four popular pairs in turn from a generic one. -/
theorem Stabilizes.sub (hp : Stabilizes Ω (M.tp t₀ b) ξ p) (hq : Stabilizes Ω (M.tp t₀ b) ξ q) :
    Stabilizes Ω (M.tp t₀ b) ξ (p - q) := by
  obtain ⟨⟨g₁, γ₁⟩, ⟨g₂, γ₂⟩, h₁, h₂, rfl⟩ := hp
  obtain ⟨⟨g₃, γ₃⟩, ⟨g₄, γ₄⟩, h₃, h₄, rfl⟩ := hq
  obtain ⟨v, hv⟩ := popular.exists_generic hξ generic (g₁, -g₂, -g₃, g₄)
  have h₂ : Popular Ω _ ξ (-g₂, -γ₂) := h₂.neg
  have h₃ : Popular Ω _ ξ (-g₃, -γ₃) := h₃.neg
  have v₁ := h₁.sub hξ deep (by determined) hv
  have v₂ := h₂.sub hξ deep (by determined) v₁
  have v₃ := h₃.sub hξ deep (by determined) v₂
  refine ⟨v, _, hv.1, (h₄.sub hξ deep (by determined) v₃).1, ?_⟩
  simp only [← Prod.neg_mk]
  abel

/-- The stabilizer is a graph: a functional above zero is invariant over each of two independent vectors. -/
theorem Stabilizes.eq_zero (above : Stabilizes Ω (M.tp t₀ b) ξ (0, ω)) : ∀ x ∈ M.core V b, ω x = 0 := by
  obtain ⟨⟨g₁, γ₁⟩, ⟨g₂, γ₂⟩, h₁, h₂, e⟩ := above
  obtain rfl : g₁ = g₂ := sub_eq_zero.1 (congrArg Prod.fst e)
  obtain rfl : γ₁ - γ₂ = ω := congrArg Prod.snd e
  obtain ⟨⟨u, ν⟩, hv⟩ := popular.exists_generic hξ generic (g₁, -g₁)
  have minus : Popular Ω _ ξ (-g₁, -γ₂) := h₂.neg
  have v₁ := h₁.sub hξ deep (by determined) hv
  have moved : Popular Ω (M.tp t₀ b) ξ (u, ν - γ₁ + γ₂) := by simpa using (minus.sub hξ deep (by determined) v₁).1
  refine Invariant.eq_zero_on_core (f := fun x => γ₁ x - γ₂ x) (.of_independent (c := g₁) (d := u) ?_ ?_ ?_) _
    fun _ _ => rfl
  · invariant [h₁.invariant_snd hξ, h₂.invariant_snd hξ]
  · exact Invariant.congr (f := fun x => ν x - (ν - γ₁ + γ₂) x)
      (by invariant [hv.1.invariant_snd hξ, moved.invariant_snd hξ]) fun x => by
        simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply]; ring
  · ranks only [hv.2, M.rk_le_one u b]

end PolynomialFactoring.Coloring
