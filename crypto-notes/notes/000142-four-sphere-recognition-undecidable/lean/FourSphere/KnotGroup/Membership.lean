import FourSphere.KnotGroup.Involutions

/-!
# From words to membership (Section 4.1)

Mihailova's construction, with conjugate involutions as generators. In `Δ = ⟨z, α | z²⟩ × ⟨s, β | s²⟩`, the conjugates
`hᵢ = (zs) ^ᶜ κᵢ` generate a subgroup `H`, and a word `w` is trivial in `Q` exactly when `w* = [w, tₚ]` lies in `H`.
-/
namespace FourSphere

open Equiv
open FreeGroup (of)

variable {G : Type} [Group G] {m p : ℕ}

/-! ## The group `Δ` -/

/-- The generators of `Δ`. -/
inductive Letter | z | α | s | β

/-- Each factor of `Δ` is the free product of a group of order 2 and an infinite cyclic group. -/
abbrev Factor : Type := PresentedGroup {of true * of true}

namespace Factor

/-- The generator of order 2. -/
def z : Factor := .of true

/-- The generator of infinite order. -/
def α : Factor := .of false

theorem z_sq : z * z = 1 := PresentedGroup.one_of_mem (x := of true * of true) rfl

theorem exists_hom {t : G} (sq : t * t = 1) (a : G) : ∃ φ : Factor →* G, φ z = t ∧ φ α = a :=
  ⟨PresentedGroup.toGroup (f := (cond · t a)) (by simpa), by simp [z, α]⟩

theorem generated (S : Subgroup Factor) (hz : z ∈ S) (hα : α ∈ S) (g) : g ∈ S :=
  PresentedGroup.generated_by _ S (Bool.rec hα hz) g

theorem z_ne_one : z ≠ 1 := fun e => by
  obtain ⟨φ, eq, -⟩ := exists_hom (swap_mul_self true false) 1
  simpa [e] using DFunLike.congr_fun eq true

theorem infiniteOrder_α : ¬IsOfFinOrder α := fun finite => by
  obtain ⟨φ, -, eq⟩ := exists_hom (mul_one 1) (Multiplicative.ofAdd (1 : ℤ))
  simpa [eq] using (φ.isOfFinOrder finite).eq_one'

end Factor

/-- The group `Δ = ⟨z, α | z²⟩ × ⟨s, β | s²⟩`. -/
abbrev Δ : Type := Factor × Factor

/-- The value in `Δ` of a word in the four letters. -/
def Δ.value : FreeGroup Letter →* Δ :=
  FreeGroup.lift fun | .z => (.z, 1) | .α => (.α, 1) | .s => (1, .z) | .β => (1, .α)

/-- The subgroup `H = ⟨h₁, …, hₘ⟩`, where `hᵢ = (zs) ^ᶜ κᵢ`. -/
def Δ.H (κ : Fin m → FreeGroup Letter) : Subgroup Δ := .closure (Set.range fun i => (.z, .z) ^ᶜ Δ.value (κ i))

/-- The six defining relations of `Δ`. -/
theorem Δ.exists_hom (f : FreeGroup Letter →* G) (hz : f (of .z) * f (of .z) = 1) (hs : f (of .s) * f (of .s) = 1)
    (commute : ∀ l ∈ [Letter.z, .α], ∀ l' ∈ [Letter.s, .β], Commute (f (of l)) (f (of l'))) :
    ∃ φ : Δ →* G, ∀ w, φ (Δ.value w) = f w := by
  obtain ⟨φ, φz, φα⟩ := Factor.exists_hom hz (f (of .α))
  obtain ⟨ψ, ψz, ψα⟩ := Factor.exists_hom hs (f (of .β))
  have spread (χ : Factor →* G) {x : G} (hz : Commute x (χ .z)) (hα : Commute x (χ .α)) (g) : Commute x (χ g) :=
    Factor.generated ((Subgroup.centralizer {x}).comap χ) (by rintro _ rfl; exact hz)
      (by rintro _ rfl; exact hα) g x rfl
  have all (g g') : Commute (ψ g') (φ g) := by
    refine spread φ (spread ψ ?_ ?_ g').symm (spread ψ ?_ ?_ g').symm g <;> simp [*]
  let both : Δ →* G := φ.noncommCoprod ψ fun g g' => (all g g').symm
  exact ⟨both, DFunLike.congr_fun <| FreeGroup.ext_hom (both.comp Δ.value) f fun l => by
    cases l <;> simp [both, Δ.value, φz, φα, ψz, ψα]⟩

/-! ## The words -/

/-- The word `tᵢ = z ^ᶜ αⁱ`. -/
def tWord (i : ℕ) : FreeGroup Letter := of .z ^ᶜ (of .α ^ i)

/-- A word in the generators of `Q`, as a word in `z` and `α`. -/
def inLetters : FreeGroup (Fin p) →* FreeGroup Letter := FreeGroup.lift fun i => tWord i

/-- The words `κᵢ`: they are the words `αⁱ R βⁱ`, where `0 ≤ i ≤ p` and `R` is empty or a relator. -/
def conjugators (Rs : List (FreeGroup (Fin p))) : List (FreeGroup Letter) :=
  (List.range (p + 1)).flatMap fun i => (1 :: Rs).map fun R => of .α ^ i * inLetters R * of .β ^ i

/-- The word `w* = [w, tₚ]`. -/
def starWord (w : FreeGroup (Fin p)) : FreeGroup Letter := bracket (inLetters w) (tWord p)

/-! ## Lemma 4.1 -/

namespace Factor

/-- The involution `tᵢ` of a factor. -/
def t (i : ℕ) : Factor := z ^ᶜ (α ^ i)

/-- The value of a word in the involutions `tᵢ`. -/
def word : FreeGroup (Fin p) →* Factor := FreeGroup.lift fun i => t i

end Factor

open Factor (t word)

variable {Rs : List (FreeGroup (Fin p))} {w : FreeGroup (Fin p)}

theorem Δ.value_tWord (i : ℕ) : Δ.value (tWord i) = (t i, 1) := by simp [tWord, Δ.value, t]

theorem Δ.value_inLetters (w : FreeGroup (Fin p)) : Δ.value (inLetters w) = (word w, 1) :=
  DFunLike.congr_fun (FreeGroup.ext_hom (Δ.value.comp inLetters) ((MonoidHom.inl _ _).comp word)
    (by simp [inLetters, word, Δ.value_tWord])) w

theorem Δ.value_starWord (w : FreeGroup (Fin p)) : Δ.value (starWord w) = (bracket (word w) (t p), 1) := by
  simp [starWord, bracket, Δ.value_inLetters, Δ.value_tWord]

/-- The generators of `H` are the pairs `(tᵢ ^ᶜ R, tᵢ)`. -/
theorem Δ.H_le_iff {S : Subgroup Δ} :
    Δ.H (conjugators Rs).get ≤ S ↔ ∀ i ≤ p, ∀ R ∈ 1 :: Rs, (t i ^ᶜ word R, t i) ∈ S := by
  have pair (i : ℕ) (R : FreeGroup (Fin p)) :
      (.z, .z) ^ᶜ Δ.value (of .α ^ i * inLetters R * of .β ^ i) = (t i ^ᶜ word R, t i) := by
    simp only [map_mul, Δ.value_inLetters]
    simp [Δ.value, t, conjBy_mul]
  rw [Δ.H, Subgroup.closure_le, Set.range_subset_iff]
  refine (List.forall_mem_iff_get (p := fun κ => (.z, .z) ^ᶜ Δ.value κ ∈ S)).symm.trans ?_
  simp only [conjugators, List.forall_mem_flatMap, List.forall_mem_map, pair, List.mem_range, Nat.lt_succ_iff]

/-- If `w = 1` in `Q`, then `w*` lies in `H`. The words that commute with all the `tᵢ` up to `H` form a normal subgroup,
and it contains the relators. -/
theorem TrivialIn.starWord_mem (trivial : TrivialIn Rs w) : Δ.value (starWord w) ∈ Δ.H (conjugators Rs).get := by
  have gens := Δ.H_le_iff.1 (le_refl (Δ.H (conjugators Rs).get))
  generalize Δ.H (conjugators Rs).get = H at gens
  let T : Subgroup Factor := .closure (t '' {i | i ≤ p})
  have word_mem (w : FreeGroup (Fin p)) : word w ∈ T := FreeGroup.range_lift_eq_closure.trans_le
    (Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, i.2.le, rfl⟩)) ⟨w, rfl⟩
  have relator (R) (hR : R ∈ 1 :: Rs) : ∀ x ∈ T, (x ^ᶜ word R, x) ∈ H :=
    (Subgroup.closure_le (H.comap ((MulAut.conj (word R)).symm.toMonoidHom.prod (.id _)))).2
      (by rintro _ ⟨i, hi, rfl⟩; exact gens i hi R hR)
  have diagonal {x} (hx : x ∈ T) : (x, x) ∈ H := by simpa using relator 1 (by simp) x hx
  have conj_mem {x} (hx : x ∈ T) (w : FreeGroup (Fin p)) : x ^ᶜ word w ∈ T :=
    mul_mem (mul_mem (inv_mem (word_mem w)) hx) (word_mem w)
  let N : Subgroup (FreeGroup (Fin p)) :=
    { carrier := {w | ∀ x ∈ T, (x ^ᶜ word w, x) ∈ H}
      one_mem' := relator 1 (by simp)
      mul_mem' := fun {w w'} h h' x hx => by
        simpa [conjBy_mul] using mul_mem (mul_mem (h' _ (conj_mem hx w)) (inv_mem (diagonal (conj_mem hx w)))) (h x hx)
      inv_mem' := fun {w} h x hx => by
        simpa using mul_mem (mul_mem (diagonal (conj_mem hx w⁻¹)) (inv_mem (h _ (conj_mem hx w⁻¹)))) (diagonal hx) }
  have : N.Normal := ⟨fun w h g x hx => by
    simpa [conjBy, mul_assoc] using
      mul_mem (mul_mem (diagonal (word_mem g)) (h _ (conj_mem hx g))) (inv_mem (diagonal (word_mem g)))⟩
  have central : w ∈ N := by
    refine Subgroup.normalClosure_le_normal ?_ trivial
    rintro R (⟨i, rfl⟩ | hR) x hx
    · simpa [word, t, ← mul_conjBy, Factor.z_sq] using diagonal hx
    · exact relator R (.tail _ hR) x hx
  have last : t p ∈ T := Subgroup.subset_closure ⟨p, le_refl p, rfl⟩
  simpa [Δ.value_starWord, bracket, conjBy, mul_assoc] using mul_mem (inv_mem (central _ last)) (diagonal last)

/-- If `w*` lies in `H`, then `w = 1` in `Q`. Let a factor act on `ℤ` copies of `Q × Q`, so that on the copy 0 the
generators of `Q` multiply the first coordinate and `tₚ` exchanges the coordinates. The two entries of an element of `H`
act there in the same way. -/
theorem trivialIn_of_starWord_mem (mem : Δ.value (starWord w) ∈ Δ.H (conjugators Rs).get) : TrivialIn Rs w := by
  let Q := PresentedGroup (involutionRelators Rs)
  let q : FreeGroup (Fin p) →* Perm (Q × Q) := (MulAction.toPermHom (Q × Q) _).comp ((PresentedGroup.mk _).prod 1)
  have kills {R} (h : R ∈ involutionRelators Rs) : q R = 1 := Equiv.ext fun x => by
    simp [q, PresentedGroup.one_of_mem h]
  let τ (i : ℤ) : Perm (Q × Q) := if h : i.toNat < p then q (of ⟨_, h⟩) else prodComm Q Q
  have sq (i x) : τ i (τ i x) = x := by
    simp only [τ]
    split_ifs
    · rw [← Perm.mul_apply, ← map_mul, kills (.inl ⟨_, rfl⟩), Perm.one_apply]
    · rfl
  let z (x : ℤ × Q × Q) := (x.1, τ x.1 x.2)
  have two (x) : z (z x) = x := Prod.ext rfl (sq ..)
  obtain ⟨ρ, ρz, ρα⟩ := Factor.exists_hom (t := (⟨z, z, two, two⟩ : Perm _)) (Equiv.ext two)
    ((Equiv.addRight 1).prodCongr (.refl _))
  -- The pairs `(g, π)` such that `g` acts as `π` on the copy 0.
  let Acts : Subgroup (Factor × Perm (Q × Q)) :=
    { carrier := {g | ∀ x, ρ g.1 (0, x) = (0, g.2 x)}
      one_mem' := by simp
      mul_mem' := fun h h' x => by simp [h _, h' _]
      inv_mem' := fun {g} h x => by rw [Prod.fst_inv, map_inv, Perm.inv_eq_iff_eq, h]; simp }
  have acts_t (i : ℕ) : (t i, τ i) ∈ Acts := fun x => by
    have shift (x) : (ρ .α ^ i) (0, x) = ((i : ℤ), x) := by induction i <;> simp_all [pow_succ']
    simp only [t, conjBy, map_mul, map_inv, map_pow, Perm.mul_apply, Perm.inv_eq_iff_eq, shift, ρz]
    rfl
  have acts_word (w : FreeGroup (Fin p)) : (word w, q w) ∈ Acts :=
    (Subgroup.closure_le (Acts.comap (word.prod q))).2
      (Set.range_subset_iff.2 fun i : Fin p => by simpa [word, τ] using acts_t i)
      ((FreeGroup.closure_range_of _).ge trivial)
  let S : Subgroup Δ :=
    { carrier := {g | ∃ π, (g.1, π) ∈ Acts ∧ (g.2, π) ∈ Acts}
      one_mem' := ⟨1, Acts.one_mem, Acts.one_mem⟩
      mul_mem' := fun ⟨π, h⟩ ⟨π', h'⟩ => ⟨π * π', Acts.mul_mem h.1 h'.1, Acts.mul_mem h.2 h'.2⟩
      inv_mem' := fun ⟨π, h⟩ => ⟨π⁻¹, Acts.inv_mem h.1, Acts.inv_mem h.2⟩ }
  have conj {g g'} (h : g ∈ Acts) (h' : g' ∈ Acts) : g ^ᶜ g' ∈ Acts := mul_mem (mul_mem (inv_mem h') h) h'
  obtain ⟨π, first, second⟩ := (Δ.H_le_iff (S := S)).2 (fun i _ R hR => ⟨τ i, by
    have : q R = 1 := (List.mem_cons.1 hR).elim (by simp +contextual) fun h => kills (.inr h)
    simpa [this] using conj (acts_t i) (acts_word R), acts_t i⟩) mem
  rw [Δ.value_starWord] at first second
  have := (mul_mem (inv_mem (acts_word w)) (conj (acts_word w) (acts_t p)) (1, 1)).symm.trans
    ((first (1, 1)).trans (second (1, 1)).symm)
  have : (bracket (q w) (τ p) (1, 1)).2 = 1 := by rw [map_one] at this; exact congrArg (·.2.2) this
  rw [show τ p = prodComm Q Q by simp [τ]] at this
  exact PresentedGroup.mk_eq_one_iff.1 (by simpa [bracket, conjBy, q] using this)

/-- **Lemma 4.1.** The word `w*` lies in `H` if and only if `w = 1` in `Q`. -/
theorem starWord_mem_iff : Δ.value (starWord w) ∈ Δ.H (conjugators Rs).get ↔ TrivialIn Rs w :=
  ⟨trivialIn_of_starWord_mem, TrivialIn.starWord_mem⟩

end FourSphere
