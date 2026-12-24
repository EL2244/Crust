import RelationGap.Group.Matrices

/-!
# Lemma 6.1: presentations of S₃ and SL₂(𝔽₃)

The groups ⟨a, b | aba = bab, a² = 1⟩ and ⟨u, v | uvu = vuv, u³ = 1⟩ are S₃ and SL₂(𝔽₃). We state this as the universal
property: any two elements with these relations are the images of the standard generators under a homomorphism. Both proofs
list the cosets of a cyclic subgroup, three for the first group and four for the second.
-/

namespace RelationGap

open Subgroup

variable {Γ Q : Type} [Group Γ] [Group Q]

/-- The elements `c i` represent all the cosets of ⟨s⟩ in ⟨x, y⟩. -/
structure CosetTable {m : ℕ} (x y s : Γ) (c : Fin (m + 1) → Γ) (n : ℕ) : Prop where
  orders : x ^ (n + 1) = 1 ∧ y ^ (n + 1) = 1 ∧ s ^ (n + 1) = 1
  mem (P : Subgroup Γ) : x ∈ P → y ∈ P → s ∈ P ∧ ∀ i, c i ∈ P
  first : c 0 = 1
  mul_x : ∀ i, ∃ j, ∃ k : ℕ, x * c i = c j * s ^ k
  mul_y : ∀ i, ∃ j, ∃ k : ℕ, y * c i = c j * s ^ k

namespace CosetTable

variable {m n : ℕ}

theorem exists_eq {x y s g : Γ} {c : Fin (m + 1) → Γ} (T : CosetTable x y s c n) (hg : g ∈ closure {x, y}) :
    ∃ p : Fin (m + 1) × Fin (n + 1), g = c p.1 * s ^ p.2.1 := by
  let M : Submonoid Γ :=
    { carrier := {g | ∀ i, ∃ j, ∃ k : ℕ, g * c i = c j * s ^ k}
      one_mem' := fun i => ⟨i, 0, by simp⟩
      mul_mem' := fun {g h} hg hh i => by
        obtain ⟨j, k, e⟩ := hh i
        obtain ⟨j', k', e'⟩ := hg j
        exact ⟨j', k' + k, by rw [mul_assoc, e, ← mul_assoc, e', pow_add, mul_assoc]⟩ }
  have finite : ∀ w ∈ ({x, y} : Set Γ), IsOfFinOrder w := by
    rintro _ (rfl | rfl)
    exacts [isOfFinOrder_iff_pow_eq_one.2 ⟨_, n.succ_pos, T.orders.1⟩,
      isOfFinOrder_iff_pow_eq_one.2 ⟨_, n.succ_pos, T.orders.2.1⟩]
  have : g ∈ M := (Submonoid.closure_le (S := M)).2 (Set.pair_subset T.mul_x T.mul_y)
    ((closure_toSubmonoid_of_isOfFinOrder finite).le hg)
  obtain ⟨j, k, e⟩ := this 0
  exact ⟨(j, ⟨k % (n + 1), Nat.mod_lt _ n.succ_pos⟩), by rw [← pow_eq_pow_mod k T.orders.2.2, ← e, T.first, mul_one]⟩

/-- If the elements that the table lists in Q × Γ have each element of Q once as their first coordinate, then they form the
graph of a homomorphism. -/
theorem exists_hom {x y s : Q × Γ} {c : Fin (m + 1) → Q × Γ} (T : CosetTable x y s c n)
    (h : Function.Bijective fun p : Fin (m + 1) × Fin (n + 1) => (c p.1).1 * s.1 ^ p.2.1) :
    closure {x.1, y.1} = ⊤ ∧ ∃ f : Q →* Γ, f x.1 = x.2 ∧ f y.1 = y.2 := by
  have hx : x ∈ closure {x, y} := subset_closure (.inl rfl)
  have hy : y ∈ closure {x, y} := subset_closure (.inr rfl)
  have onto (q : Q) : ∃ g ∈ closure {x, y}, g.1 = q :=
    have ⟨p, hp⟩ := h.2 q
    have ⟨hs, hc⟩ := T.mem _ hx hy
    ⟨c p.1 * s ^ p.2.1, mul_mem (hc _) (pow_mem hs _), hp⟩
  choose f mem fst using onto
  have graph {g : Q × Γ} (hg : g ∈ closure {x, y}) : f g.1 = g := by
    obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro (T.exists_eq (mem g.1)) (T.exists_eq hg)
    rw [hp, h.1 (a₁ := p) (a₂ := q) ((congrArg Prod.fst hp).symm.trans ((fst _).trans (congrArg Prod.fst hq))), hq]
  refine ⟨(eq_top_iff' _).2 fun q => ?_, .mk' (fun q => (f q).2) fun p q => ?_,
    congrArg Prod.snd (graph hx), congrArg Prod.snd (graph hy)⟩
  · simpa [MonoidHom.map_closure, Set.image_insert_eq, fst] using mem_map_of_mem (.fst Q Γ) (mem q)
  · simpa [fst] using congrArg Prod.snd (graph (mul_mem (mem p) (mem q)))

end CosetTable

/-! ## The first group -/

abbrev S₃ : Type := Equiv.Perm (Fin 3)

def S₃.a : S₃ := Equiv.swap 0 1
def S₃.b : S₃ := Equiv.swap 1 2

/-- The cosets of ⟨a⟩ are those of 1, b and ab. -/
theorem Braid.cosets_of_sq {a b : Γ} (h : Braid a b) (ha : a ^ 2 = 1) : CosetTable a b a ![1, b, a * b] 1 where
  orders := ⟨ha, h.pow_eq_one ha, ha⟩
  mem P ha hb := ⟨ha, fun | 0 => P.one_mem | 1 => hb | 2 => P.mul_mem ha hb⟩
  first := rfl
  mul_x
    | 0 => ⟨0, 1, by simp⟩
    | 1 => ⟨2, 0, by simp⟩
    | 2 => ⟨1, 0, by simp [← mul_assoc, ← pow_two, ha]⟩
  mul_y
    | 0 => ⟨1, 0, by simp⟩
    | 1 => ⟨0, 0, by simp [← pow_two, h.pow_eq_one ha]⟩
    | 2 => ⟨2, 1, by simp [← mul_assoc, h.eq]⟩

theorem S₃.presentation {a b : Γ} (h : Braid a b) (ha : a ^ 2 = 1) :
    closure {S₃.a, S₃.b} = ⊤ ∧ ∃ f : S₃ →* Γ, f S₃.a = a ∧ f S₃.b = b := by
  have braid : Braid (S₃.a, a) (S₃.b, b) := Prod.ext (by decide +kernel : S₃.a * S₃.b * S₃.a = S₃.b * S₃.a * S₃.b) h
  refine (braid.cosets_of_sq (Prod.ext (by decide +kernel : S₃.a ^ 2 = 1) ha)).exists_hom ?_
  have : Function.Bijective fun p : Fin 3 × Fin 2 => ![1, S₃.b, S₃.a * S₃.b] p.1 * S₃.a ^ p.2.1 := by decide +kernel
  convert this using 2 with ⟨i, _⟩
  fin_cases i <;> rfl

/-! ## The second group -/

/-- With z = (uv)³, the element uz has order six, and the cosets of its powers are those of 1, v, uv and u²v. -/
theorem Braid.cosets_of_cube {u v z : Γ} (h : Braid u v) (hu : u ^ 3 = 1) (hz : (u * v) ^ 3 = z) :
    CosetTable u v (u * z) ![1, v, u * v, u ^ 2 * v] 5 := by
  have hv : v ^ 3 = 1 := h.pow_eq_one hu
  have hz₂ : z ^ 2 = 1 := hz ▸ h.cube_sq hu
  have square : z = (u ^ 2 * v) ^ 2 := hz ▸ h.cube_eq_sq
  have pow (k : ℕ) : (u * z) ^ k = u ^ (k % 3) * z ^ (k % 2) := by
    rw [Commute.mul_pow (hz ▸ h.commute : Commute u z), pow_eq_pow_mod k hu, pow_eq_pow_mod k hz₂]
  have vv : v * v = u ^ 2 * v * (u ^ 2 * z) :=
    calc v * v = z * v⁻¹ * z := by
          rw [← ((hz ▸ h.cube_comm ▸ h.symm.commute : Commute v z).inv_left).eq, mul_assoc, ← pow_two z, hz₂, ← hv]
          simp [pow_succ, mul_assoc]
      _ = (u ^ 2 * v) ^ 2 * v⁻¹ * z := by rw [← square]
      _ = _ := by simp [pow_succ, mul_assoc]
  have vuuv : v * (u ^ 2 * v) = u * z :=
    calc v * (u ^ 2 * v) = u ^ 3 * (v * (u ^ 2 * v)) := by rw [hu, one_mul]
      _ = u * z := by simp [square, pow_succ, mul_assoc]
  exact
    { orders := ⟨by simp [pow_eq_pow_mod 6 hu], by simp [pow_eq_pow_mod 6 hv], by simp [pow]⟩
      mem := fun P hu hv => ⟨P.mul_mem hu (hz ▸ P.pow_mem (P.mul_mem hu hv) 3),
        fun | 0 => P.one_mem | 1 => hv | 2 => P.mul_mem hu hv | 3 => P.mul_mem (P.pow_mem hu 2) hv⟩
      first := rfl
      mul_x := fun
        | 0 => ⟨0, 4, by simp [pow]⟩
        | 1 => ⟨2, 0, by simp⟩
        | 2 => ⟨3, 0, by simp [pow_two, mul_assoc]⟩
        | 3 => ⟨1, 0, by simp [← mul_assoc, ← pow_succ', hu]⟩
      mul_y := fun
        | 0 => ⟨1, 0, by simp⟩
        | 1 => ⟨3, 5, by simp [pow, vv]⟩
        | 2 => ⟨2, 4, by simp [pow, ← mul_assoc, h.eq]⟩
        | 3 => ⟨0, 1, by simp [vuuv]⟩ }

open SL₂₃ in
theorem SL₂₃.presentation {x y : Γ} (h : Braid x y) (hx : x ^ 3 = 1) :
    Subgroup.closure {u, v} = ⊤ ∧ ∃ f : SL₂₃ →* Γ, f u = x ∧ f v = y := by
  have both : Braid (u, x) (v, y) := Prod.ext braid h
  refine (both.cosets_of_cube (Prod.ext u_cube hx) (z := (z, (x * y) ^ 3)) (Prod.ext uv_cube rfl)).exists_hom ?_
  have : Function.Bijective fun p : Fin 4 × Fin 6 => ![1, v, u * v, u ^ 2 * v] p.1 * (u * z) ^ p.2.1 := by
    decide +kernel
  convert this using 2 with ⟨i, _⟩
  fin_cases i <;> rfl

theorem S₃.generators : closure {S₃.a, S₃.b} = ⊤ := (S₃.presentation (a := (1 : S₃)) (b := 1) rfl (one_pow 2)).1

theorem SL₂₃.generators : Subgroup.closure {SL₂₃.u, SL₂₃.v} = ⊤ := (SL₂₃.presentation SL₂₃.braid SL₂₃.u_cube).1

end RelationGap
