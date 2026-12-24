import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.PadsAsCommonFactors

/-! # The identity of the symbolic sharing

The polynomials in the proof of Theorem 23.35(d), and the formula for the remainder ϱ_o as four sums (`identity`).
Everything is defined in any algebra over the tables, with the values `v` for the symbols, so that it applies both to
polynomials and to their values. The shared products are `x o * y o`. -/

noncomputable section

namespace Pke.IndependentFactors.Top

open Pke.Keys MvPolynomial Classical

variable {X Cl : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {O I I' Name Col Mask Sy J Cp Kd : Type}
  [Fintype Sy] [Fintype J] {a : Top T O I I' Name Col Mask}
  {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} {s : ℕ} {δ : ℝ}

/-- What a realization of the sharing is made of: common factors from a key for each row scheme, and a realization of
the split mask of each task. -/
structure Parts (a : Top T O I I' Name Col Mask) (D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp) (s : ℕ)
    (δ : ℝ) : Type 1 where
  f : ∀ o i, (a.G o i).Keyed T (a.S o i)
  M : ∀ o c, (D o c).Maps s δ

namespace Parts

/-- The key of an origin: a key for each of its rows and each of its split masks. -/
abbrev Key (P : a.Parts D s δ) (o : O) : Type := (∀ i, (P.f o i).K) × ∀ c, (P.M o c).K

variable {P : a.Parts D s δ} {R R' : Type} [CommRing R] [Algebra (Table X) R] [CommRing R'] [Algebra (Table X) R']

section Origin
variable {o : O} (k : P.Key o) (v : TopSymbol I Name Col Mask T.Leaf ⊕ TopTask I I' Name Col T.Node × Sy → R)

/-- The first factor f of a product in the row of a left component: an own factor times P_ξ. -/
def first (x : I × (Name ⊕ Col × T.Node)) : R :=
  v (.inl (x.1, .inr (.inl (Rows.row x.2)))) * algebraMap _ R ((P.f o x.1).first (k.1 x.1) x.2)

/-- The second factor g = Q_ξ of that product, a table that comes from the key. -/
def second (x : I × (Name ⊕ Col × T.Node)) : Table X := (P.f o x.1).second (k.1 x.1) x.2

/-- The split mask of a task. -/
noncomputable def mask (c : TopTask I I' Name Col T.Node) : R :=
  aeval (fun ν => v (.inr (c, ν))) ((P.M o c).mask (k.2 c))

/-- The first factor of a share. It comes from the split mask of its task, with the cofactor g. -/
noncomputable def fst (x : TopTask I I' Name Col T.Node × J) : R :=
  aeval (Option.elim' (algebraMap _ R (second k x.1.1)) fun ν => v (.inr (x.1, ν))) ((P.M o x.1).fst (k.2 x.1) x.2)

/-- The second factor of a share. -/
def snd (x : TopTask I I' Name Col T.Node × J) : Table X := (P.M o x.1).snd (k.2 x.1) x.2

variable (φ : R →ₐ[Table X] R')

theorem map_first (x) : φ (first k v x) = first k (fun ν => φ (v ν)) x := by
  simp only [first, map_mul φ, AlgHom.commutes]

theorem map_mask (c) : φ (mask k v c) = mask k (fun ν => φ (v ν)) c := comp_aeval_apply _ φ _

theorem map_fst (x) : φ (fst k v x) = fst k (fun ν => φ (v ν)) x :=
  (comp_aeval_apply _ φ _).trans (congrArg (aeval · _) (funext fun | none => φ.commutes _ | some _ => rfl))

variable [Fintype I] [Fintype I'] [Fintype Name] [Fintype Col] [Fintype Mask] (kind : Name ⊕ Col × T.Node → Kd)

/-- The row that hides a left component. -/
def row (i : I) : R := ∑ m, v (.inl (i, .inl m)) + ∑ y, v (.inl (i, .inr (.inl y))) *
  (P.f o i).common (k.1 i) (fun w l => v (.inl (i, .inr (.inr (w, l))))) y

/-- The mask ẑ_o of the left factor, which is the sum of its rows. -/
def pad : R := ∑ i, row k v i

/-- The multiplier m of the right factor in the aggregate `l`: the sum of the first factors f of that kind. -/
noncomputable def mul (l : Kd) : R := ∑ x with kind x.2 = l, first k v x

/-- The mask p in the aggregate `l`: the sum of the split masks of the tasks of that kind. -/
noncomputable def masks (l : Kd) : R := ∑ x : I × _ with kind x.2 = l, ∑ j, mask k v (x, j)

/-- The table γ by which the aggregate `l` is multiplied: the sum of the second factors g of that kind. -/
noncomputable def cof (l : Kd) : Table X := ∑ x with kind x.2 = l, second k x

omit [Fintype I'] in
theorem map_pad : φ (pad k v) = pad k fun ν => φ (v ν) := by
  simp only [pad, row, map_sum φ, map_add φ, map_mul φ, Rows.Keyed.map_common]

omit [Fintype I'] [Fintype Mask] in
theorem map_mul (l) : φ (mul k v kind l) = mul k (fun ν => φ (v ν)) kind l := by
  simp only [mul, map_sum φ, map_first]

omit [Fintype Mask] in
theorem map_masks (l) : φ (masks k v kind l) = masks k (fun ν => φ (v ν)) kind l := by
  simp only [masks, map_sum φ, map_mask]

/-- What is left of a row besides its products f g: its masks, and own factors times the masks ζ of the pads. -/
def free (i : I) : R := ∑ m, v (.inl (i, .inl m)) +
  ∑ w, v (.inl (i, .inr (.inl (.inr w)))) * ∑ l, v (.inl (i, .inr (.inr (w, l))))

omit [Fintype I'] in
/-- The mask of the left factor, expanded into products by equation (20.4). -/
theorem pad_eq : pad k v = ∑ i, free v i + ∑ x, first k v x * algebraMap _ R (second k x) := by
  simp only [pad, row, free, Rows.Keyed.sum_mul_common, Fintype.sum_prod_type (α₁ := I), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm (∑ x, _) (∑ w, _), ← add_assoc]; rfl

end Origin

variable [Fintype O] [Fintype I] [Fintype I'] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Kd]
  (k : ∀ o, P.Key o) (v : O → TopSymbol I Name Col Mask T.Leaf ⊕ TopTask I I' Name Col T.Node × Sy → R)
  (kind : Name ⊕ Col × T.Node → Kd) (x y : O → R)

/-- The aggregates. -/
noncomputable def post : Option Kd → R :=
  Sharing.post x y (fun o => pad (k o) (v o)) (fun o => mul (k o) (v o) kind) fun o => masks (k o) (v o) kind

/-- The post h of one product of one origin: its first factor f times the right factor, under its split masks. -/
noncomputable def hidden (z : O × I × (Name ⊕ Col × T.Node)) : R :=
  first (k z.1) (v z.1) z.2 * y z.1 + ∑ j, mask (k z.1) (v z.1) (z.2, j)

omit [Fintype Kd] in
/-- The aggregate of a kind is the sum of the posts of that kind. -/
theorem post_some (l : Kd) : post k v kind x y (some l) = ∑ z with kind z.2.2 = l, hidden k v y z := by
  simp only [post, Sharing.post, mul, masks, hidden, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [Finset.sum_filter, Fintype.sum_prod_type (α₁ := O)]

/-- The remainder of an origin consists of four sums: the posts of the other left factors times its right factor, what
is left of its own rows times its right factor, the remainders of its split masks, and its second factors g times the
other posts of the same kind. -/
theorem identity [Module F2 R] (o : O) :
    x o * y o + ∑ j, fst (k o) (v o) j * algebraMap _ R (snd (k o) j) + post k v kind x y none * y o +
      ∑ l, post k v kind x y (some l) * algebraMap _ R (cof (k o) kind l) =
    ∑ o' ∈ .erase .univ o, (x o' * y o + pad (k o') (v o') * y o) + ∑ i, free (v o) i * y o +
      ∑ c, (mask (k o) (v o) c * algebraMap _ R (second (k o) c.1) +
        ∑ j, fst (k o) (v o) (c, j) * algebraMap _ R (snd (k o) (c, j))) +
      ∑ z, ∑ z' ∈ .erase {z' | kind z'.2.2 = kind z.2} (o, z), hidden k v y z' * algebraMap _ R (second (k o) z) := by
  -- the shared product `p` and the sum `u` of the products f b g will each occur twice
  have cancel (p q f u m n c : R) : p + n + (q + (p + (f + u))) + (u + m + c) = q + f + (m + n) + c := by
    rw [show p + n + (q + (p + (f + u))) + (u + m + c) = q + f + (m + n) + c + (p + u + (p + u)) by abel,
      ZModModule.add_self, add_zero]
  -- the aggregate of the left factors times the right factor contains both
  have left : post k v kind x y none * y o = ∑ o' ∈ .erase .univ o, (x o' * y o + pad (k o') (v o') * y o) +
      (x o * y o + (∑ i, free (v o) i * y o + ∑ z, first (k o) (v o) z * y o * algebraMap _ R (second (k o) z))) := by
    rw [post, Sharing.post, ← Finset.sum_erase_add _ _ (Finset.mem_univ o), pad_eq (k o)]
    simp only [add_mul, Finset.sum_mul, mul_right_comm _ (y o)]
  -- the other aggregates are multiplied by the second factors g of their kind
  have right : ∑ l, post k v kind x y (some l) * algebraMap _ R (cof (k o) kind l) =
      ∑ z, post k v kind x y (some (kind z.2)) * algebraMap _ R (second (k o) z) := by
    rw [← Finset.sum_fiberwise _ fun z : I × _ => kind z.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cof, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2]
  -- and the post that belongs to g gives f b g again
  have diag (z : I × (Name ⊕ Col × T.Node)) : post k v kind x y (some (kind z.2)) =
      first (k o) (v o) z * y o + ∑ j, mask (k o) (v o) (z, j) +
        ∑ z' ∈ .erase {z' | kind z'.2.2 = kind z.2} (o, z), hidden k v y z' :=
    (post_some ..).trans (Finset.add_sum_erase _ (hidden k v y) (a := (o, z)) (by simp)).symm
  rw [left, right]
  simp only [diag, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
    Fintype.sum_prod_type (α₁ := TopTask I I' Name Col T.Node), Fintype.sum_prod_type (α₂ := I' × F2)]
  exact cancel ..

end Parts

end Pke.IndependentFactors.Top
