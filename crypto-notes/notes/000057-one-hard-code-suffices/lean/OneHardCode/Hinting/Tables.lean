import OneHardCode.Hinting.Schemes

/-! # Tables

Three small tools for the second half of the construction: looking up an entry, tables of affine functions, and a cipher whose
ciphertext is the table of a polynomial in the key. This cipher takes the place of the paper's short headers. Its ciphertexts are
exponentially long, but a small circuit computes them, because XOR gates are free. -/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 Ω A V W : Type} [Fintype 𝒦] [AddCommGroup A] [Module F2 A] [Finite A] [AddCommGroup V] [Module F2 V]
  [AddCommGroup W] {n d : ℕ} {ε : ℝ}

omit [Module F2 V] in
/-- Post-processing with coins, where the map has to be affine only for the coins that occur. -/
theorem near_process {μ ν : Law V} (h : μ ∼[ε] ν) (coins : Law Ω) (f : V → Ω → W)
    (hf : ∀ ω ∈ coins.support, Affine fun x => f x ω) :
    (μ.bind fun x => coins.map (f x)) ∼[ε] ν.bind fun x => coins.map (f x) :=
  (Near.bind coins fun ω mem => h.map _ (hf ω mem)).congr (Law.bind_comm _ _ _) (Law.bind_comm _ _ _)

theorem card_eq_two_pow_dim (A : Type) [AddCommGroup A] [Module F2 A] [Fintype A] : card A = 2 ^ dim A := by
  rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, dim]

theorem dim_le_card (A : Type) [AddCommGroup A] [Module F2 A] [Fintype A] : dim A ≤ card A :=
  Nat.lt_two_pow_self.le.trans_eq (card_eq_two_pow_dim A).symm

omit [Finite A] in
/-- A linear map has a linear right inverse on its image. -/
theorem exists_section (φ : A →+ V) : ∃ lift : V →+ A, ∀ a, φ (lift (φ a)) = φ a := by
  obtain ⟨s, hs⟩ := (F2.linearMap φ).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, hg⟩ := s.exists_extend
  exact ⟨g.toAddMonoidHom, fun a => (congrArg φ (LinearMap.congr_fun hg ⟨φ a, a, rfl⟩)).trans
    (congrArg Subtype.val (LinearMap.congr_fun hs ⟨φ a, a, rfl⟩))⟩

/-- A space fits into any space that has at least as many bits. -/
theorem exists_retraction [Finite V] (le : dim A ≤ dim V) : ∃ (embed : A →+ V) (back : V →+ A), ∀ a, back (embed a) = a := by
  obtain ⟨embed, injective⟩ := finrank_le_iff_exists_linearMap.1 le
  obtain ⟨back, inverse⟩ := embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
  exact ⟨embed, back, LinearMap.congr_fun inverse⟩

/-- Any function on a small space has a small circuit. -/
theorem ands_table [Fintype A] (f : A → V) (small : card A ≤ n) : Ands f (n * n) := by
  classical
  refine ((Ands.sum Finset.univ fun a : A => (Ands.prod Finset.univ fun i =>
    .affine fun x : A => coords A x i + coords A a i + 1).post fun b => b • f a).congr fun x => ?_).mono ?_
  · simp [F2.prod_add_add_one (coords A x)]
  · simpa using Nat.mul_le_mul small ((dim_le_card A).trans small)

theorem ands_codeword {ι : Type} [Fintype ι] [Finite V] :
    Ands (fun p : (ι → V) × (ι → F2) => codeword p.1 p.2) (dim (ι → V) * card ι) :=
  (Ands.biaffine (codeword (K := ι) (V := V))).mono (by simp)

/-- Looking up an entry of a table that is itself an input. -/
theorem ands_lookup [Fintype A] [Finite V] (small : card A ≤ n) :
    Ands (fun p : (A → V) × A => p.1 p.2) (n * n * (dim V + 1)) := by
  classical
  refine (((Ands.affine fun p : (A → V) × A => p.1).map₂
    ((ands_table (fun x a : A => if x = a then (1 : F2) else 0) small).pre fun p => p.2) codeword).congr
    fun p => by simp [codeword_def]).mono ?_
  simp only [dim_fun, dim_F2]
  linarith [Nat.mul_le_mul_right (dim V) (Nat.mul_le_mul small small)]

/-! ## Tables of affine functions -/

/-- The coefficients of an affine function. -/
abbrev AffineTable (A V : Type) [AddCommGroup A] [Module F2 A] : Type := V × (Fin (dim A) → V)

/-- The value of that function. -/
def valueAt (t : AffineTable A V) (x : A) : V := t.1 + codeword t.2 (coords A x)

theorem valueAt_add (t t' : AffineTable A V) (x : A) : valueAt (t + t') x = valueAt t x + valueAt t' x := by
  simp only [valueAt, Prod.fst_add, Prod.snd_add, codeword_add_left, add_add_add_comm]

@[simp] theorem valueAt_const (v : V) (x : A) : valueAt (v, 0) x = v := by simp [valueAt]

theorem affine_valueAt (t : AffineTable A V) : Affine fun x => valueAt t x := by unfold valueAt; affine

theorem exists_table {g : A → V} (h : Affine g) : ∃ t : AffineTable A V, ∀ x, valueAt t x = g x :=
  ⟨(g 0, _), fun x => (h.expand x).symm⟩

/-- An affine function can have any value at one point and vanish at another. -/
theorem exists_table_at (x y : A) (v : V) [Decidable (x = y)] :
    ∃ t : AffineTable A V, valueAt t x = v ∧ valueAt t y = if x = y then v else 0 := by
  split_ifs with same
  · exact ⟨(v, 0), by simp⟩
  obtain ⟨i, differ⟩ := Function.ne_iff.1 ((coords A).injective.ne same)
  obtain ⟨t, eq⟩ := exists_table (g := fun z => (coords A z i + coords A y i) • v) (by affine)
  exact ⟨t, by rw [eq, F2.add_eq_one_iff.2 differ, one_smul], by rw [eq, F2.module_add_self, zero_smul]⟩

/-- Without any labels, the box reveals nothing. Compare with a function that vanishes at a second point. -/
theorem Garbling.box_hides {Labels B : Type} [AddCommGroup Labels] [AddCommGroup B] [Module F2 B] [Nontrivial A]
    (G : Garbling A V Labels B n ε) : ∃ dummy : Law B, ∀ f, Affine f → (G.garble f).map Prod.snd ∼[ε + ε + ε] dummy := by
  classical
  obtain ⟨x, y, ne⟩ := exists_pair_ne A
  refine ⟨(G.blank y).map fun g => g.2 + G.insert 0, fun f hf => ?_⟩
  obtain ⟨t, here, there⟩ := exists_table_at x y (f x)
  have second := (G.hides _ (affine_valueAt t) x).map fun p => p.2
  have third := (G.hides _ (affine_valueAt t) y).map fun p => p.2
  rw [here] at second
  rw [there, ite_eq_right ne] at third
  exact (((G.hides f hf x).map fun p => p.2).trans second.symm).trans third

/-! ## A cipher of low degree -/

/-- A polynomial of low degree is a linear function of its values at a few points. -/
theorem ands_poly_table {F : W × (𝒦 → F2) → V} (ands : Ands F n) (poly : ∀ t, Poly d fun ζ => F (t, ζ)) :
    Ands (fun t ζ => F (t, ζ)) ((card 𝒦 + 1) ^ d * n) := by
  classical
  obtain ⟨basis, point, injective, spans, independent⟩ := exists_linearIndependent' F2 (monomials (G := 𝒦) d)
  have := Fintype.ofInjective point injective
  choose weight hweight using fun ζ => (Submodule.mem_span_range_iff_exists_fun F2).1 (spans.ge (self_mem_code _ ζ))
  refine (((Ands.pi (f := fun t (b : basis) => F (t, point b)) fun b => ands.pre fun t => (t, point b)).post
    fun values ζ => codeword values (weight ζ)).congr fun t => funext fun ζ => ?_).mono (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨a, eq⟩ := (poly t).exists_coefficients
    simp only [eq]
    rw [← hweight ζ, codeword_sum]
    exact Finset.sum_congr rfl fun _ _ => codeword_smul ..
  · simpa [Module.finrank_pi] using independent.fintype_card_le_finrank

/-- A cipher whose ciphertext is a polynomial of degree `d`. The message is its value at the key. -/
structure PolyCipher (𝒦 V : Type) [Fintype 𝒦] [AddCommGroup V] [Module F2 V] (d : ℕ) (ε : ℝ) where
  pad : (𝒦 → F2) → Law ((𝒦 → F2) → V)
  poly : ∀ ζ, ∀ p ∈ (pad ζ).support, Poly d p ∧ p ζ = 0
  hides : ∀ m, ((unif _).bind fun ζ => (pad ζ).map fun p ζ' => p ζ' + m) ∼[ε] (unif _).bind pad

/-- A generator of low degree gives such a cipher: tabulate the decryptions of a ciphertext under all keys. -/
theorem Generator.polyCipher [Finite V] {leaves : ℕ} (G : Generator 𝒦 (Fin (dim V)) n leaves d ε) :
    Nonempty (PolyCipher 𝒦 V d ((((card 𝒦 + 1) ^ d * (n + (card 𝒦 + dim V)) : ℕ) + 1) * (ε + ε))) := by
  obtain ⟨T, C, poly, adds⟩ := G.cipher
  refine ⟨fun ζ => C.enc.map fun e ζ' => C.dec (e (ζ, 0), ζ'), fun ζ => always_map fun e he => ⟨poly _, C.correct e he ζ 0⟩,
    fun m => (((C.hides m).trans (C.hides 0).symm).map_ands (ands_poly_table C.ands poly)).congr ?_ rfl⟩
  flatten
  exact (unif _).bind_congr fun ζ => C.enc.map_congr_support fun e he => funext fun ζ' => adds e he ζ ζ' m

end OneHardCode.Hinting
