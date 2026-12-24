import Vrf.Vole.Gadget.Main
/-! # Pins and broken tables -/
namespace Vrf.Vole.Crt.Witness
open Polynomial Vrf.Math Faest

/-- The bits of a 128-bit word in the opposite order, as GHASH writes elements. -/
def ghash (w : ℕ) : Gf 128 := .ofWord (BitVec.ofNat 128 w).reverse.toNat
/-- The field is that of GCM: test case 2 of its specification, as in rust/src/primitives/field.rs. -/
theorem field_pin : (ghash 0x0388dace60b6a392f328c2b971b2fe78 * ghash 0x66e94bd4ef8a2c3b884cfa59ca342b2e + ghash 128) *
    ghash 0x66e94bd4ef8a2c3b884cfa59ca342b2e = ghash 0xf38cbb1ad69223dcc3457ae5b6b0f885 := by decide +kernel
/-- The places are those of the page, with their numbers of products. -/
theorem places_pin : poly (places 0).modulus = X ^ 5 ∧ poly (places 1).modulus = (X + 1) ^ 5 ∧
    (∀ k, (places k).inf ↔ k = 2) ∧ (places 2).deg = 5 ∧
    (((List.ofFn places).drop 3).take 21).map (·.modulus) = (List.range' 4 124).filter irreducible ∧
    irreducible (places 24).modulus ∧ (places 24).deg = 8 ∧ ∑ k, (places k).deg = 127 ∧
    (List.ofFn places).map (fun P => (P.deg, P.forms.length)) = List.replicate 3 (5, 11) ++ [(2, 3)] ++
      List.replicate 2 (3, 6) ++ List.replicate 3 (4, 9) ++ List.replicate 6 (5, 13) ++ List.replicate 9 (6, 15) ++ [(8, 24)] := by
  refine ⟨poly_two_pow 5, ?_, by decide +kernel⟩
  have : poly 3 = X + 1 := by rw [show 3 = 2 ^ 1 ^^^ 1 from rfl, poly_xor, poly_two_pow, poly_one, pow_one]
  rw [show (places 1).modulus = clmul (clmul (clmul (clmul 3 3) 3) 3) 3 by decide +kernel]
  simp only [poly_clmul, this]; ring
/-- The premise of the general theorem holds at the recommended set. -/
theorem fit : Fit (∑ i, depth 9 112 i) (fun i => depth 9 112 i - 1) (fun _ => True)
    (fun i => poly ((moduli (List.ofFn (depth 9 112))).getD i 0)) places := fit_of_fits (fits_sets (9, 112) (by decide)).1

/-- Two forms do not multiply modulo X² + X + 1, and a form that is listed twice leaves a choice. -/
theorem short_place : ¬ Place.Good ⟨0b111, [1, 2], false⟩ := fun h => by
  obtain ⟨y', e'⟩ := h.span ⟨1, by decide⟩
  have := congrFun e' (⟨0, by decide⟩, ⟨1, by decide⟩)
  rw [Place.target, residue_apply, ← poly_two_pow, ← poly_pmod (by decide), coeff_poly, Place.squares,
    Fintype.linearCombination_apply] at this
  revert this; generalize y' = y'; revert y'; decide +kernel
theorem twice_place : ¬ Place.Good ⟨0b111, [1, 2, 3, 3], false⟩ := fun h => by
  have := h.once (a₁ := Pi.single ⟨2, by decide⟩ 1) (a₂ := Pi.single ⟨3, by decide⟩ 1) (by simp [Place.squares])
  revert this; decide +kernel
/-- With the weights of the products set to zero, tables that leave part of a mask free are not exact. -/
theorem no_products (S : Gadget) (all : ∀ i, S.lead i) (p : S.Pos) (s : S.Spare) : ¬ Gadget.Exact { S with weight := 0 } := fun h => by
  classical
  have c : S.lift (Pi.single ⟨p, all _⟩ 1) ≠ 0 := fun e => by simpa using congrFun (h.inj (e.trans (map_zero _).symm)) ⟨p, all _⟩
  have u : S.lift 0 + S.free (Pi.single s 1) ≠ 0 := fun e => by
    have := h.onto.1 (a₁ := (0, Pi.single s 1)) (a₂ := (0, 0)) (e.trans (by simp [Gadget.mask]))
    simpa using congrFun (congrArg Prod.snd this) s
  refine mul_ne_zero u c ((h.mul 0 _ _).symm.trans ?_)
  have z : ∀ i x, Gadget.cutAt (Gadget.join (S := { S with weight := 0 }) 0 x) i = 0 := fun i x => funext fun t => dif_pos (all i)
  simp only [z, map_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
/-- Two groups with one polynomial do not fix Δ: the check refuses them, and the tables are not exact. -/
theorem same_modulus : ¬ fits ![8, 8] ![283, 283] ∧ ¬ (ofWords ![8, 8] ![283, 283]).Exact := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have z : delta (∑ i, ![8, 8] i) (fun i => ![8, 8] i - 1) (fun _ => True) (fun i => poly (![283, 283] i)) = 0 := by
    rw [delta, solve, LinearMap.leftInverse, dif_neg, LinearMap.comp_zero]
    intro k
    have := LinearMap.ker_eq_bot'.1 k ⟨poly 283, mem_degreeLT.2 (degree_poly_lt (by decide))⟩ (funext fun x => by
      have : (![283, 283] : Fin 2 → ℕ) x.1.1 = 283 := by generalize x.1.1 = i; revert i; decide
      simp [atTrees, residue, this, modByMonic_self (poly_isMonicOfDegree (w := 283) (by decide)).monic])
    exact absurd (poly_injective ((congrArg Subtype.val this).trans poly_zero.symm)) (by decide)
  have := h.inj (a₁ := 0) (a₂ := 1) (by show Gf.ev.toLinearMap (delta _ _ _ _ _) = Gf.ev.toLinearMap (delta _ _ _ _ _); rw [z]; rfl)
  simpa using congrFun this ⟨⟨0, 0⟩, trivial⟩
/-- One more product, whose form is zero. -/
abbrev idle (S : Gadget) : Gadget :=
  { S with E := Option S.E, f := fun e => e.elim 0 S.f, g := fun e => e.elim 0 S.g, weight := fun e => e.elim 0 S.weight,
           finE := inferInstance }
/-- Such tables still multiply, and they are not exact, because a label would be an empty sum. -/
theorem zero_form (S : Gadget) (h : S.Exact) : ¬ (idle S).Exact ∧ ∀ (ρ c : S.Chal) x,
    ∑ p, Gadget.spot c p • S.treeWeight p (Gadget.cutAt (Gadget.join ρ (S.res (Gadget.mask ρ x))) p.1) +
      ∑ e, ((idle S).f e (Gadget.mask ρ x) * Gadget.form (S := idle S) e c) • (idle S).weight e = Gadget.mask ρ x * S.lift c :=
  ⟨fun k => k.used none rfl, fun ρ c x => by rw [Fintype.sum_option, ← h.mul ρ c x]; simp [Gadget.form]; congr⟩
/-- The forms are those of forms.json, with the list for X^5 also at infinity: the sum of their words with the weights 1, 2, …, 312. -/
theorem forms_pin : (((List.ofFn places).flatMap (·.forms)).zipIdx.map fun x => x.1 * (x.2 + 1)).sum = 1998836 := by decide +kernel
instance : Nonempty Place := ⟨places 0⟩
instance : Nonempty Words := ⟨⟨[], 0, [], [], [], []⟩⟩
instance : Nonempty Gadget := ⟨even 9 112⟩
end Vrf.Vole.Crt.Witness
