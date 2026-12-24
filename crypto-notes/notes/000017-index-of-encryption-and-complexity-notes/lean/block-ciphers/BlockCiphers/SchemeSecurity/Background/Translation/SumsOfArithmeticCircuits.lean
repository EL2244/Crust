import BlockCiphers.ShortWitnesses.Summation.EncodingsOfDegreeThree
import Foundations.Bits.MvPolynomial
import Foundations.Bridge.Circuit

/-! Every arithmetic circuit of the library is represented by a circuit of `Notions` whose wire polynomials obey the same
degree bounds. So if sums are easy in the sense of `Notions.SumsEasy`, then the sum over v input bits of a
small arithmetic circuit of low degree has a small circuit (`hasCirc_sum_of_sumsEasy`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open MvPolynomial

variable {ι : Type} {E E' S S' : ℕ}

/-! ## Programs -/

theorem pathSum_eq_univProg [Fintype ι] (a : ℕ → ℕ → Option ι → F2) (x : ι → F2) :
    Notions.pathSum (fun u w => ∑ i, a u w i * i.elim 1 x) S = univProg S (fun w => a w.1 w.2.1 w.2.2) x := by
  refine (congrFun (nodeSum_unique _ (fun v : Fin (S + 1) => Notions.pathSum (fun u w => ∑ i, a u w i * i.elim 1 x) v)
    ?_ fun v hv => ?_) (Fin.last S)).symm
  · simp [Notions.pathSum]
  · rw [Notions.pathSum, ite_eq_right (by simpa using hv)]
    exact Finset.sum_bij (fun u _ => u.castLE v.2.le) (fun u _ => Finset.mem_Iio.2 u.2) (fun _ _ _ _ h => Fin.castLE_injective _ h)
      (fun u hu => ⟨⟨u, Fin.lt_def.1 (Finset.mem_Iio.1 hu)⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl

theorem hasProg_of_hasProgram [Fintype ι] {f : (ι → F2) → F2} (h : Notions.HasProgram f S) : HasProg f S :=
  let ⟨a, e⟩ := h
  hasProg_iff_univ_fun.2 ⟨_, _root_.funext fun x => (e x).trans (pathSum_eq_univProg a x)⟩

theorem hasProgram_of_hasProg [Fintype ι] {f : (ι → F2) → F2} (h : HasProg f S) : Notions.HasProgram f S := by
  obtain ⟨a, rfl⟩ := hasProg_iff_univ_fun.1 h
  refine ⟨fun u w i => if h : u < S + 1 ∧ w < S + 1 then a (⟨u, h.1⟩, ⟨w, h.2⟩, i) else 0, fun x => ?_⟩
  simp only [pathSum_eq_univProg, Fin.is_lt, and_self, dite_true]

/-! ## Encodings -/

theorem hasEncoding_iff [Finite ι] {f : (ι → F2) → F2} : Notions.HasEncoding f E ↔ HasEnc f E := by
  have pr_eq {r o : ℕ} (X : (Fin r → F2) → Fin o → F2) (y : Fin o → F2) :
      (Notions.prob fun ρ => ∀ j, X ρ j = y j : ℝ) = (law X).pr (· = y) := by
    simp only [prob_eq, pr_law, _root_.funext_iff]
  constructor
  · rintro ⟨r, hr, o, ho, Ψ, dec, deg, circ, correct, hide⟩
    refine ⟨r, hr, o, ho, fun p j => eval (Sum.elim p.1 p.2) (Ψ j), fun y => dec y (), fun j => ?_,
      hasCircuit_unit_iff.1 circ, fun p => correct p.1 p.2,
      fun x x' e => Law.ext_pr fun y => ?_⟩
    · exact (degLE_iff_mvPolynomial.2 ⟨Ψ j, deg j, fun _ => rfl⟩).comp_affine
        (IsProj.id.fst.sumElim IsProj.id.snd).isAffine
    · rw [← pr_eq, ← pr_eq, hide x x' y e]
  · rintro ⟨r, hr, o, ho, Ψ, dec, deg, circ, correct, hide⟩
    choose p hp e using fun j => degLE_iff_mvPolynomial.1
      ((deg j).comp_affine (f := fun z : ι ⊕ Fin r → F2 => (fun i => z (.inl i), fun i => z (.inr i))) (by fun_prop))
    have e' x ρ j : eval (Sum.elim x ρ) (p j) = Ψ (x, ρ) j := (e j _).symm
    refine ⟨r, hr, o, ho, p, fun y _ => dec y, hp,
      hasCircuit_unit_iff.2 circ, fun x ρ => ?_, fun x x' y h => ?_⟩
    · simpa only [e'] using correct (x, ρ)
    · simp only [e']
      rw [← Rat.cast_inj (α := ℝ), pr_eq, pr_eq, hide x x' h]

/-- The encodings that occur in the hypothesis of `Notions.SumStatement`. -/
theorem hasEnc_add_of_hasEncoding {l : ℕ} {g : Key l → F2}
    (h : Notions.HasEncoding (fun z : Option (Fin l) → F2 => z none + g fun j => z (some j)) E) :
    HasEnc (fun p : F2 × Key l => p.1 + g p.2) E := by
  refine (hasEncoding_iff.1 h).comp_affine (g := fun (p : F2 × Key l) o => o.elim p.1 p.2) (IsAffine.pi fun o => ?_)
  cases o with
  | none => exact IsAffine.id.fst
  | some j => exact (IsAffine.apply j).comp IsAffine.id.snd

theorem hasEncoding_add_of_hasProg [Finite ι] {g : (ι → F2) → F2} (h : HasProg g S) :
    Notions.HasEncoding (fun z : Option ι → F2 => z none + g fun j => z (some j)) ((S + 4) ^ 5) :=
  hasEncoding_iff.2 (((IsAffine.apply none).hasProg.add (h.comp_affine (by fun_prop))).mono
    (T := S + 2) (by omega)).hasEnc

/-! ## Arithmetic circuits -/

/-- The polynomial carried by a wire. -/
noncomputable abbrev wirePoly {s : ℕ} (c : Notions.Circuit ι s) (w : Notions.Wire ι s) : MvPolynomial ι F2 :=
  w.elim X (Sum.elim C c.polys)

section Gate
variable {s : ℕ} (c : Notions.Circuit ι s) (a b : Notions.Wire ι s)

private theorem two_eq_zero : (2 : MvPolynomial ι F2) = 0 := (map_ofNat C 2).symm.trans (map_zero C)

theorem polys_gate_add : (c.gate (· + ·) a b).polys (Fin.last s) = wirePoly c a + wirePoly c b := by
  simp only [Notions.Circuit.polys, Fin.snoc_last, F2.sum_univ, CharTwo.add_self_eq_zero, zero_add, add_zero,
    map_zero, map_one]
  linear_combination wirePoly c a * wirePoly c b * two_eq_zero

theorem polys_gate_mul : (c.gate (· * ·) a b).polys (Fin.last s) = wirePoly c a * wirePoly c b := by
  simp only [Notions.Circuit.polys, Fin.snoc_last, F2.sum_univ, CharTwo.add_self_eq_zero, add_zero, zero_add,
    mul_zero, zero_mul, one_mul, map_zero, map_one]

end Gate

/-- Each function in `T` is given by the polynomial on some wire of `c`, whose degree obeys the attached bound. -/
private def Represents {s : ℕ} (c : Notions.Circuit ι s) (T : Set (DegWire (ι → F2))) : Prop :=
  ∀ u ∈ T, ∃ w, (wirePoly c w).totalDegree ≤ u.2 ∧ ∀ x, u.1 x = eval x (wirePoly c w)

private theorem Represents.gate {s : ℕ} {c : Notions.Circuit ι s} {T : Set (DegWire (ι → F2))}
    (h : Represents c T) {op : F2 → F2 → F2} {a b : Notions.Wire ι s} {p : MvPolynomial ι F2}
    (hp : (c.gate op a b).polys (Fin.last s) = p) {u : DegWire (ι → F2)} (deg : p.totalDegree ≤ u.2)
    (val : ∀ x, u.1 x = eval x p) : Represents (c.gate op a b) (insert u T) := by
  subst hp
  rintro u (rfl | hu)
  · exact ⟨.inr (.inr (Fin.last s)), deg, val⟩
  · obtain ⟨i | c | g, hw⟩ := h u hu
    · exact ⟨.inl i, hw⟩
    · exact ⟨.inr (.inl c), hw⟩
    · exact ⟨.inr (.inr g.castSucc), by simpa [wirePoly, Notions.Circuit.polys] using hw⟩

/-- For an arithmetic circuit of the working model there is a circuit of `Notions` whose wire polynomials give
all its wires. -/
private theorem exists_represents [Finite ι] {s : ℕ} {T : Set (DegWire (ι → F2))}
    (h : Arith (arithInputs (ι → F2)) s T) : ∃ c : Notions.Circuit ι s, Represents c T := by
  induction h with
  | start =>
    refine ⟨.nil, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨.inl i.1, by simp [wirePoly, bit]⟩
    · exact ⟨.inr (.inl c), by simp [wirePoly]⟩
  | add _ ha hb ih =>
    obtain ⟨c, h⟩ := ih
    obtain ⟨wa, da, ea⟩ := h _ ha
    obtain ⟨wb, db, eb⟩ := h _ hb
    exact ⟨c.gate (· + ·) wa wb, h.gate (polys_gate_add ..) ((totalDegree_add _ _).trans (max_le_max da db))
      fun x => by simp [ea, eb]⟩
  | mul _ ha hb ih =>
    obtain ⟨c, h⟩ := ih
    obtain ⟨wa, da, ea⟩ := h _ ha
    obtain ⟨wb, db, eb⟩ := h _ hb
    exact ⟨c.gate (· * ·) wa wb, h.gate (polys_gate_mul ..) ((totalDegree_mul _ _).trans (add_le_add da db))
      fun x => by simp [ea, eb]⟩

/-- Circuits for sums of functions that have arithmetic circuits in the working model. -/
theorem hasCirc_sum_of_sumsEasy {k v D T : ℕ} {small : ℕ → Prop} (easy : Notions.SumsEasy v D small S)
    {f : (Fin k → F2) × (Fin v → F2) → F2} (hf : HasArith f T D) (hsmall : ∀ T' ≤ k + T + 1, small T') :
    HasCirc (fun y => ∑ ι, f (y, ι)) S := by
  obtain ⟨s, hs, U, hU, hf⟩ :=
    hf.comp_proj (f := fun z : Fin k ⊕ Fin v → F2 => (fun i => z (.inl i), fun i => z (.inr i))) (by fun_prop)
  obtain ⟨c, hc⟩ := exists_represents hU
  obtain ⟨e, he, hf⟩ := hf ()
  obtain ⟨w, deg, val⟩ := hc _ hf
  -- an additional gate duplicates the output wire
  have out : (c.gate (· + ·) w (.inr (.inl 0))).polys (Fin.last s) = wirePoly c w := by simp [polys_gate_add]
  have := easy k (s + 1) _ (Fin.last s) (hsmall _ (by omega)) (out ▸ deg.trans he)
  exact (hasCircuit_unit_iff.1 this).congr fun y => Finset.sum_congr rfl fun ι _ => out ▸ val (Sum.elim y ι)

/-! ## Monotonicity -/

theorem hasEncoding_mono [Finite ι] {f : (ι → F2) → F2} (h : Notions.HasEncoding f E) (le : E ≤ E') :
    Notions.HasEncoding f E' := hasEncoding_iff.2 ((hasEncoding_iff.1 h).mono le)

theorem sumsEasy_mono {v D D' : ℕ} {small small' : ℕ → Prop} (h : Notions.SumsEasy v D small S) (hD : D' ≤ D)
    (hs : ∀ x, small' x → small x) (le : S ≤ S') : Notions.SumsEasy v D' small' S' :=
  fun k s c o hk deg => hasCircuit_mono (h k s c o (hs _ hk) (deg.trans hD)) le

end Pke.Kdm
