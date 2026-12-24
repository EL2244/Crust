import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation
import ThreeXors.Background.RandomizedEncodings.EntriesOfTriangularEncoding
import ThreeXors.Background.RandomizedEncodings.TriangularEncoding
import Foundations.Circuit.Degree

/-! Perfect randomized encodings of degree three (`HasEnc`) are preserved by affine substitutions, and fixing their
coins gives a circuit for the encoded bit. A branching program of size S has such an encoding of size (S+2)^5
(`HasProg.hasEnc`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

variable {α β : Type} [Bits α] [Bits β] {E E' S : ℕ}

theorem HasEnc.mono {f : α → F2} (h : HasEnc f E) (le : E ≤ E') : HasEnc f E' :=
  let ⟨r, hr, o, ho, Ψ, dec, deg, circ, h⟩ := h
  ⟨r, hr.trans le, o, ho.trans le, Ψ, dec, deg, circ.mono le, h⟩

theorem HasEnc.comp_affine {f : β → F2} {g : α → β} (h : HasEnc f E) (hg : IsAffine g) :
    HasEnc (fun x => f (g x)) E :=
  let ⟨r, hr, o, ho, Ψ, dec, deg, circ, correct, hide⟩ := h
  ⟨r, hr, o, ho, fun p => Ψ (g p.1, p.2), dec, fun j => (deg j).comp_affine (by fun_prop), circ,
    fun p => correct (g p.1, p.2), fun x x' => hide (g x) (g x')⟩

theorem HasEnc.one_le {f : α → F2} (h : HasEnc f E) {x y : α} (ne : f x ≠ f y) : 1 ≤ E := by
  obtain ⟨r, -, o, ho, Ψ, dec, -, -, right, -⟩ := h
  refine Nat.pos_of_ne_zero fun e => ne ?_
  obtain rfl : o = 0 := by omega
  rw [← right (x, 0), ← right (y, 0), Subsingleton.elim (Ψ (x, 0)) (Ψ (y, 0))]

theorem Gen.one_le {lam s : ℕ} {ε : ℝ} {G : Key lam → Fin (lam ^ 4) → F2} (h : Gen lam s ε E G) : 1 ≤ E :=
  (h.enc ⟨0, by have := h.large; positivity⟩).one_le (x := (0, 0)) (y := (1, 0)) (by simp)

/-- Fixing the coins turns an encoding of a bit into a circuit for it. -/
theorem HasEnc.hasCirc {f : α → F2} (h : HasEnc f E) : HasCirc f (E + E * (5 * (len α + 1) ^ 3)) := by
  obtain ⟨r, -, o, ho, Ψ, dec, deg, circ, right, -⟩ := h
  have enc : HasCirc (fun x => Ψ (x, 0)) _ :=
    .pi_const fun j => ((deg j).comp_affine (f := fun x => (x, 0)) (by fun_prop)).hasCirc
  refine ((circ.comp enc).congr fun x => (right (x, 0)).symm).mono ?_
  rw [Fintype.card_fin, mul_comm _ (3 + 2)]
  gcongr

/-- Arbitrary finite types can serve as index sets for the coins and the outputs. -/
private theorem hasEnc_of_card {R O : Type} [Fintype R] [Fintype O] {f : α → F2} (Ψ : α × (R → F2) → O → F2)
    (dec : (O → F2) → F2) (hR : Fintype.card R ≤ E) (hO : Fintype.card O ≤ E) (deg : ∀ j, DegLE (fun p => Ψ p j) 3)
    (circ : HasCirc dec E) (correct : ∀ p, dec (Ψ p) = f p.1)
    (hide : ∀ x x', f x = f x' → (law fun ρ => Ψ (x, ρ)) = law fun ρ => Ψ (x', ρ)) : HasEnc f E := by
  let eR := Fintype.equivFin R
  let eO := Fintype.equivFin O
  have coins x : (law fun ρ : Fin _ → F2 => Ψ (x, fun i => ρ (eR i))) = law fun ρ => Ψ (x, ρ) :=
    law_comp (law_restrict eR.injective) fun ρ => Ψ (x, ρ)
  refine ⟨_, hR, _, hO, fun p j => Ψ (p.1, fun i => p.2 (eR i)) (eO.symm j), fun y => dec fun o => y (eO o),
    fun j => (deg _).comp_affine (by fun_prop), circ.comp_proj (by fun_prop), fun p => by simp [correct],
    fun x x' e => law_comp_congr ((coins x).trans ((hide x x' e).trans (coins x').symm)) fun y j => y (eO.symm j)⟩

/-- Programs have encodings (Ishai and Kushilevitz). -/
theorem _root_.Pke.HasProg.hasEnc {f : α → F2} (h : HasProg f S) : HasEnc f ((S + 2) ^ 5) := by
  obtain ⟨body, corner, dec, hbody, hcorner, hdec, bij, correct⟩ := h.exists_encoding Alg.triStatement
  have size : (S + 1) ^ 2 * ((S + 1) * (S + 1) + 3) + 1 ≤ (S + 2) ^ 5 := by
    ring_nf
    omega
  have hide x : (law fun g (o : Option (Pair S)) => o.elim (corner x g) (body x g)) =
      law fun (y : Pair S → F2) (o : Option (Pair S)) => o.elim (f x - dec y) y := by
    simpa only [← fun g => eq_sub_of_add_eq' (correct x g)] using
      law_comp (law_bijective (bij x)) fun y (o : Option (Pair S)) => o.elim (f x - dec y) y
  refine hasEnc_of_card (fun p (o : Option (Pair S)) => o.elim (corner p.1 p.2) (body p.1 p.2))
    (fun y => dec (fun p => y (some p)) + y none) ?_ ?_ (fun o => ?_) ?_ (fun p => correct p.1 p.2)
    fun x x' e => by rw [hide, hide, e]
  · rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · cases o
    exacts [hcorner, hbody _]
  · exact ((hdec.hasCirc.comp_proj (by fun_prop)).add ((IsProj.apply none).hasCirc (s := 0))).mono (by simpa using size)

end Pke.Kdm
