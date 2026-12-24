import Reproof.RecursiveSize
/-! Parameters at which the circuit holds two of its own verifiers: t = 281, N = 16 λ. -/
open Finset Classical Polynomial Module
set_option synthInstance.maxSize 4096
noncomputable section
namespace Reproofs
variable {F : Type} [Field F]

/-- at most c products for each input or output element -/
def Prog.Within {U Y : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
    (p : Prog F U Y) (c : ℕ) : Prop := p.k ≤ c * (finrank F U + finrank F Y)

structure Par.Large (P : Par F) : Prop where
  I : P.I.card = 2 ^ 20
  L : P.L.card = 16 * 2 ^ 20
  κ : P.κ = 2 ^ 18
  t : P.t = 281
  σ : P.σ = 2
  e : P.e = 4 ∧ P.e' = 4
  vars : P.nr = 39 ∧ P.nb = 20 ∧ P.nl = 20
  app : P.nx ≤ 2 ^ 10 ∧ P.nw ≤ 2 ^ 20 ∧ P.na ≤ 2 ^ 20
  r : P.r ≤ 2 ^ 10

/-- each hash has at most c products for each element it reads or writes; Φ has at most 2^30 -/
def Hashes.Budget {P : Par F} (H : Hashes P) (c : ℕ) : Prop :=
  H.leaf.Within c ∧ H.first.Within c ∧ H.query.Within c ∧ H.pad.Within c ∧ H.seed.Within c ∧
    (∀ i ≤ P.n, (H.G i).Within c) ∧ H.app.k ≤ 2 ^ 30

/-- Φ: a fresh statement f w if slot 0 is unused, else the statement in slot 0, plus that in slot 1 -/
def Hashes.Adds {P : Par F} (H : Hashes P) (f : (Fin P.nw → F) → P.X) : Prop :=
  ∀ x ch w, H.app.eval (x, ch, w) = 0 ↔
    x = (1 - (ch 0).1) • f w + (ch 0).1 • (ch 0).2 + (ch 1).1 • (ch 1).2

theorem Hashes.large_fits {P : Par F} (H : Hashes P) (h : P.Large) (b : H.Budget 75) : H.Fits := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨h6, h7⟩, ⟨h8, h9, h10⟩, ⟨_, _, _⟩, _⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  have g : ∑ i ∈ range (P.n + 1), (H.G i).k ≤ (P.n + 1) * (75 * (P.r + 2 * P.n + 1)) := by
    refine (sum_le_card_nsmul _ _ _ fun i hi => (b6 i (by simpa [Nat.lt_succ_iff] using hi))).trans ?_
    simp [finrank_pi_fintype, mul_comm]
  simp only [Prog.Within, finrank_prod, finrank_pi_fintype, finrank_self, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, smul_eq_mul] at b1 b2 b3 b4 b5
  simp only [Fits, gates, childCost, accCost, Par.allWires, Par.inWires, Par.assertions]
  generalize H.leaf.k = a1, H.first.k = a2, H.query.k = a3, H.pad.k = a4, H.seed.k = a5,
    H.app.k = a7, ∑ i ∈ range (P.n + 1), (H.G i).k = a6 at *
  simp only [Par.n, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at *
  omega

/-- a power map sends any hash output to an N-th root of unity -/
theorem root_program [Fintype F] {U : Type} [AddCommGroup U] [Module F U] {t N m b : ℕ}
    (hN : Fintype.card F - 1 = N * m) (hb : Fintype.card F ≤ 2 ^ b) (g : Prog F U (Fin t → F)) :
    ∃ q : Prog F U (Fin t → F), q.k ≤ g.k + t * (4 * b) ∧ ∀ u j, q.eval u j ^ N = 1 ∧
      (g.eval u j ≠ 0 → q.eval u j = g.eval u j ^ m) := by
  have c := Fintype.one_lt_card (α := F)
  have N0 : 0 < N ∧ 0 < m := CanonicallyOrderedAdd.mul_pos.mp (by omega)
  have := Nat.le_mul_of_pos_left m N0.1
  obtain ⟨q, h1, h2⟩ := (Comp.pi (f := fun (v : Fin t → F) j => _) fun j =>
    (((Comp.pow b m (by omega)).sub (Comp.pow b (Fintype.card F - 1) (by omega))).post
      (g := fun v => v.2 + 1) (by fun_prop)).on (f := fun v : Fin t → F => v j) (by fun_prop)).comp
    (Comp.prog g)
  refine ⟨q, h1.trans (by simp; ring_nf; rfl), fun u j => ?_⟩
  rw [h2]
  by_cases e : g.eval u j = 0
  · simp [e, N0.2.ne', show Fintype.card F - 1 ≠ 0 by omega]
  · simp [FiniteField.pow_card_sub_one_eq_one _ e, ← pow_mul, mul_comm m, ← hN]

def bigPrime : ℕ := 3 * 2 ^ 201 + 1
instance : Fact bigPrime.Prime := ⟨by
  refine lucas_primality _ 5 ?_ fun q hq hd => ?_
  · unfold bigPrime; norm_num; reduce_mod_char
  · have : q = 3 ∨ q = 2 := by
      rcases (hq.dvd_mul (m := 3) (n := 2 ^ 201)).mp hd with a | a
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp a)
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow a))
    rcases this with rfl | rfl <;> (unfold bigPrime; norm_num; reduce_mod_char; decide)⟩

theorem large_exists [Fintype F] (hF : Function.Surjective (Nat.cast : ℕ → F)) {m : ℕ}
    (c : Fintype.card F = 2 ^ 24 * m + 1) (hm : 2 ≤ m) (nx nw : ℕ) (hx : nx ≤ 2 ^ 10)
    (hw : nw ≤ 2 ^ 20) : ∃ P : Par F,
    P.OK ∧ P.Large ∧ P.nx = nx ∧ P.nw = nw ∧ P.na = nx ∧ P.r = 4 ∧
      ∀ ζ, ζ ∈ P.L ↔ ζ ^ 2 ^ 24 = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, c, Nat.add_sub_cancel] at hg
  have w := ((hg ▸ IsPrimitiveRoot.orderOf g).pow (by omega) (a := m) (b := 2 ^ 24)
    (mul_comm _ _)).map_of_injective (f := Units.coeHom _) Units.val_injective
  have cL := w.card_nthRootsFinset
  obtain ⟨I, hI, cI⟩ := exists_subset_card_eq (s := (nthRootsFinset (2 ^ 24) (1 : F))ᶜ)
    (n := 2 ^ 20) (by rw [card_compl, cL, c]; omega)
  refine ⟨⟨I, nthRootsFinset (2 ^ 24) 1, 2 ^ 18, 281, 2, 4, 4, nx, nw, nx, 4, 39, 20, 20⟩,
    ⟨hF, card_pos.mp (by rw [cI]; norm_num),
      disjoint_left.mpr fun a ha => mem_compl.mp (hI ha), by norm_num, by norm_num, cI.le⟩,
    ⟨cI, cL.trans (by norm_num), rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      ⟨hx, hw, hx.trans (by norm_num)⟩, by norm_num⟩,
    rfl, rfl, rfl, rfl, fun ζ => mem_nthRootsFinset (by norm_num) 1⟩

theorem adds_program (P : Par F) (h : P.na = P.nx) (f : Prog F (Fin P.nw → F) P.X) :
    ∃ a : Prog F P.AppIn (Fin P.na → F), a.k ≤ f.k + 3 * P.nx ∧ ∀ x ch w, a.eval (x, ch, w) = 0 ↔
      x = (1 - (ch 0).1) • f.eval w + (ch 0).1 • (ch 0).2 + (ch 1).1 • (ch 1).2 := by
  obtain ⟨a, h1, h2⟩ := (((Comp.smul' (f := fun u : P.AppIn => 1 - (u.2.1 0).1) (by fun_prop)
    ((Comp.prog f).on (f := fun u : P.AppIn => u.2.2) (by fun_prop))).add
    (Comp.smul (f := fun u => (u.2.1 0).1) (g := fun u => (u.2.1 0).2) (by fun_prop) (by fun_prop))).add
    (Comp.smul (f := fun u => (u.2.1 1).1) (g := fun u => (u.2.1 1).2) (by fun_prop) (by fun_prop))).post
    (g := fun (v : P.AppIn × P.X) (i : Fin P.na) => v.1.1 (i.cast h) - v.2 (i.cast h)) (by fun_prop)
  refine ⟨a, h1.trans (by simp; omega), fun x ch w => ?_⟩
  rw [h2]
  simp only [funext_iff, Pi.zero_apply, sub_eq_zero]
  exact ⟨fun e i => e (i.cast h.symm), fun e i => e _⟩
end Reproofs
