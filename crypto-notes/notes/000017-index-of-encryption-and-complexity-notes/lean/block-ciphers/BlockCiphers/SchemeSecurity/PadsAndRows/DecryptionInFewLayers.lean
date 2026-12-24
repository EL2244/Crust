import BlockCiphers.SchemeSecurity.PadsAndRows.MasksUnderLabelPairs
import BlockCiphers.SchemeSecurity.PadsAndRows.RepeatedSquaringCircuit
import BlockCiphers.SchemeSecurity.PadsAndRows.TableEncryptionStatements
import Foundations.Math.Sizes

/-! If a pseudorandom function is a sum of short products, then tables can be encrypted under pairs of labels and
decrypted in few layers (`carryLevelsStatement`). The tables are values of the function under fresh keys, and for
each key all possible values of the factors are encrypted under the labels. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

variable {X V Car K A : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Car] [Finite K] [Nonempty K] [Finite A]

/-- Alongside anything that depends only on the keys for the values of `c`, the tables under the keys for the
other values of the two bits can be replaced by uniform tables. -/
private theorem tables_indist {β : Type} [Bits β] {G : K → A → F2} {s s' : ℕ} {ε : ℝ} (secure : Pseudorandom s ε G)
    (hs : s' ≤ s) (win : Car → Finset X) (pair : Car → V × V) {ad : Car → (X → F2) → A}
    (inj : Function.Injective fun p : Car × _ => ad p.1 p.2) (c : V → F2) (Φ : (V × V → K) → β) :
    (law fun κ : (V × V) × F2 × F2 → K => (Φ fun p => κ (p, c p.1, c p.2),
      fun i b x => G (κ (pair i, b)) (ad i (zeroOn (win i) x)))) ≈[s', Fintype.card ((V × V) × F2 × F2) * ε]
      law fun q : (V × V → K) × (∀ i, F2 × F2 → Bl (win i)) => (Φ q.1,
        plantPair pair c (fun i x => G (q.1 (pair i)) (ad i (zeroOn (win i) x))) fun i b => q.2 i b) := by
  have := replace_on (s' := s') (t := 0) (fun _ : (V × V) × F2 × F2 => secure) (T := fun _ => False)
    (T' := fun j => j.2 ≠ (c j.1.1, c j.1.2)) (fun _ => False.elim)
    (Φ := fun κ T => (Φ fun p => κ (p, c p.1, c p.2), fun i b x => T (pair i, b) (ad i (zeroOn (win i) x))))
    (fun _ => IsProj.localCirc (by fun_prop))
    (fun k k' h => by simp only [fun p : V × V => h (p, c p.1, c p.2) (by simp)]) (by omega)
  convert this using 1
  · exact (law_fst _).symm
  -- both the live keys and the idle tables are uniformly distributed
  have live : (law fun (κ : (V × V) × F2 × F2 → K) (p : V × V) => κ (p, c p.1, c p.2)) = unif _ :=
    law_restrict fun _ _ e => congrArg Prod.fst e
  have read : (law fun (T : (V × V) × F2 × F2 → A → F2) (i : Car) (b : F2 × F2) (x : X → F2) =>
      T (pair i, b) (ad i x)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' _ fun _ _ => rfl) fun u =>
      ⟨fun j => Function.extend (fun p : Car × _ => ad p.1 p.2) (fun p => u p.1 j.2 p.2) 0,
        funext fun i => funext₂ fun b x => inj.extend_apply (fun p => u p.1 b p.2) 0 (i, x)⟩
  have idle : (law fun (T : (V × V) × F2 × F2 → A → F2) i b x => T (pair i, b) (ad i (zeroOn (win i) x))) =
      law fun (t : ∀ i, F2 × F2 → Bl (win i)) i b => (t i b : Table X) :=
    (law_comp read fun u i b x => u i b (zeroOn (win i) x)).trans
      (law_pi_congr fun i => law_pi_congr fun _ => law_comp_zeroOn (win i))
  rw [← law_comp_fst fun _ => live]
  refine law_prod_congr fun κ => (law_comp_congr idle.symm fun u => (Φ fun p => κ (p, c p.1, c p.2),
    plantPair pair c (fun i x => G (κ (pair i, c (pair i).1, c (pair i).2)) (ad i (zeroOn (win i) x))) u)).trans
      (law_congr fun T => Prod.ext rfl (funext₂ fun i b => ?_))
  by_cases hb : b = (c (pair i).1, c (pair i).2) <;> simp [plantPair, hybridPads, hb]

/-- For all values of the two bits, the cells of the keys are posted under the labels. The tables are carried
provided a program computes the tables of the live keys from the live cells. -/
private theorem carries_of_cells {R Cell : Type} [Bits R] [Bits K] [Fintype Cell] {G : K → A → F2} {s s' T T' Z : ℕ}
    {ε : ℝ} (secure : Pseudorandom s ε G) {φ : R × (V → F2) → V → K} {win : Car → Finset X} {pair : Car → V × V}
    {own : Cell → V × V} {ad : Cell → ((F2 × F2) × F2) × Unit → A} {ad' : Car → (X → F2) → A}
    (inj : Function.Injective fun p : Cell × _ => ad p.1 p.2) (inj' : Function.Injective fun p : Car × _ => ad' p.1 p.2)
    (cell : K → Cell → F2) {w : Wiring Car} {κ : R × (Cell → F2 × F2 → F2) → w.Coef X V} (coef : HasCirc κ T)
    (pads : ∀ z b, HasCirc (fun L => pairPad G own ad L z b ()) T') (hZ : T + Fintype.card Cell * (4 * (T' + 1)) ≤ Z)
    (hs : 3 * (s' + Z) + 1 ≤ s)
    (runs : ∀ ρ c (k : V × V → K), ∃ val, ∀ ct : Cell → F2 × F2 → F2,
      (∀ z, ct z (c (own z).1, c (own z).2) + pairPad G own ad (fun v _ => φ (ρ, c) v) z (c (own z).1, c (own z).2) () =
        cell (k (own z)) z) → Wiring.Runs win (κ (ρ, ct)) c val fun i x => G (k (pair i)) (ad' i (zeroOn (win i) x))) :
    Carries φ win pair w Z s' ((Fintype.card V + 4 * Fintype.card V ^ 2) * ε) := by
  choose val runs using runs
  let Keys := (V × V) × F2 × F2 → K
  let tables (k : Keys) i b x := G (k (pair i, b)) (ad' i (zeroOn (win i) x))
  let post (k : Keys) (π : Cell → F2 × F2 → Unit → F2) (z : Cell) (b) := cell (k (own z, b)) z + π z b ()
  refine ⟨Keys, inferInstance, inferInstance, fun k p => (κ (p.1, post k (pairPad G own ad p.2)), tables k),
    fun k => ?_, fun ρ c => ?_⟩
  · have posted : HasCirc (fun p : R × (V → F2 → K) => post k (pairPad G own ad p.2)) _ :=
      .pi_const fun z => .pi_const fun b => ((IsProj.const _).hasCirc (s := 0)).add
        ((pads z b).comp_proj IsProj.id.snd)
    exact IsProj.comp_circ (g := (·, tables k)) (by fun_prop)
      ((coef.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk posted)).mono (by simpa using hZ))
  let live (k : Keys) (q : V × V) := k (q, c q.1, c q.2)
  let ct (k : V × V → K) (o : Cell → F2 × F2 → Unit → F2) (z : Cell) (b) :=
    if b = (c (own z).1, c (own z).2) then cell (k (own z)) z + pairPad G own ad (fun v _ => φ (ρ, c) v) z b ()
    else o z b ()
  refine ⟨fun p => val ρ c (live p.1), (V × V → K) × (Cell → F2 × F2 → Unit → F2), inferInstance, inferInstance,
    fun ξ => κ (ρ, ct ξ.1 ξ.2), fun ξ => val ρ c ξ.1, _, fun p => ⟨_, runs ρ c _ _ fun z => ?_⟩,
    fun ξ => runs ρ c ξ.1 _ fun z => ?_, ?_⟩
  · simp only [post, live, pairPad, plant₂, ite_true, LinearBits.add_add_cancel_right]
  · simp only [ct, ite_true, LinearBits.add_add_cancel_right]
  -- the idle labels are treated first, the idle keys second
  let mid (k : Keys) (o : Cell → F2 × F2 → Unit → F2) := (val ρ c (live k), κ (ρ, ct (live k) o), tables k)
  have labels (k : Keys) : (law fun U => (val ρ c (live k), κ (ρ, post k (pairPad G own ad (plant₂ (φ (ρ, c)) c U))),
      tables k)) ≈[s', Fintype.card V * ε] law (mid k) := by
    have shift : HasCirc (post k) (Fintype.card Cell * 4) := (IsShift.hasCirc (by fun_prop)).mono (by simp)
    have := (pairPad_indist secure hs own inj (φ (ρ, c)) c).map (s' := s') (IsProj.comp_circ
      (g := fun a => (val ρ c (live k), a, tables k)) (by fun_prop)
      (coef.comp (IsProj.comp_circ (g := (ρ, ·)) (by fun_prop) shift))) (by nlinarith)
    rw [law_map, law_map] at this
    convert this using 1
    rw [← law_comp (law_add_left fun z b _ => cell (k (own z, b)) z)]
    refine law_congr fun o => congrArg (fun a => (val ρ c (live k), κ (ρ, a), tables k)) (funext₂ fun z b => ?_)
    by_cases hb : b = (c (own z).1, c (own z).2) <;> simp [ct, post, live, hb]
  have keys (o) := (tables_indist secure (s' := s') (by omega) win pair inj' c
    fun k => (val ρ c k, κ (ρ, ct k o))).map_proj (f := fun a => (a.1.1, a.1.2, a.2)) (by fun_prop)
  rw [law_right_comm]
  refine (Indist.trans (ν := law fun p : Keys × _ => mid p.1 p.2) (ε := Fintype.card V * ε)
    (δ := Fintype.card ((V × V) × F2 × F2) * ε) (.law_prod fun k => ?_) (.law_prod' fun o => ?_)).mono le_rfl
    (le_of_eq ?_)
  · exact labels k
  · exact keys o
  simp only [Fintype.card_prod, ZMod.card]
  push_cast
  ring

theorem carryLevelsStatement : CarryLevelsStatement := by
  refine ⟨60, fun {X V Car R _ _ _ _ lam a B B' e y d h t u Z s s' ε φ G} win pair {view χ} hφ hG secure nf hCar hCell
    ha hy hd hZ hs => ?_⟩
  classical
  -- arguments for the cells and for the tables
  let Cell := (V × V) × Pke.V h × Fin t × Pke.V u
  have cells : Fintype.card Cell = Fintype.card V ^ 2 * (2 ^ (h + u) * t) := by simp [Cell]; ring
  obtain ⟨ad, had, inj⟩ := exists_address Cell ((F2 × F2) × F2) (a := a) (cells ▸ hCell) (by simp; omega)
  obtain ⟨ad', -, inj'⟩ := exists_address Car (X → F2) (a := a) hCar (by simp; omega)
  -- a program computes the pad of a live cell
  obtain ⟨w, κ, rank, gates, affine, runs⟩ := exists_wiring_levels win (fun z =>
    (hasProg_pairPad (ad := fun z (q : _ × Unit) => ad z q.1) hφ hG hy Prod.fst
      (fun z => (had z).comp IsProj.id.fst) z).comp_affine (f := fun p : R × _ => ((p.1, ()), p.2)) (by fun_prop))
    hd Prod.fst (fun i j x => view j (ad' i x)) fun i ν j z => (pair i, ν, j, z)
  have few : Fintype.card w.Gate ≤
      (Fintype.card Car + Fintype.card V ^ 2 * d * (y ^ 3 + 1) ^ 3) * (2 ^ (h + u) * t) :=
    gates.trans_eq (by simp [cells]; ring)
  -- size bounds
  obtain ⟨two, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ : 2 ≤ Z ∧ 2 ^ Fintype.card X ≤ Z ∧ Fintype.card Car ≤ Z ∧
      Fintype.card V ≤ Z ∧ len R ≤ Z ∧ y ≤ Z ∧ 2 ^ (h + u) ≤ Z ∧ t ≤ Z ∧ d ≤ Z := by
    have := (h + u).two_pow_pos
    have := (Fintype.card X).two_pow_pos
    omega
  have b₉ : Fintype.card Cell ≤ Z ^ 4 := cells.trans_le (by monomial_bound two)
  have b₁₀ : Fintype.card w.Gate ≤ Z ^ 18 := few.trans (by monomial_bound two)
  have coef : HasCirc κ (Z ^ 50) := affine.hasCirc.mono (by
    simp only [len_prod, len_fun, len_F2, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, ZMod.card]
    monomial_bound two)
  refine ⟨w, rank, few, carries_of_cells secure (ad := fun z q => ad z q.1) (fun p q e => ?_) inj'
    (fun k z => χ z.2.1 z.2.2.1 z.2.2.2 k) coef
    (fun z b => hasCirc_pairPad hG (y := y) (by omega) Prod.fst z b ()) (by monomial_bound two) hs fun ρ c k => ?_⟩
  · have same : (p.1, p.2.1) = (q.1, q.2.1) := inj e
    exact congrArg (fun r => (r.1, r.2, ())) same
  · simpa only [nf] using runs ρ c fun z => χ z.2.1 z.2.2.1 z.2.2.2 (k z.1)

end Pke.Keys
