import NodePrograms.MultiClientClosedLayer
import NodePrograms.JohnsonParameterRows
import ProgramLayerCertificates
import Mathlib.FieldTheory.Finite.Extension
/-! The hypotheses of K_prog and twoLevel_prog on layouts, labels and shapes can be met. -/
namespace NodeLayerPrograms
open SampledLists SampledLists.TerminalLayers SampledLists.BuiltInstances Finset
open TowerProofs (Q)
/-- one call on the words 1..10, and the constraint w1 w2 = w3 -/
def P1 : Pg := ⟨1, 0, 0, #[], #[#[0, 0, 64, 11]], #[1], #[(Array.range 128).map fun i => Q.of (2 ^ i)], #[[], [(1, 0, 0)], [(2, 0, 0)], [(3, 0, 0)]], #[([(1, 2)], 3)],
  #[#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]], #[], 0⟩
theorem of_inj {N} (h : N < 2 ^ 128) : Set.InjOn Q.of (Set.Iic N) := fun a x b y e => by
  have := congrArg BitVec.toNat e
  simp only [Q.of, BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt x h), Nat.mod_eq_of_lt (lt_of_le_of_lt y h)] at this
/-- a layout with three-operand adders: 22 x 22 places, one block, two copies; cells are distinct -/
noncomputable def lay3 : Lay3 P1 (Fin 2 × Fin 128) (Fin 115) where
  ai := [21, 21]; ab := []; cl := [1]; sl := 36; hw := 0; N := 93; nl := 0; pt := Q.of; sp := Q.of; pub _ := 1; par _ := 0
  hp := of_inj (by norm_num); hs := of_inj (by norm_num); hN := by simp
  cell y _ n := ((⟨y % 2, by omega⟩, ⟨n / 115 % 128, by omega⟩), ⟨n % 115, by omega⟩)
  pos w := (0, w - 1)
  h1 := by decide
  h2 := by decide
  h3 := by decide
  h4 := by decide
  h5 := by decide
  p0 _ := 0; idle _ _ := 0; idd _ _ := 0; p1 _ _ := 0; p2 _ _ := 0
/-- the first level of shapes/tower-fast-512.txt; the second is ProgramLayer.tower_fast_512.s -/
def towerJ : JS := ⟨13671875, 42700, 765590, 1529, 6671, 4200, 8, 26, 126, 35184372088832, 35184372088832, 959383180452, [2, 2, 2], [(687322, 411), (603555, 215), (725568, 150)]⟩
/-- the two levels of shapes/tower-fast-512.txt meet the hypotheses ok, C and hk of twoLevel_prog -/
theorem levels_fit : towerJ.ok ∧ ProgramLayer.tower_fast_512.s.ok ∧ ProgramLayer.tower_fast_512.s.Closed false ∧
    towerJ.kap = ProgramLayer.tower_fast_512.s.L * ProgramLayer.tower_fast_512.s.D :=
  ⟨JohnsonLevelRows.tower_fast_512, by decide +kernel, ProgramLayer.tower_fast_512.closed, rfl⟩
/-- j elements of degree D with distinct minimal polynomials -/
theorem points_ex {F Kp : Type} [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] {D j : ℕ} (hK : Module.finrank F Kp = D) (d : 0 < D)
    (h : D * j ≤ xiB (Fintype.card F) D) : ∃ zt : Fin j → Kp, (∀ i, D ≤ (minpoly F (zt i)).natDegree) ∧ Function.Injective fun i => minpoly F (zt i) := by
  classical
  have : Module.Finite F Kp := Module.Finite.of_finite
  have k := card_le_mul_card_image (f := minpoly F) (Xi F Kp D) D fun p hp => by
    obtain ⟨ξ, -, rfl⟩ := mem_image.1 hp
    refine (card_le_card (t := ((minpoly F ξ).aroots Kp).toFinset) fun y m => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (hK ▸ minpoly.natDegree_le ξ))))
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ξ), (mem_filter.1 m).2 ▸ minpoly.aeval F y⟩
  have c : j ≤ #((Xi F Kp D).image (minpoly F)) := Nat.le_of_mul_le_mul_left (h.trans ((xi_card hK).trans k)) d
  obtain ⟨e⟩ : Nonempty (Fin j ↪ (Xi F Kp D).image (minpoly F)) := Function.Embedding.nonempty_of_card_le (by simpa using c)
  choose zt m q using fun i => mem_image.1 (e i).2
  exact ⟨zt, fun i => (mem_filter.1 (m i)).2, fun a b x => e.injective (Subtype.ext ((q a).symm.trans (x.trans (q b))))⟩
/-- the fields of the second level: GF(2^21) and its extensions -/
abbrev F21 := GaloisField 2 21
abbrev Ext (n : ℕ) [NeZero n] := FiniteField.Extension F21 2 n
/-- The objects over which Closed ranges exist at the second level: fields of the shape's sizes, a domain of n points and a TS. -/
theorem level_objects : Nat.card F21 = 2 ^ ProgramLayer.tower_fast_512.s.L ∧ Module.finrank F21 (Ext 930) = ProgramLayer.tower_fast_512.s.t ∧
    (∃ Dom : Finset F21, Dom.card = ProgramLayer.tower_fast_512.s.n) ∧
    Nonempty (TS F21 (Ext 6) (Fin ProgramLayer.tower_fast_512.s.j) (Fin 126) ProgramLayer.tower_fast_512.s.b ProgramLayer.tower_fast_512.s.D) := by
  let _ : Fintype F21 := Fintype.ofFinite _
  let _ : Fintype (Ext 6) := Fintype.ofFinite _
  have n : Nat.card F21 = 2 ^ 21 := GaloisField.card 2 21 (by norm_num)
  have c : Fintype.card F21 = 2 ^ 21 := Nat.card_eq_fintype_card.symm.trans n
  have k : Module.finrank F21 (Ext 6) = 6 := FiniteField.finrank_extension ..
  have r : Module.finrank Z2 (Ext 6) = 126 := (FiniteField.finrank_zmod_extension ..).trans (by rw [GaloisField.finrank 2 (by norm_num)])
  have : Module.Finite Z2 (Ext 6) := Module.Finite.of_finite
  obtain ⟨zt, a, b⟩ := points_ex (j := 11) k (by norm_num) (by rw [c]; decide +kernel)
  obtain ⟨t, -, e⟩ := exists_subset_card_eq (s := (univ : Finset F21)) (n := 1562500) (by rw [card_univ, c]; norm_num)
  exact ⟨n, FiniteField.finrank_extension .., ⟨t, e⟩, ⟨⟨Module.finBasisOfFinrankEq _ _ r, by rw [r]; norm_num, k, Polynomial.X ^ 13,
    ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _, by decide⟩, fun i => Polynomial.X ^ i.1, fun _ => Polynomial.degree_X_pow _, zt, a, b⟩⟩⟩
/-- rounds of error n / 2^w, with the thresholds that the verifier sets for them (chalF) -/
def roots (w : ℕ) (ns : List ℕ) : List (ℚ × ℕ) := ns.map fun n : ℕ => ((n : ℚ) / 2 ^ w, 15 * 2 ^ (w - 72) / n)
/-- In the table of s and the lists l and fr, equal labels carry equal thresholds, whatever the number of points ζ; the entries of fr are ground to 2^-132. -/
def Apart (s : Sh) (l fr : List (ℚ × ℕ)) : Prop := let t := (s.tab 1).tail ++ (l ++ fr); let z := xiB (2 ^ s.L) s.D
  0 < z ∧ (∀ x ∈ t, ∀ y ∈ t, x.1 = y.1 → x.2 = y.2) ∧ (∀ x ∈ t, x.1 < s.dz / (2 ^ s.L) ^ s.D ∨ s.dz / z < x.1) ∧
    ∀ x ∈ fr, 0 ≤ x.1 ∧ x.1 * x.2 / 2 ^ 64 ≤ 1 / 2 ^ 132
instance {s l fr} : Decidable (Apart s l fr) := by unfold Apart; infer_instance
/-- One function thr takes every listed threshold exactly. It does not grind the rounds of error 0, and it meets the hypotheses hg and hA of the layer theorems. -/
theorem Apart.thr {s : Sh} {l fr} (h : Apart s l fr) {F Kp : Type} [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp]
    (hF : Fintype.card F = 2 ^ s.L) (hK : Module.finrank F Kp = s.D) : ∃ thr : ℚ → ℕ, thr 0 = 2 ^ 64 ∧
      (∀ x ∈ s.tab (Xi F Kp s.D).card ++ (l ++ fr), thr x.1 = x.2) ∧ ∀ ε ∈ fr.map (·.1), 0 ≤ ε ∧ ε * thr ε / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
  classical
  obtain ⟨z, a, b, c⟩ := h
  have : Module.Finite F Kp := Module.Finite.of_finite
  have lo := xi_card hK
  have hi : (Xi F Kp s.D).card ≤ (2 ^ s.L) ^ s.D := (card_le_univ _).trans_eq (by rw [Module.card_eq_pow_finrank (K := F), hK, hF])
  rw [hF] at lo
  generalize (Xi F Kp s.D).card = n at lo hi
  have p : 0 < n := z.trans_le lo
  have d : ∀ x ∈ (s.tab 1).tail ++ (l ++ fr), (s.dz : ℚ) / n ≠ x.1 := fun x m => (b x m).elim
    (fun u => (u.trans_le (by gcongr; exact_mod_cast hi)).ne') fun u => (lt_of_le_of_lt (by gcongr) u).ne
  have k : ∀ x ∈ s.tab n ++ (l ++ fr), ∀ y ∈ s.tab n ++ (l ++ fr), x.1 = y.1 → x.2 = y.2 := by
    rintro x (_ | ⟨_, m⟩) y (_ | ⟨_, m'⟩) e
    exacts [rfl, (d y m' e).elim, (d x m e.symm).elim, a x m y m' e]
  have t : ∀ x ∈ s.tab n ++ (l ++ fr), (if e : ∃ y ∈ s.tab n ++ (l ++ fr), y.1 = x.1 then e.choose.2 else 0) = x.2 := fun x m => by
    have e : ∃ y ∈ s.tab n ++ (l ++ fr), y.1 = x.1 := ⟨x, m, rfl⟩
    rw [dif_pos e]; exact k _ e.choose_spec.1 _ m e.choose_spec.2
  refine ⟨fun ε => if e : ∃ y ∈ s.tab n ++ (l ++ fr), y.1 = ε then e.choose.2 else 0, t (0, 2 ^ 64) (.tail _ (.head _)), t, List.forall_mem_map.2 fun x m => ?_⟩
  dsimp only; rw [t x (by simp [m])]; exact c x m
/-- the first level of shapes/merged-two-layers.txt -/
def mergedJ : JS := ⟨13671875, 67332, 961373, 1918, 3168, 3306, 7, 29, 126, 35184372088832, 35184372088832, 7274295210909, [3, 2, 1], [(788274, 163), (628615, 155), (925547, 153)]⟩
/-- The three certified shapes, with their first levels and the rounds of their fronts: the program's degree, ground as for the shape's `deg`, then 93, 3 (a - 1) for each digit a, the merge and the ring. -/
theorem shapes_apart : mergedJ.ok ∧ Apart ProgramLayer.tower_fast_512.s towerJ.tab ((250701 / 2 ^ 128, 15 * 2 ^ 56 / 258642) :: roots 128 [93, 9, 27, 36, 24, 30, 33, 33, 2, 1]) ∧
    Apart ProgramLayer.merged_two_layers.s mergedJ.tab ((251334 / 2 ^ 128, 15 * 2 ^ 56 / 258700) :: roots 128 [93, 15, 18, 30, 15, 18, 18, 18, 30, 2, 1]) ∧
    Apart ProgramLayer.cycle_three_layers.s [] ((1 / 2 ^ 128 + 1 / 2 ^ 120, 15 * 2 ^ 48 / 2) :: (28938 / 2 ^ 128, 15 * 2 ^ 56 / 29351) :: roots 120 [1] ++ roots 128 [93, 63, 63, 33, 36, 36]) :=
  ⟨JohnsonLevelRows.merged_two_layers, by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- With e1 = 0 the table would ask for grinding on the rounds of error 0. -/
theorem zero_label_clashes : ¬ Apart { ProgramLayer.tower_fast_512.s with e1 := 0 } [] [] := by decide +kernel
end NodeLayerPrograms
#print axioms NodeLayerPrograms.Apart.thr
#print axioms NodeLayerPrograms.shapes_apart
