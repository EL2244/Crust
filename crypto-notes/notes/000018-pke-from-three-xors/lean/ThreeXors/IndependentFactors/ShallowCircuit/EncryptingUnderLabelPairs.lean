import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.IndependentFactors.ShallowCircuit.FamiliesOfAffineForms
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! # Selecting tables by hidden bits

Proposition 16.20 (`carry_helped`). The four selection tables of an item are one-time pads from a generalized weak
pseudorandom function, each under the two labels that belong to one value of the item's hidden bits. An inactive table
uses a uniform label, so it looks uniform. The active table uses labels that are functions of the hidden bits, so a
branching program computes each of its bits. That branching program is the same at every point, so one gate can perform
each of its steps on a whole table. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Wiring

/-- The value at any node of a branching program has a branching program of the same size. -/
theorem hasProg_nodeSum {α : Type} [Bits α] {B : ℕ} {A : Fin (B + 1) → Fin (B + 1) → α → F2}
    (hA : ∀ u v, IsAffine (A u v)) (v : Fin (B + 1)) : HasProg (fun x => nodeSum (fun u w => A u w x) v) B := by
  classical
  by_cases hv : v = Fin.last B
  · exact hasProg_iff_pathSum.2 ⟨A, hA, fun x => by rw [hv, pathSum]⟩
  have lt : v < Fin.last B := lt_of_le_of_ne (Fin.le_last v) hv
  -- Let the only edge into the last node come from `v`.
  refine hasProg_iff_pathSum.2 ⟨fun u w x => if w = Fin.last B then (if u = v then 1 else 0) else A u w x,
    fun u w => ?_, fun x => ?_⟩
  · by_cases hw : w = Fin.last B
    · simp only [hw, ite_true]
      exact .const _
    · simp only [hw, ite_false]
      exact hA u w
  · have ne : Fin.last B ≠ 0 := fun h => by rw [h] at lt; exact absurd lt (Fin.not_lt_zero _)
    rw [pathSum, nodeSum_of_ne _ ne, Finset.sum_eq_single v]
    · simp only [ite_true, mul_one]
      exact nodeSum_congr fun a b _ hb => (ite_eq_right (hb.trans_lt lt).ne).symm
    · intro u _ hu
      simp only [ite_true, hu, ite_false, mul_zero]
    · intro h
      exact absurd (Finset.mem_Iio.2 lt) h

/-- A branching program can be run at all points in parallel. Let `f i` be a function of a public string, of further
public data for each point, and of the hidden bits. If it has a branching program of size `B`, then a program with one
gate for each node and each edge outputs the table of its values. The coefficients are affine in the public data, and
for fixed hidden bits each bit of each wire has a small circuit. -/
theorem exists_program_of_hasProg {X V Car R Y : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Car]
    [Bits R] [Bits Y] (win : Car → Finset X) {f : Car → (R × Y) × (V → F2) → F2} {B : ℕ} (hf : ∀ i, HasProg (f i) B) :
    ∃ (w : Wiring Car) (κ : R × (Car → (X → F2) → Y) → w.Coef X V)
      (val : R × (Car → (X → F2) → Y) → (V → F2) → w.Wire V → Table X), (∀ γ, w.item γ ≠ none) ∧
      Fintype.card w.Gate ≤ Fintype.card Car * (B + 2) ^ 2 ∧ IsAffine κ ∧
      (∀ c u x, HasCirc (fun ρ => val ρ c u x) ((B + 1) ^ 2 * (len (R × Y) + 3) + 1)) ∧
      ∀ ρ c, Wiring.Runs win (κ ρ) c (val ρ c) fun i x => f i ((ρ.1, ρ.2 i (zeroOn (win i) x)), c) := by
  classical
  -- Split each edge label into a public part `A₁` and a part `A₂` that is affine in the hidden bits.
  choose A hA eq using fun i => hasProg_iff_pathSum.1 (hf i)
  choose A₁ A₂ h₁ h₂ split using fun i u v => (hA i u v).exists_add
  -- The gate of a node holds its values at all points. The gate of an edge multiplies its source by `A₂`.
  let w : Wiring Car :=
    { Gate := Car × (Fin (B + 1) ⊕ Fin (B + 1) × Fin (B + 1))
      rank γ := γ.2.elim (fun v => 2 * v.1) fun e => 2 * e.1.1 + 1
      item γ := some γ.1 }
  let node (s : (R × (Car → (X → F2) → Y)) × (V → F2)) (i v) : Table X := fun x =>
    nodeSum (fun u v => A i u v ((s.1.1, s.1.2 i (zeroOn (win i) x)), s.2)) v
  let val (s : (R × (Car → (X → F2) → Y)) × (V → F2)) : w.Wire V → Table X :=
    Sum.elim (fun p _ => s.2 p.1 * s.2 p.2) fun γ =>
      γ.2.elim (node s γ.1) fun e => node s γ.1 e.1 * fun _ => A₂ γ.1 e.1 e.2 s.2
  -- A node is a form in earlier gates: each incoming edge adds `A₁` times its source, and the gate of the edge.
  have formed_node (i) (v : Fin (B + 1)) : (fun s => node s i v) ∈ formed win Prod.fst val (some i) (2 * v : ℕ) := by
    by_cases hv : v = 0
    · convert one_mem_formed using 1
      funext s x
      simp [node, hv]
    have term (u) (hu : u ∈ Finset.Iio v) :
        (fun s => (fun x => A₁ i u v (s.1.1, s.1.2 i (zeroOn (win i) x))) * node s i u) +
          (fun s => node s i u * fun _ => A₂ i u v s.2) ∈ formed win Prod.fst val (some i) (2 * v : ℕ) :=
      have lt : u < v := Finset.mem_Iio.1 hu
      add_mem
        (mul_gate_mem_formed (w := w) (γ := (i, .inl u))
          (g := fun (ρ : R × (Car → (X → F2) → Y)) x => A₁ i u v (ρ.1, ρ.2 i (zeroOn (win i) x)))
          (.pi fun _ => (h₁ i u v).comp (by fun_prop))
          (fun ρ => Bl.mono (Bl.comp_zeroOn (W := ∅) (f := fun z => A₁ i u v (ρ.1, ρ.2 i z)) (by simp) _)
            Finset.subset_union_left)
          rfl (ENat.natCast_lt_natCast.2 (show 2 * u.1 < 2 * v.1 by omega)))
        (gate_mem_formed (w := w) (γ := (i, .inr (u, v))) rfl
          (ENat.natCast_lt_natCast.2 (show 2 * u.1 + 1 < 2 * v.1 by omega)))
    convert sum_mem term using 1
    funext s x
    simp only [node, nodeSum_of_ne _ hv, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [split, mul_add, mul_comm]
  -- So some program has these values.
  obtain ⟨κ, hκ, runs⟩ := exists_coef (win := win) (π := Prod.fst) (val := val) (c := Prod.snd)
    (out := fun s i => node s i (Fin.last B)) (fun _ _ => rfl)
    (by
      rintro ⟨i, v | ⟨u, v⟩⟩
      · exact ⟨_, formed_node i v, _, one_mem_formed, fun s => (mul_one _).symm⟩
      · exact ⟨_, gate_mem_formed (w := w) (γ := (i, .inl u)) rfl (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self _)), _,
          affine_mem_formed (c := Prod.snd) (fun _ _ => rfl) ((h₂ i u v).comp (f := Prod.snd) (by fun_prop)),
          fun _ => rfl⟩)
    fun i => formed_mono le_top (formed_node i _)
  refine ⟨w, κ, fun ρ c => val (ρ, c), fun _ => nofun, ?_, hκ, fun c u x => ?_,
    fun ρ c => by simp only [eq]; exact runs (ρ, c)⟩
  · have : Fintype.card w.Gate = Fintype.card Car * ((B + 1) + (B + 1) * (B + 1)) := by simp [w]
    exact this.trans_le (Nat.mul_le_mul_left _ (by nlinarith))
  -- For fixed hidden bits, a bit of a node has a branching program in the public data, and so a small circuit.
  have nd (i v) : HasCirc (fun ρ : R × (Car → (X → F2) → Y) => node (ρ, c) i v x) ((B + 1) ^ 2 * (len (R × Y) + 3)) :=
    (hasProg_nodeSum (A := fun u v (z : R × Y) => A i u v (z, c))
      (fun u v => (hA i u v).comp (by fun_prop)) v).hasCirc.comp_proj
      (f := fun ρ : R × (Car → (X → F2) → Y) => (ρ.1, ρ.2 i (zeroOn (win i) x))) (by fun_prop)
  rcases u with p | ⟨i, v | ⟨u, v⟩⟩
  · exact (IsProj.const _).hasCirc
  · exact (nd i v).mono (Nat.le_succ _)
  · exact ((nd i u).mul ((IsProj.const (A₂ i u v c)).hasCirc (s := 0))).mono le_rfl

/-- If the pads under the inactive labels are uniform, then the three inactive tables of all items are uniform and
independent. This is the second step of Lemma 16.9. -/
theorem law_pairPad_tables {I J Y A : Type} [Finite I] [Finite J] [Finite Y] [Finite A] (pair : J → I × I)
    {ad : J → ((F2 × F2) × F2) × Y → A} (inj : Function.Injective fun p : J × _ => ad p.1 p.2) (τ : I → A → F2)
    (c : I → F2) :
    (law fun T : I → A → F2 => pairPad id pair ad (plant₂ τ c fun v _ => T v)) =
      law fun (u : J → F2 × F2 → Y → F2) j b =>
        if b = (c (pair j).1, c (pair j).2) then pairPad id pair ad (fun v _ => τ v) j b else u j b := by
  -- Both sides are `base` plus a linear function of uniform coins, `φ` and `ψ`. It suffices to compare their ranges.
  let base := pairPad id pair ad (plant₂ τ c 0)
  let φ : (I → A → F2) →+ J → F2 × F2 → Y → F2 :=
    .mk' (fun T => pairPad id pair ad (plant₂ 0 c fun v _ => T v)) fun T T' => by
      funext j b y
      simp only [pairPad, plant₂, id, Pi.add_apply]
      split_ifs <;> simp [add_add_add_comm]
  let ψ : (J → F2 × F2 → Y → F2) →+ J → F2 × F2 → Y → F2 :=
    .mk' (fun u j b => if b = (c (pair j).1, c (pair j).2) then 0 else u j b) fun u u' => by
      funext j b
      simp only [Pi.add_apply]
      split_ifs <;> simp
  have range : φ.range = ψ.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨T, rfl⟩
      refine ⟨φ T, funext₂ fun j b => ite_eq_right_iff.2 ?_⟩
      rintro rfl
      funext y
      simp [φ, pairPad, plant₂]
    · -- Write each wanted bit into the pad of the first inactive label, at its own address.
      rintro _ ⟨u, rfl⟩
      let g (p : J × ((F2 × F2) × F2) × Y) : F2 :=
        if p.2.1.2 = if p.2.1.1.1 = c (pair p.1).1 then 1 else 0 then u p.1 p.2.1.1 p.2.2 else 0
      have read (j q) : Function.extend (fun p : J × _ => ad p.1 p.2) g 0 (ad j q) = g (j, q) :=
        inj.extend_apply g 0 (j, q)
      refine ⟨fun _ => Function.extend (fun p : J × _ => ad p.1 p.2) g 0, ?_⟩
      funext j b y
      by_cases h₁ : b.1 = c (pair j).1 <;> by_cases h₂ : b.2 = c (pair j).2 <;>
        simp [φ, ψ, pairPad, plant₂, read, g, h₁, h₂, Prod.ext_iff]
  calc _ = law fun T => base + φ T := law_congr fun T => by
        funext j b y
        simp only [base, φ, pairPad, plant₂, id, Pi.add_apply, AddMonoidHom.mk'_apply]
        split_ifs <;> simp [add_comm]
    _ = law fun u => base + ψ u := law_comp_congr (law_eq_of_range_eq φ ψ range) (base + ·)
    _ = _ := by
        refine (law_congr fun u => funext₂ fun j b => ?_).trans (law_comp (law_add_left base) _)
        by_cases h : b = (c (pair j).1, c (pair j).2)
        · funext y
          simp [base, ψ, pairPad, plant₂, h]
        · simp [ψ, h]

/-- The eight evaluation points behind one point of an item: two for each value of its pair of hidden bits. -/
abbrev Desc (π : ℕ) : Type := F2 × F2 → V π × V π

/-- The sum of the values of `f` under the selected labels of the pair `q`, at the two evaluation points for `b`. For
the active `b` this is a bit of the active selection table. -/
def descPad {R I : Type} {lam π : ℕ} (f : V lam → V π → F2) (φ : R × (I → F2) → I → V lam) (q : I × I) (b : F2 × F2)
    (p : (R × Desc π) × (I → F2)) : F2 :=
  f (φ (p.1.1, p.2) q.1) (p.1.2 b).1 + f (φ (p.1.1, p.2) q.2) (p.1.2 b).2

/-- A bit of the active selection table has a small branching program in the public data and the hidden bits. It is the
function F in the proof of Proposition 16.20. -/
theorem hasProg_descPad {R I : Type} [Bits R] [Finite I] {B B' lam π y : ℕ} {f : V lam → V π → F2}
    {φ : R × (I → F2) → I → V lam} (hφ : HasProgs φ B') (hf : HasProg (fun p : V lam × V π => f p.1 p.2) B)
    (hy : lam + π + B + B' + 8 ≤ y) (q : I × I) :
    HasProg (fun p : (R × Desc π) × (I → F2) => descPad f φ q (p.2 q.1, p.2 q.2) p) (y ^ 10) := by
  have key (v : I) : HasProgs (fun p : (R × Desc π) × (I → F2) => φ (p.1.1, p.2) v) (B' + 1) :=
    (IsProj.apply v).comp_progs ((hφ.mono B'.le_succ).comp_affine (by fun_prop)) (by omega)
  have dsc (b : F2 × F2) : IsProj fun p : (R × Desc π) × (I → F2) => p.1.2 b := (IsProj.apply b).comp IsProj.id.fst.snd
  have one (v : I) {g : (R × Desc π) × (I → F2) → V π} (hg : IsProj g) :
      HasProg (fun p : (R × Desc π) × (I → F2) => f (φ (p.1.1, p.2) v) (g p)) (B * ((lam + π) * (B' + 1) + 1)) := by
    have := hf.subst ((key v).prodMk (hg.isAffine.hasProgs.mono (show 1 ≤ B' + 1 by omega)))
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one] at this
    exact this
  have two (b : F2 × F2) : HasProg (descPad f φ q b) _ := (one q.1 (dsc b).fst).add (one q.2 (dsc b).snd)
  have sel : HasProgs (fun p : (R × Desc π) × (I → F2) => (p.2 q.1, p.2 q.2)) 1 :=
    (((IsProj.apply q.1).comp IsProj.id.snd).prodMk ((IsProj.apply q.2).comp IsProj.id.snd)).isAffine.hasProgs
  refine (HasProg.cases sel two).mono ?_
  simp only [len_prod, len_F2, Fintype.card_prod, ZMod.card]
  have eight : 8 ≤ y := by omega
  have h1 : B * ((lam + π) * (B' + 1) + 1) ≤ y * (y * y + 1) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  generalize B * ((lam + π) * (B' + 1) + 1) = m at h1 ⊢
  have h5 : y * (y * y + 1) * 8 + 21 ≤ y ^ 10 := by
    clear h1 hy
    monomial_bound eight
  omega

/-- Collects the evaluation points of each item and point. Here `z` gives, for each label, its evaluation points and its
pads at all addresses. -/
def descOf {I Car X A : Type} {π : ℕ} (pair : Car → I × I) (ad : Car → ((F2 × F2) × F2) × X → A)
    (z : I × F2 → (A → V π) × (A → F2)) : Car → X → Desc π :=
  fun i x b => ((z ((pair i).1, b.1)).1 (ad i ((b, 0), x)), (z ((pair i).2, b.2)).1 (ad i ((b, 1), x)))

/-- **Proposition 16.20.** Let the labels `φ` and a generalized weak pseudorandom function `f` have small branching
programs. Then tables can be selected by hidden bits, for any windows and pairs. The number of gates for each item is
polynomial in the bound `y` on these programs and on the lengths of keys and evaluation points. -/
theorem carry_helped : ∃ k, ∀ {X I Car R : Type} [Fintype X] [Fintype I] [Fintype Car] [Bits R]
    {lam π a B B' e y Z s s' : ℕ} {ε : ℝ}
    {φ : R × (I → F2) → I → V lam} {f : V lam → V π → F2} (win : Car → Finset X) (pair : Car → I × I),
    HasProgs φ B' → HasProg (fun p : V lam × V π => f p.1 p.2) B → Helped (V a) f s ε →
    Fintype.card Car ≤ 2 ^ e → e + Fintype.card X + 3 ≤ a → lam + π + B + B' + 8 ≤ y →
    2 ^ Fintype.card X + Fintype.card Car + Fintype.card I + len R + y ≤ Z → s' + Z ^ k ≤ s →
    ∃ w : Wiring Car, (∀ γ, w.item γ ≠ none) ∧ Fintype.card w.Gate ≤ Fintype.card Car * (y ^ 10 + 2) ^ 2 ∧
      Carries φ win pair w (Z ^ k) s' (Fintype.card I * ε) := by
  classical
  refine ⟨80, fun {X I Car R _ _ _ _ lam π a B B' e y Z s s' ε φ f} win pair hφ hf secure hCar ha hy hZ hs => ?_⟩
  -- Give each bit of each table its own addresses, and take the program that computes the active tables.
  obtain ⟨ad, had, inj⟩ := exists_address Car (((F2 × F2) × F2) × (X → F2)) (a := a) hCar (by simp; omega)
  obtain ⟨Ω, _, _, P, shift, sec⟩ := secure
  obtain ⟨w, κ, val, items, gates, affine, circ, runs⟩ :=
    exists_program_of_hasProg win (Y := Desc π) fun i => hasProg_descPad hφ hf hy (pair i)
  -- The selection tables are one-time pads under two labels, made blind to the windows.
  let window (T : Car → F2 × F2 → Table X) : Car → F2 × F2 → Table X := fun i b x => T i b (zeroOn (win i) x)
  let both (ω : Ω) (k : V lam) : (V a → V π) × (V a → F2) := (P ω k, fun x => f k (P ω k x))
  let pads (z : I × F2 → (V a → V π) × (V a → F2)) := window (pairPad id pair ad fun v b => (z (v, b)).2)
  -- All dimensions are polynomial in `Z`.
  have pos := Nat.two_pow_pos (Fintype.card X)
  have two : 2 ≤ Z := by omega
  have points_le : 2 ^ Fintype.card X ≤ Z := by omega
  have items_le : Fintype.card Car ≤ Z := by omega
  have bits_le : Fintype.card I ≤ Z := by omega
  have public_le : len R ≤ Z := by omega
  have y_le : y ≤ Z := by omega
  have program_le : B ≤ Z := by omega
  have key_le : lam ≤ Z := by omega
  have point_le : π ≤ Z := by omega
  have gates_le : Fintype.card w.Gate ≤ Z ^ 24 := gates.trans (by monomial_bound two)
  have coef : HasCirc κ (Z ^ 66) := affine.hasCirc.mono (by
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, ZMod.card]
    monomial_bound two)
  -- The circuit extends each label to a key, and computes the program from the evaluation points and the tables from
  -- the pads.
  refine ⟨w, items, gates, I × F2 → Ω, inferInstance, inferInstance,
    fun ω p => (κ (p.1, descOf pair ad fun i => both (ω i) (p.2 i.1 i.2)), pads fun i => both (ω i) (p.2 i.1 i.2)),
    fun ω => ?_, fun ρ c => ?_⟩
  -- This circuit is small.
  · have help (v b x) : IsShift fun p : R × (I → F2 → V lam) => P (ω (v, b)) (p.2 v b) x :=
      (IsShift.apply x).comp ((shift _).comp (IsProj.isShift (by fun_prop)))
    have pub : IsShift fun p : R × (I → F2 → V lam) =>
        (p.1, descOf pair ad fun i => both (ω i) (p.2 i.1 i.2)) :=
      .prodMk IsShift.id.fst (.pi fun i => .pi fun x => .pi fun b => .prodMk (help _ _ _) (help _ _ _))
    have one (v b x) : HasCirc (fun p : R × (I → F2 → V lam) => (both (ω (v, b)) (p.2 v b)).2 x) _ :=
      hf.hasCirc.comp (f := fun p : R × (I → F2 → V lam) => (p.2 v b, P (ω (v, b)) (p.2 v b) x))
        (IsShift.prodMk (IsProj.isShift (by fun_prop)) (help v b x)).hasCirc
    have tabs : HasCirc (fun p : R × (I → F2 → V lam) => pads fun i => both (ω i) (p.2 i.1 i.2)) _ :=
      .pi_const fun i => .pi_const fun b => .pi_const fun x => (one ..).op (· + ·) (one ..)
    refine ((coef.comp pub.hasCirc).prodMk tabs).mono ?_
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    monomial_bound two
  -- Security. The wires, the program and the tables are a small function of the evaluation points and pads.
  let view (z : I × F2 → (V a → V π) × (V a → F2)) :=
    (val (ρ, descOf pair ad z) c, κ (ρ, descOf pair ad z), pads z)
  have hview : HasCirc view (Z ^ 80) := by
    have pub : IsProj fun z : I × F2 → (V a → V π) × (V a → F2) => (ρ, descOf pair ad z) :=
      .prodMk (.const _) (.pi fun i => .pi fun x => .pi fun b => .prodMk
        ((IsProj.apply _).comp (IsProj.apply _).fst) ((IsProj.apply _).comp (IsProj.apply _).fst))
    have vals : HasCirc (fun r => val r c) _ := .pi_const fun u => .pi_const fun x => circ c u x
    have tabs : HasCirc pads _ := .pi_const fun i => .pi_const fun b => .pi_const fun x =>
      IsProj.op (· + ·) ((IsProj.apply _).comp (IsProj.apply _).snd) ((IsProj.apply _).comp (IsProj.apply _).snd)
    refine ((vals.comp_proj pub).prodMk ((coef.comp_proj pub).prodMk tabs)).mono ?_
    simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_sum, ZMod.card]
    monomial_bound two
  -- Each inactive label is a uniform key, so its pads can be replaced by uniform bits.
  let L (i : I × F2) (k : V lam) : V lam := if i.2 = c i.1 then φ (ρ, c) i.1 else k
  let real (i : I × F2) (k : Ω × V lam) := both k.1 (L i k.2)
  let ideal (i : I × F2) (k : (Ω × V lam) × (V a → F2)) : (V a → V π) × (V a → F2) :=
    ((real i k.1).1, if i.2 = c i.1 then (real i k.1).2 else k.2)
  have each (i : I × F2) : law (real i) ≈[s, if i.2 = c i.1 then 0 else ε] law (ideal i) := by
    by_cases h : i.2 = c i.1
    · simp only [ideal, h, ite_true]
      exact .of_eq (law_fst (Ξ := V a → F2) (real i)).symm
    · simp only [ideal, real, L, both, h, ite_false]
      exact sec
  have total : ∑ i : I × F2, (if i.2 = c i.1 then 0 else ε) = Fintype.card I * ε := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (g := fun _ => ε), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    intro v _
    rw [F2.sum_univ]
    rcases F2.eq_zero_or_one (c v) with h | h <;> simp [h]
  have main := (Indist.pi each).map hview hs
  rw [total, law_map, law_map] at main
  -- The program and its values depend only on the evaluation points, which have not changed. Fix all keys.
  let zs (ξ : I × F2 → Ω × V lam) (i : I × F2) := real i (ξ i)
  refine ⟨fun p => val (ρ, descOf pair ad fun i => both (p.1 i) (plant₂ (φ (ρ, c)) c p.2 i.1 i.2)) c,
    I × F2 → Ω × V lam, inferInstance, inferInstance, fun ξ => κ (ρ, descOf pair ad (zs ξ)),
    fun ξ => val (ρ, descOf pair ad (zs ξ)) c, fun ξ => _, fun p => ⟨_, runs _ c⟩, fun ξ => runs _ c, ?_⟩
  let e₁ : (I × F2 → Ω × V lam) ≃ (I × F2 → Ω) × (I → F2 → V lam) :=
    ⟨fun ξ => (fun i => (ξ i).1, fun v b => (ξ (v, b)).2), fun p i => (p.1 i, p.2 i.1 i.2), fun _ => rfl, fun _ => rfl⟩
  let e₂ : (I × F2 → Ω × V lam) × (I × F2 → V a → F2) ≃ (I × F2 → (Ω × V lam) × (V a → F2)) :=
    ⟨fun p i => (p.1 i, p.2 i), fun ξ => (fun i => (ξ i).1, fun i => (ξ i).2), fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv e₁]
  refine (main.trans (.of_eq ?_)).mono le_rfl (add_zero _).le
  rw [← law_equiv e₂]
  refine law_prod_congr fun ξ => ?_
  -- The inactive tables are now uniform, and setting the coordinates of a window to zero makes them uniform in its
  -- space.
  let τ (v : I) : V a → F2 := (zs ξ (v, c v)).2
  have idleIx : Function.Injective fun v : I => (v, c v + 1) := fun _ _ h => congrArg Prod.fst h
  have tables := (law_comp (law_restrict (Ω := V a → F2) idleIx)
    fun T => pairPad id pair ad (plant₂ τ c fun v _ => T v)).trans (law_pairPad_tables pair inj τ c)
  have idle := law_pi_congr fun i => law_pi_congr fun _ : F2 × F2 => law_comp_zeroOn (win i)
  refine Eq.trans ?_ ((law_comp_congr tables fun T => (val (ρ, descOf pair ad (zs ξ)) c,
    κ (ρ, descOf pair ad (zs ξ)), window T)).trans (Eq.trans ?_ (law_comp_congr idle fun T =>
      (val (ρ, descOf pair ad (zs ξ)) c, κ (ρ, descOf pair ad (zs ξ)), plantPair pair c
        (fun i x => descPad f φ (pair i) (c (pair i).1, c (pair i).2)
          ((ρ, descOf pair ad (zs ξ) i (zeroOn (win i) x)), c)) T))))
  · refine law_congr fun u => Prod.ext rfl (Prod.ext rfl ?_)
    change window (pairPad id pair ad fun v b => (ideal (v, b) (e₂ (ξ, u) (v, b))).2) =
      window (pairPad id pair ad (plant₂ τ c fun v _ => u (v, c v + 1)))
    refine congrArg (fun T => window (pairPad id pair ad T)) (funext₂ fun v b => ?_)
    by_cases h : b = c v
    · simp only [ideal, plant₂, h, ite_true, τ, zs, e₂, Equiv.coe_fn_mk]
    · simp only [ideal, plant₂, h, ite_false, e₂, Equiv.coe_fn_mk, F2.add_one_eq_of_ne h]
  · refine law_congr fun u => Prod.ext rfl (Prod.ext rfl (funext₂ fun i b => ?_))
    by_cases h : b = (c (pair i).1, c (pair i).2)
    · simp only [window, plantPair, h, ite_true]
      funext x
      simp only [pairPad, id, descPad, descOf, τ, zs, real, both, L, ite_true]
    · simp only [window, plantPair, h, ite_false]

end Pke.WeakPrfs
