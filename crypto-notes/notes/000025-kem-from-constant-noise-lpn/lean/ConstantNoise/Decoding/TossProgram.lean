import ConstantNoise.Decoding.Arrays
import ConstantNoise.Decoding.Merging

/-!
# The cost of a toss

Merging the group costs about fifteen times as much as all the other work for a toss. The solver does it only once for
a block of tosses with the same partition.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {n k L e g J m N : ℕ}

/-- The sizes of the scheme and of the instance. There are `e` spare columns, and the `N` rows are a group of `g + 1`, `J`
guesses and `m` inner rows. -/
structure Dimensions (n k L e g J m N : ℕ) : Prop where
  n_eq : n = 1371904
  k_eq : k = 4032
  L_eq : L = 20736
  e_eq : e = 168
  g_eq : g = 320
  N_eq : N = 1368000
  J_le : J ≤ 20736
  rows : 1 + (J + m) = 1367680

/-- `N` rows of `M` bits, and the sum of the hidden ones. -/
abbrev Instance (N M : ℕ) : Type := (Fin N → Str M) × Str M

/-- Order the rows by their roles, find the map for the group, and apply it to all rows. -/
theorem computes_merged (dim : Dimensions n k L e g J m N) :
    Computes (fun p : Instance N (k + e + g) × (Role g J m → Fin N) => merged (fun s => p.1.1 (p.2 s)) p.1.2)
      (25 * 10 ^ 11) := by
  let Y := Instance N (k + e + g) × (Role g J m → Fin N)
  let X := (Role g J m → Str (k + e + g)) × Str (k + e + g)
  have ordered := (computes_gather (by rw [dim.N_eq]; decide) (fun p : Y => p.1.1) fun p : Y => p.2).prodMk
    (wires fun p : Y => p.1.2).computes
  have map : HasCirc (fun p : X => groupMap p.1) _ := (exists_annihilator g rfl).choose_spec.1.comp
    (HasCirc.pi_const (f := fun (p : X) i => p.1 (.inl i) + p.1 (.inr first)) fun i =>
      (wires fun p : X => p.1 (.inl i)).add (wires fun p : X => p.1 (.inr first)))
  let Z := X × (Fin (k + e + g) → Str (k + e))
  have rows := (computes_combine (ι := Place J m) (c := k + e + g) (k := k + e) 252 18 (by decide)
    (by rw [dim.k_eq, dim.e_eq, dim.g_eq]; decide)).comp_proj (g := fun p : Z => (p.2, fun q => p.1.1 (.inr q))) (by is_proj)
  have sum := (hasCirc_combine (wires fun p : Z => p.1.2) (wires fun p : Z => p.2)).computes
  refine ((map.computes.share (rows.prodMk sum)).comp ordered).mono ?_
  simp only [len_bits, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, dim.rows, dim.k_eq, dim.e_eq, dim.g_eq, dim.N_eq]
  norm_num

/-- The input that `present` gives to the experiment. -/
def keyFrom (n L : ℕ) (I : Fin m → Str k) (G : Fin J → Str k) : Law (Fin (n + L) → Str k) :=
  (unif (Fin n → Str k)).bind fun rest => ((randomSyndrome 27 (overlay I rest)).iid (Fin L)).bind fun S =>
    (shuffle (overlay I rest)).bind fun A => (shuffle (overlay G S)).map (Fin.append A)

@[fun_prop] theorem isProj_overlay {α V : Type} [Bits α] [Bits V] {G : α → Fin J → V} {S : α → Fin L → V} (hG : IsProj G)
    (hS : IsProj S) : IsProj fun a => overlay (G a) (S a) := .pi fun j => by
  by_cases h : j.val < J
  · simpa only [overlay, dite_eq_left h] using (IsProj.apply _).comp hG
  · simpa only [overlay, dite_eq_right h] using (IsProj.apply _).comp hS

theorem samples_keyFrom (dim : Dimensions n k L e g J m N) :
    Samples (fun p : (Fin m → Str k) × (Fin J → Str k) => keyFrom n L p.1 p.2) (45 * 10 ^ 9) := by
  have : NeZero n := ⟨by rw [dim.n_eq]; decide⟩
  have : NeZero L := ⟨by rw [dim.L_eq]; decide⟩
  have small : n ≤ 2 ^ 21 := by rw [dim.n_eq]; decide
  let X := ((Fin m → Str k) × (Fin J → Str k)) × (Fin n → Str k)
  have syndromes := (samples_syndromes (k := k) 27 L (by rw [dim.n_eq]; decide) small).comp_proj
    (g := fun p : X => overlay p.1.1 p.2) (by is_proj)
  have rows := (samples_shuffle small).comp_proj (g := fun p : X × (Fin L → Str k) => overlay p.1.1.1 p.1.2) (by is_proj)
  have sums := ((samples_shuffle (by rw [dim.L_eq]; decide)).comp_proj
    (g := fun p : (X × (Fin L → Str k)) × (Fin n → Str k) => overlay p.1.1.1.2 p.1.2) (by is_proj)).map_proj
      (g := fun p => Fin.append p.1.2 p.2) (IsProj.id.fst.snd.append IsProj.id.snd)
  refine ((Samples.uniform (Fin n → Str k)).bind (syndromes.bind (rows.bind sums))).mono ?_
  simp only [len_fun, len_F2, Fintype.card_fin, dim.n_eq, dim.k_eq, dim.L_eq]
  norm_num

/-- A merged instance and an equation. -/
abbrev TossData (J m c : ℕ) : Type := ((Place J m → Str c) × Str c) × (Fin m → F2) × F2

/-- The combinations of the 168 spare columns come from twelve tables of 2^14 sums. -/
theorem computes_refresh (dim : Dimensions n k L e g J m N) :
    Computes (fun p : ((Place J m → Str (k + e)) × Str (k + e)) × (Fin e → Str k) =>
      (fun q => refresh p.2 (p.1.1 q), refresh p.2 p.1.2)) (80 * 10 ^ 9) := by
  let X := ((Place J m → Str (k + e)) × Str (k + e)) × (Fin e → Str k)
  have products := (computes_combine (ι := Place J m) (c := e) (k := k) 12 14 (by decide) dim.e_eq.le).comp_proj
    (g := fun p : X => (p.2, fun q i => p.1.1 q (Fin.natAdd k i))) (by is_proj)
  have rows := (wires fun (p : X × (Place J m → Str k)) q i => p.1.1.1 q (Fin.castAdd e i)).add
    (wires fun p : X × (Place J m → Str k) => p.2)
  have sum := (wires fun (p : X) i => p.1.2 (Fin.castAdd e i)).add
    (hasCirc_combine (wires fun (p : X) i => p.1.2 (Fin.natAdd k i)) (wires fun p : X => p.2))
  refine ((products.share rows.computes).prodMk sum.computes).mono ?_
  simp only [len_fun, len_F2, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, dim.rows, dim.k_eq, dim.e_eq]
  norm_num

theorem hasCirc_question :
    HasCirc (fun p : TossData J m k × Str k => question p.1.2.1 p.1.2.2 p.1.1.1 p.1.1.2 p.2) ((1 + (J + m)) * (4 * k)) := by
  let X := TossData J m k × Str k
  have u := wires fun p : X => p.2
  have inside : HasCirc (fun (p : X) i => p.1.1.1 (inner i) + p.1.2.1 i • p.2) _ :=
    HasCirc.pi_const fun i => (wires fun p : X => p.1.1.1 (inner i)).add ((wires fun p : X => p.1.2.1 i).smul u)
  have guesses : HasCirc (fun (p : X) j => p.1.1.2 + p.1.1.1 first + p.1.2.2 • p.2 + p.1.1.1 (guess j)) _ :=
    HasCirc.pi_const fun j => (((wires fun p : X => p.1.1.2).add (wires fun p : X => p.1.1.1 first)).add
      ((wires fun p : X => p.1.2.2).smul u)).add (wires fun p : X => p.1.1.1 (guess j))
  refine (inside.prodMk guesses).mono ?_
  simp only [len_bits, Fintype.card_fin]
  nlinarith [Nat.zero_le (m * k)]

/-- **A toss** is one run of the experiment, on an input that costs 1.5 · 10^11 to prepare. -/
theorem procedure_toss (dim : Dimensions n k L e g J m N) {E : (Fin (n + L) → Str k) → Law Bool} {run : Cost}
    (hE : Procedure E run) :
    Procedure (fun p : TossData J m (k + e) => toss 27 E p.1 p.2.1 p.2.2) (.ofTime (15 * 10 ^ 10) + run) := by
  let X := TossData J m (k + e)
  have refreshed := (Samples.uniform (α := X) (Fin e → Str k)).map
    (((computes_refresh dim).comp_proj (g := fun p : X × (Fin e → Str k) => (p.1.1, p.2)) (by is_proj)).prodMk
      (wires fun p : X × (Fin e → Str k) => p.1.2).computes)
  have asked := (Samples.uniform (α := TossData J m k) (Str k)).bind ((samples_keyFrom dim).comp hasCirc_question.computes)
  have input := (refreshed.bind (asked.comp_proj IsProj.id.snd)).mono (u := 15 * 10 ^ 10) (by
    simp only [len_fun, len_F2, Fintype.card_fin, dim.rows, dim.k_eq, dim.e_eq]
    norm_num)
  exact input.procedure.bind (hE.comp_proj IsProj.id.snd)

end ConstantNoise.Decoding
