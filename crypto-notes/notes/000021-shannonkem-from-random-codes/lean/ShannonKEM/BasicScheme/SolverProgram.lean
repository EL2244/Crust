import ShannonKEM.Background.Circuits.BinaryComparison
import ShannonKEM.BasicScheme.Elimination
import ShannonKEM.BasicScheme.Hybrid
/-!
# The solver is a program

For fixed coins, a trial takes one elimination, one product of matrices and one run of the distinguisher.
The counts and the last linear system cost less than another elimination for each trial.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Sum Bridge
open Solver (combine combine_apply ones)
variable {D : Dimensions} {X Ω : Type} {W : Wires X} {c N : ℕ}

abbrev Dimensions.gauss (D : Dimensions) := elimination D.k (Fin D.ℓA ⊕ Fin D.c)

/-- The distinguishers of cost `c` with fixed coins. -/
abbrev Distinguisher (D : Dimensions) (c : ℕ) : Type :=
  {f : D.Sample → Bits Unit // Computable c (vec entriesOf) unused f}

/-- **The solver.** Run `N` trials for each block, keep the blocks in which fewer than `θ` of them accept,
and solve the linear system on their columns. -/
def solver (block : D.Column → Fin (2 * D.t)) (θ : ℕ) (ω : Fin N → Coins D (Distinguisher D c))
    (H : D.Column → Bits D.Check) (s : Bits D.Check) : D.Secret :=
  solve (fun j => Keeps D.gauss (fun f M => f.1 M () = 1) block θ ω H s (block j)) H s

section
variable (hD : D.Admissible) {H : X → D.Column → Bits D.Check} {s : X → Bits D.Check}
  (hH : HasM W H) (hs : HasV W s)
include hD hH hs

theorem sample_cost (ω : Coins D Ω) (block B) :
    Cost (14 * D.n ^ 3 + 6 * D.n ^ 3) W (vec fun x => entriesOf (ω.sample D.gauss block B (H x) (s x))) := by
  have sizes := hD.sizes
  let H' x := resample (block · = B) ω.fresh (H x) ∘ ω.π.symm
  have permuted : HasM W H' := fun j i => by
    simp only [H', Function.comp_apply, resample]; split_ifs; exacts [Has.const _, hH _ i]
  let M x : Fin D.k ⊕ Option (Fin D.k) → Bits D.Check := H' x ∘ inl ⧺ fun o => o.elim (s x) (H' x ∘ inr)
  have hM : HasM W M := fun | inl _ => permuted _ | inr (some _) => permuted _ | inr none => hs
  refine ((ShannonKEM.Step.cost exchange exchange_cost inl hM (List.finRange D.k)).le ?_).bind
    fun V _ new => ?_
  · simp only [List.length_finRange, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    calc _ ≤ D.n * (D.n * (3 * D.n) + D.n * (3 * D.n) + 2 * D.n * (4 * D.n)) := by
          refine Nat.mul_le_mul ?_ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ?_ ?_)
            (Nat.mul_le_mul ?_ ?_)) (Nat.mul_le_mul ?_ ?_)) <;> omega
      _ = _ := by ring
  obtain ⟨R, hR, same⟩ : ∃ R : X → Option (Fin D.k) → Bits D.Check, HasM V R ∧
      ∀ x o, ω.sample D.gauss block B (H x) (s x) o =
        (R x o ∘ inl ⧺ R x o ∘ inr ∘ inl) + combine (R x o ∘ inr ∘ inr) ω.combinations :=
    ⟨fun x o => exchange.G (M x ∘ inl) (List.finRange D.k) (M x (inr o)),
      fun o => hasM new (inr o), fun _ _ => rfl⟩
  have entry (o i) :
      C1 (0 + Nat.card (Fin D.c) * 2 + 1) V fun x => ω.sample D.gauss block B (H x) (s x) o i := by
    simp only [same, Pi.add_apply, combine_apply]
    exact C1.op (· + ·) (Has.c1 (by cases i <;> exact hR o _))
      (C1.dot (x := fun _ g => ω.combinations g i) (fun _ => Has.const _) fun g => hR o (inr (inr g)))
  refine (Cost.vec fun p : _ × _ => entry p.1 p.2).le ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  calc _ ≤ 2 * D.n * D.n * (3 * D.n) := by refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_ <;> omega
    _ = _ := by ring

theorem solve_cost {kept : X → D.Column → Prop} (hk : ∀ j, Has W fun x => bit (kept x j)) :
    Cost (4 * D.n ^ 3 + 14 * D.n ^ 3) W (vec fun x => solve (kept x) (H x) (s x)) := by
  have sizes := hD.sizes
  have entry : ∀ o i, C1 1 W fun x => system (kept x) (H x) (s x) o i
    | none, inl i => (hs i).c1
    | none, inr _ => (Has.const 0).c1
    | some j, inl i => Has.op (· * ·) (hk j) (hH j i)
    | some j, inr l => Has.op (· * ·) (hk j) (Has.const (unit l j))
  refine ((Cost.ent entry).le ?_).bind fun V _ new =>
    ((ShannonKEM.Step.cost slv slv_cost some (hasM new) (elements D.Column)).out
      (HasV.vec fun j => .inl ⟨none, inr j, rfl⟩)).le ?_
  · simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    calc _ ≤ 2 * D.n * (2 * D.n * D.n) := by refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_) <;> omega
      _ = _ := by ring
  · rw [length_elements]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    calc _ ≤ D.n * (D.n * (2 * D.n) + 2 * D.n * (6 * D.n)) := by
          refine Nat.mul_le_mul ?_ (Nat.add_le_add (Nat.mul_le_mul ?_ ?_) (Nat.mul_le_mul ?_ ?_)) <;> omega
      _ = _ := by ring

/-- The solver makes `2 t N` runs, with an overhead of `50 n³` for each. -/
theorem solver_cost (block) {θ : ℕ} (ω : Fin N → Coins D (Distinguisher D c)) (hθ : θ ≤ N)
    (hN : 0 < N ∧ N < 2 ^ D.n) :
    Computable (2 * D.t * N * (c + 50 * D.n ^ 3)) W unused fun x => solver block θ ω (H x) (s x) := by
  classical
  let accepted B (i : Fin N) x := (ω i).distinguisher.1 ((ω i).sample D.gauss block B (H x) (s x)) () = 1
  have runs := Computable.each (W := W) (b := fun x (p : Fin (2 * D.t) × Fin N) => bit (accepted p.1 p.2 x))
    (c := 14 * D.n ^ 3 + 6 * D.n ^ 3 + c) fun ⟨B, i⟩ => by
      have isBit (a : Bit) : bit (a = 1) = a := by rcases Solver.bit_cases a with rfl | rfl <;> simp [bit]
      simp only [accepted, isBit]
      exact .gates (sample_cost hD hH hs (ω i) block B)
        ((ω i).distinguisher.2.comp _ fun p => .inl (.inr ⟨p, rfl⟩))
  let V := both W (vec fun x (p : Fin (2 * D.t) × Fin N) => bit (accepted p.1 p.2 x))
  let keeps x := Keeps D.gauss (fun (f : Distinguisher D c) M => f.1 M () = 1) block θ ω (H x) (s x)
  have verdict (B) : B1 (N * (0 + D.n * 2) + D.n * 4) V fun x => keeps x B :=
    (cnv (L := D.n) (c := 0) N (accepted B) fun i => Has.c1 (.inl (.inr ⟨(B, i), rfl⟩))).bind fun V' _ new =>
      (ltv D.n _ (fun _ => θ) (fun _ => False) V' (hasV new) (fun _ => Has.const _)
        (fun x => ⟨(Counting.cn_le _).trans_lt hN.2, hθ.trans_lt hN.2⟩) (Has.const _)).congr fun x => by
          simp only [and_false, or_false, Counting.cn, card_filter_eq_card_subtype, keeps, Keeps,
            count, accepted]
  have rest := (Cost.vec (v := fun x B => bit (keeps x B)) verdict).bind fun V' up new =>
    solve_cost hD (kept := fun x j => keeps x (block j)) (fun j i => up (hH j i).old) (fun i => up (hs i).old)
      fun j => hasV new (block j)
  refine (runs.bind (.gates (c := 0) rest (.out fun j => .inl (.inr ⟨j, rfl⟩)))).le ?_
  have cube : D.n ≤ D.n ^ 3 := Nat.le_self_pow (by decide) _
  have trials : 1 ≤ D.t * N := Nat.mul_pos hD.positive.1 hN.1
  simp only [Nat.card_fin, Fintype.card_prod, Fintype.card_fin]
  linarith [Nat.mul_le_mul_left (D.t * N) cube, Nat.mul_le_mul_right (D.n ^ 3) trials,
    Nat.mul_le_mul_left (D.t * D.n) (show 1 ≤ N from hN.1), Nat.zero_le (D.n ^ 3)]

end

/-- **Fixing the coins.** A cheap randomized solver that succeeds for every error vector refutes the
assumption. -/
theorem not_hard (hD : D.Admissible) (μ : Law Ω)
    {solver : Ω → (D.Column → Bits D.Check) → Bits D.Check → D.Secret} {bound : ℝ}
    (cost : ∀ ω {X : Type} {W : Wires X} {H s}, HasM W H → HasV W s →
      Computable c W unused fun x => solver ω (H x) (s x)) (cheap : ((c + 2 : ℕ) : ℝ) ≤ bound)
    (succeeds : ∀ e : D.Secret, (ones e).card = D.t →
      1 / 2 ≤ (unif _).ex fun H => μ.pr fun ω => solver ω H (combine e H) = e) :
    ¬ SD.IsHard ⟨D.n, D.r, D.t⟩ bound := by
  intro hard
  have sizes := hD.sizes
  let p : SD := ⟨D.n, D.r, D.t⟩
  let column : D.Column ≃ Fin D.n := Fintype.equivFinOfCardEq (by simp; omega)
  let row : D.Check ≃ Fin D.r := Fintype.equivFinOfCardEq (by simp [add_assoc])
  let answer ω (x : Bits p.Instance) : Bits (Fin D.n) :=
    solver ω (fun j i => x (inl (row i, column j))) (fun i => x (inr (row i))) ∘ column.symm
  have fails (ω) : p.success (fun x e => if answer ω x = e then 1 else 0) < 1 / 2 := by
    have : Computable (c + 0) (vec id) unused (answer ω) :=
      (cost ω (fun j i => .inl ⟨inl (row i, column j), rfl⟩) fun i => .inl ⟨inr (row i), rfl⟩).bind
        (.out fun j => .inl (.inr ⟨column.symm j, rfl⟩))
    obtain ⟨E, le, eval⟩ := this.to_program (inr (row (inl ⟨0, by omega⟩)))
    simpa only [eval] using hard E ((Nat.cast_le.2 le).trans cheap)
  obtain ⟨ω, best⟩ := μ.exists_ex_le fun ω => p.success fun x e => if answer ω x = e then 1 else 0
  refine absurd (best.trans_lt (fails ω)) (not_lt.2 ?_)
  have some : 0 < p.errors.card := by
    obtain ⟨s, hs⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset (Fin D.n))) (n := D.t)).2
      (by simp; omega)
    exact Finset.card_pos.2 ⟨indicator s, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hammingNorm_eq_card_ones _).trans <|
        (congrArg Finset.card (ones_indicator s)).trans (Finset.mem_powersetCard.1 hs).2⟩⟩
  simp only [SD.success, μ.ex_div_const, μ.ex_sum]
  rw [le_div_iff₀' (Nat.cast_pos.2 some), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => (succeeds (e ∘ column) ?_).trans_eq ?_
  · refine Eq.trans ?_ (Finset.mem_filter.1 he).2
    simp only [hammingNorm_eq_card_ones, Finset.card_filter]
    exact column.sum_comp fun j => if e j = 1 then 1 else 0
  rw [μ.ex_comm, Solver.ex_of_inverse (fun (H : Table (Fin D.r) (Fin D.n)) j i => H (row i) (column j))
    (fun H i j => H (column.symm j) (row.symm i)) (by simp) (by simp)]
  refine (unif _).ex_congr fun H => Eq.trans (μ.pr_congr fun ω => ?_) (μ.pr_eq _)
  have syndrome : combine (e ∘ column) (fun j i => H (row i) (column j)) = fun i => H (row i) ⬝ᵥ e :=
    funext fun i => by
      rw [combine_apply]; exact column.sum_comp fun j => H (row i) j * e j
  have moved (v : D.Secret) : v = e ∘ column ↔ v ∘ column.symm = e :=
    ⟨fun h => funext fun j => by simp [h], fun h => funext fun j => by simp [← h]⟩
  rw [syndrome]
  exact moved _

end ShannonKEM.KEM.Basic
