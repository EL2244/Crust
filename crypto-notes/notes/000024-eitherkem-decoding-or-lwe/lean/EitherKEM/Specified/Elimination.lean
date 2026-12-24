import EitherKEM.Specified.Search
/-!
# Gaussian elimination modulo 2, as a circuit

To write `b` as a combination of the columns `a 0, a 1, ...`, clear one row with the help of `a 0`, solve for the other
unknowns, and substitute back.
-/
noncomputable section
namespace EitherKEM.Specified
open Complexity Circuits Finset Matrix
variable {α ι : Type} [Wired α] [Fintype ι] {N : ℕ}

/-- A unit vector that points to the first 1 of a column, if there is one. -/
theorem finds_pivot (few : Fintype.card ι ≤ N) : Finds (fun a e : ι → F2 => (e ⬝ᵥ a) • a = a) (N * (N + 1)) := by
  classical
  let place (i : ι) := Fintype.equivFin ι i
  let first (a : ι → F2) (i : ι) := a i * ∏ j ∈ univ.filter (place · < place i), (1 - a j)
  refine ⟨first, hasCirc_table (fun i => ?_) few, fun a => ?_⟩
  · have wire (j : ι) : HasCirc (fun a : ι → F2 => a j) 0 := (isProj_at IsProj.id j).hasCirc
    refine ((wire i).mul (HasCirc.prod_unary _ (fun _ x => 1 - x) fun j _ => wire j)).mono ?_
    have := card_le_univ (univ.filter (place · < place i))
    omega
  by_cases zero : a = 0
  · simp [zero]
  obtain ⟨i, nonzero, least⟩ := exists_min_image (univ.filter (a · ≠ 0)) place
    ((Function.ne_iff.1 zero).imp fun i h => mem_filter.2 ⟨mem_univ i, h⟩)
  have one := F2.eq_one_of_ne_zero (mem_filter.1 nonzero).2
  have before (j : ι) (h : place j < place i) : a j = 0 :=
    by_contra fun ne => not_le.2 h (least j (mem_filter.2 ⟨mem_univ j, ne⟩))
  have others (j : ι) (other : j ≠ i) : first a j = 0 := by
    rcases lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne other) with earlier | later
    · exact mul_eq_zero_of_left (before j earlier) _
    · exact mul_eq_zero_of_right _ (prod_eq_zero (mem_filter.2 ⟨mem_univ i, later⟩) (by rw [one, sub_self]))
  have pivot : first a i = 1 := by
    simp only [first, one, one_mul]
    exact prod_eq_one fun j h => by rw [before j (mem_filter.1 h).2, sub_zero]
  change (∑ j, first a j * a j) • a = a
  rw [sum_eq_single i (fun j _ h => by rw [others j h, zero_mul]) (by simp), pivot, one, one_mul, one_smul]

/-- The gates for `m` unknowns and `N` equations. -/
def eliminationGates (m N : ℕ) : ℕ := m * N * (3 * m + N + 5)

theorem finds_combination (few : Fintype.card ι ≤ N) (m : ℕ) :
    ∀ {α : Type} [Wired α] {a : α → Fin m → ι → F2} {b : α → ι → F2}, IsProj a → IsProj b →
      Finds (fun x (z : Fin m → F2) => ∀ w : Fin m → F2, ∑ j, w j • a x j = b x → ∑ j, z j • a x j = b x)
        (eliminationGates m N) := by
  have length : len (ι → F2) ≤ N := by simpa using few
  have dot {X : Type} [Wired X] {e v : X → ι → F2} (he : IsProj e) (hv : IsProj v) :
      HasCirc (fun x => e x ⬝ᵥ v x) (2 * N) :=
    (HasCirc.sum univ fun i _ => IsProj.op (· * ·) (isProj_at he i) (isProj_at hv i)).mono (by simp; omega)
  induction m with
  | zero => exact fun _ _ => ⟨fun _ => 0, (IsProj.const _).hasCirc, by simp⟩
  | succ m ih =>
    intro α _ a b ha hb
    obtain ⟨pivot, circuit, points⟩ := finds_pivot few
    refine (Finds.store (t := (m + 1) * (4 * N) + eliminationGates m N + (m * (2 * N) + 3 * N))
      (circuit.comp_proj (isProj_at ha 0)) fun X _ e input stored => ?_).mono
      (le_of_eq (by simp only [eliminationGates]; ring))
    have column (j : Fin (m + 1)) : IsProj fun x => a (e x) j := isProj_at (ha.comp input) j
    -- Clear the row of the pivot.
    let clear (x : X) (v : ι → F2) := v - (pivot (a (e x) 0) ⬝ᵥ v) • a (e x) 0
    have cleared {v : X → ι → F2} (hv : IsProj v) : HasCirc (fun x => clear x (v x)) (4 * N) :=
      (((hv.hasCirc (s := 0)).add ((dot stored hv).smul ((column 0).hasCirc (s := 0)))).mono (by omega)).congr
        fun x => sub_eq_of_eq_add (LinearBits.add_add_cancel_right _ _).symm
    have linear (x : X) {k : ℕ} (w : Fin k → F2) (v : Fin k → ι → F2) :
        ∑ j, w j • clear x (v j) = clear x (∑ j, w j • v j) := by
      simp only [clear, smul_sub, sum_sub_distrib, dotProduct_sum, dotProduct_smul, sum_smul, smul_assoc]
    -- Solve for the other unknowns.
    obtain ⟨solve, solver, solves⟩ := ih (α := (Fin m → ι → F2) × (ι → F2)) IsProj.id.fst IsProj.id.snd
    have others := solver.comp ((hasCirc_table (v := fun x (j : Fin m) => clear x (a (e x) j.succ))
      (fun j => cleared (column j.succ)) (Fintype.card_fin m).le).prodMk (cleared (hb.comp input)))
    -- Substitute back.
    have remainder : HasCirc (fun y : X × (Fin m → F2) => b (e y.1) - ∑ j, y.2 j • a (e y.1) j.succ)
        (m * (2 * N) + N) := by
      have total := (HasCirc.sum univ fun (j : Fin m) _ => ((isProj_at IsProj.id.snd j).hasCirc (s := 0)).smul
        (((column j.succ).comp (IsProj.id (α := X × (Fin m → F2))).fst).hasCirc (s := 0))).mono
        (t := m * (2 * N)) (Nat.mul_le_mul (by simp) (by omega))
      exact (((((hb.comp input).comp IsProj.id.fst).hasCirc (s := 0)).add total).mono (by omega)).congr
        fun _ => sub_eq_of_eq_add (LinearBits.add_add_cancel_right _ _).symm
    have first := remainder.share (dot (stored.comp IsProj.id.fst.fst) IsProj.id.snd)
    refine ⟨_, (others.share (first.share ((IsProj.id.snd.cons IsProj.id.fst.snd).hasCirc (s := 0)))).mono
      (le_of_eq (by ring)), fun x w solution => ?_⟩
    have solved := solves (fun j => clear x (a (e x) j.succ), clear x (b (e x))) (fun j => w j.succ) (by
      rw [← solution, ← linear, Fin.sum_univ_succ, show clear x (a (e x) 0) = 0 from sub_eq_zero.2 (points _).symm,
        smul_zero, zero_add])
    simp only [linear] at solved
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_sub, sub_smul]
    rw [sub_add_comm]
    exact eq_sub_iff_add_eq.1 solved

/-- A preimage of `b` under an additive map, if there is one. -/
theorem finds_preimage {U : Type} [AddCommGroup U] [Wired U] [LinearBits U] (few : Fintype.card ι ≤ N)
    {f : α → U →+ (ι → F2)} {b : α → ι → F2} (hf : ∀ u, IsProj (f · u)) (hb : IsProj b) :
    Finds (fun x u => ∀ w, f x w = b x → f x u = b x) (eliminationGates (len U) N) := by
  let number : Idx U ≃ Fin (len U) := Fintype.equivFinOfCardEq card_idx
  let ofBits : (Fin (len U) → F2) →+ U :=
    .mk' (fun z => (bitsEquiv U).symm (z ∘ number)) fun _ _ => map_add (bitsEquiv U).symm _ _
  let unit (j : Fin (len U)) := ofBits fun i => if j = i then 1 else 0
  have expand (x : α) (z : Fin (len U) → F2) : f x (ofBits z) = ∑ j, z j • f x (unit j) :=
    (((f x).comp ofBits).toZModLinearMap 2).pi_apply_eq_sum_univ z
  have wired : IsProj ofBits := fun i => by
    simp only [ofBits, AddMonoidHom.mk'_apply, bit_bitsEquiv_symm]
    exact isProj_at (IsProj.id (α := Fin (len U) → F2)) (number i) ()
  obtain ⟨z, circuit, solves⟩ := finds_combination few (len U) (IsProj.pi fun j => hf (unit j)) hb
  refine ⟨_, wired.comp_circ circuit, fun x w solution => ?_⟩
  refine (expand x _).trans (solves x (fun j => bit (number.symm j) w) ?_)
  rw [← expand, ← solution]
  exact congrArg _ (Faithful.inj (funext fun i => by simp [bits, ofBits, bit_bitsEquiv_symm]))

end EitherKEM.Specified
