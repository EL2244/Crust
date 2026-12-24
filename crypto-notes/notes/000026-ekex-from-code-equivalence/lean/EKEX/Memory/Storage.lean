import EKEX.Definitions.Machines
import Shared.Quantum.Programs.Rewrites

/-! # Two ways for a circuit to hold a memory

A circuit cannot follow an address, so it has to visit all that it has stored.

- With classical addresses it keeps a log, with one entry for each access. Access number `t` scans `t` entries, and this is where the
  square comes from.
- A log would measure an address in superposition. So with quantum addresses the circuit keeps every cell, and fetches one through a
  binary tree of exchanges. -/

noncomputable section
namespace EKEX.RAM
open Complexity Function Shared.Quantum
variable [Model] {k t : ℕ} {I : Type}

/-- A way to store the memory after `t` accesses, whose measurements gave the outcomes `seen`. The first `t` accesses take
`gates t` gates, including 2¹² for the work on each fetched cell. -/
structure Storage (addressing : Addressing) (k : ℕ) (gates bits : ℕ → ℕ) : Type 1 where
  Store : ℕ → Type
  [register : ∀ t, Register (Store t)]
  len_eq : ∀ t, len (Store t) = bits t
  /-- The memories that can occur. -/
  Fits : ∀ {t}, (Fin t → Address k) → Memory k → Prop
  store : ∀ {t}, (Fin t → Address k) → Memory k → Store t
  faithful : ∀ {t} {seen seen' : Fin t → Address k} {m m'}, Fits seen m → Fits seen' m' → store seen m = store seen' m' →
    seen = seen' ∧ m = m'
  fits_update : ∀ {t} {seen : Fin t → Address k} {m}, Fits seen m → ∀ a v, Fits (Fin.cons (addressing.outcome a) seen) (update m a v)
  /-- The cell at `a` can be taken out, and any value `v` put back. -/
  fetch : ∀ {t} {I : Type} (seen : I → Fin t → Address k) (m : I → Memory k) (a : I → Address k) (v : I → Cell),
    (∀ p, Fits (seen p) (m p)) → ∃ (R : Type) (_ : Bits R) (rest : I → R) (c c' : ℝ), c + c' + 2 ^ 12 + gates t ≤ gates (t + 1) ∧
      Rewrites c (fun p => (a p, store (seen p) (m p))) (fun p => (m p (a p), rest p)) ∧
      Rewrites c' (fun p => (v p, rest p))
        fun p => (a p, store (Fin.cons (addressing.outcome (a p)) (seen p)) (update (m p) (a p) (v p)))

/-! ## The log -/

/-- The empty cell. -/
def empty : Cell := fun _ => false

/-- The cells in the log of the addresses `seen`, newest first. Only the newest entry for an address holds its cell. -/
def cells : ∀ {t}, (Fin t → Address k) → Memory k → Fin t → Cell
  | 0, _, _ => Fin.elim0
  | _ + 1, seen, m => Fin.cons (m (seen 0)) (cells (fun i => seen i.succ) (update m (seen 0) empty))

/-- Only the cells at the addresses `seen` are in use. -/
def Covers (seen : Fin t → Address k) (m : Memory k) : Prop := ∀ a, (∀ i, seen i ≠ a) → m a = empty

omit [Model] in
theorem exists_covers (m : Memory k) : ∃ seen : Fin m.used → Address k, Covers seen m :=
  let S := Finset.univ.filter fun a => m a ≠ fun _ => false
  ⟨fun i => S.equivFin.symm i, fun a ha => by_contra fun h =>
    ha (S.equivFin ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩⟩) (congrArg Subtype.val (S.equivFin.symm_apply_apply _))⟩

omit [Model] in
theorem Covers.older {seen : Fin (t + 1) → Address k} {m : Memory k} (h : Covers seen m) :
    Covers (fun i => seen i.succ) (update m (seen 0) empty) := fun a ha => by
  rcases eq_or_ne a (seen 0) with rfl | ne
  · exact update_self ..
  · rw [update_of_ne ne]; exact h a (Fin.cases ne.symm ha)

omit [Model] in
theorem cells_injective {seen : Fin t → Address k} {m m' : Memory k} (h : Covers seen m) (h' : Covers seen m')
    (e : cells seen m = cells seen m') : m = m' := by
  induction t generalizing m m' with
  | zero => exact funext fun a => (h a (·.elim0)).trans (h' a (·.elim0)).symm
  | succ t ih =>
    refine funext fun a => ?_
    rcases eq_or_ne a (seen 0) with rfl | ne
    · exact congrFun e 0
    · simpa only [update_of_ne ne] using congrFun (ih h.older h'.older (funext fun i => congrFun e i.succ)) a

/-- The bitwise difference between `a` and the newest of the addresses `seen`. -/
def offset : ∀ {t}, (Fin t → Address k) → Address k → Address k
  | 0, _, a => a
  | _ + 1, seen, a => fun i => a i ^^ seen 0 i

/-- The log holds each address as its difference from the one before. -/
def differences : ∀ {t}, (Fin t → Address k) → Fin t → Address k
  | 0, _ => Fin.elim0
  | _ + 1, seen => Fin.cons (offset (fun i => seen i.succ) (seen 0)) (differences fun i => seen i.succ)

omit [Model] in
theorem offset_xor (seen : Fin t → Address k) (a b : Address k) (i : Fin k) : (offset seen a i ^^ offset seen b i) = (a i ^^ b i) := by
  cases t with
  | zero => rfl
  | succ t => exact (by decide : ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y)) _ _ _

omit [Model] in
theorem differences_injective : Injective (differences (k := k) (t := t)) := by
  induction t with
  | zero => exact fun _ _ _ => funext (·.elim0)
  | succ t ih =>
    intro seen seen' e
    have older : (fun i : Fin t => seen i.succ) = fun i => seen' i.succ := ih (funext fun i => congrFun e i.succ)
    have newest : offset (fun i : Fin t => seen i.succ) (seen 0) = offset (fun i : Fin t => seen' i.succ) (seen' 0) := congrFun e 0
    refine funext (Fin.cases (funext fun i => ?_) (congrFun older))
    have := offset_xor (fun i : Fin t => seen i.succ) (seen 0) (seen' 0) i
    rw [newest, older] at this
    simpa using this

omit [Model] in
theorem tally_succ {α : Type} [Bits α] (x : I → Fin (t + 1) → α) (w : (I → Bool) → ℕ) :
    tally x w = tally (fun p => x p 0) w + tally (fun p (i : Fin t) => x p i.succ) w := by
  rw [tally_array, Fin.sum_univ_succ, tally_array (fun p (i : Fin t) => x p i.succ)]

/-- **The scan.** The differences are added to the address one by one, so that it is zero exactly at the entries that match. Each of
these is exchanged with a spare cell. The stale ones are empty, so the spare cell ends up with the newest. -/
theorem scan (seen : I → Fin t → Address k) (m : I → Memory k) (a : I → Address k) (h : ∀ p, Covers (seen p) (m p)) :
    Rewrites (t * (3 * k + 66)) (fun p => (a p, empty, differences (seen p), cells (seen p) (m p)))
      fun p => (offset (seen p) (a p), m p (a p), differences (seen p), cells (seen p) (update (m p) (a p) empty)) := by
  induction t generalizing m with
  | zero => exact ((Rewrites.shuffle fun _ => rfl).congr fun p => by rw [h p _ (·.elim0)]; rfl).mono (by simp)
  | succ t ih =>
    let before (p : I) (i : Fin t) := seen p i.succ
    let m' (p : I) := update (m p) (seen p 0) empty
    let last (p : I) := offset (before p) (seen p 0)
    let old (p : I) := (differences (before p), cells (before p) (update (m' p) (a p) empty))
    have older : Rewrites _ (fun p => (a p, empty, differences (seen p), cells (seen p) (m p)))
        fun p => ((last p, offset (before p) (a p)), m' p (a p), m p (seen p 0), old p) :=
      (ih before m' fun p => (h p).older).within (fun p => (last p, m p (seen p 0))) fun w => by
        simp only [tally_pair, tally_succ (t := t), cells, differences, Fin.cons_zero, Fin.cons_succ, m', old, last, before]
        constructor <;> ring
    have add : Rewrites _ (fun p => ((last p, offset (before p) (a p)), m' p (a p), m p (seen p 0), old p))
        fun p => ((last p, offset (seen p) (a p)), m' p (a p), m p (seen p 0), old p) :=
      ((Rewrites.xor last fun p => offset (before p) (a p)).congr (y' := fun p => (last p, offset (seen p) (a p)))
        fun p => congrArg _ (funext (offset_xor _ _ _))).within (fun p => (m' p (a p), m p (seen p 0), old p))
        fun w => ⟨tally_pair _ w, tally_pair _ w⟩
    have swap : Rewrites _ _ fun p => (offset (seen p) (a p), m p (a p), update (m p) (a p) empty (seen p 0)) :=
      (Rewrites.swapIf (hasCirc_decide.2 (hasCirc_eq_const fun _ : Fin k => false)) (fun p => offset (seen p) (a p))
        (fun p => m' p (a p)) fun p => m p (seen p 0)).congr fun p => by
        have zero : offset (seen p) (a p) = (fun _ => false) ↔ a p = seen p 0 := by simp [offset, funext_iff]
        simp only [zero]
        rcases eq_or_ne (a p) (seen p 0) with e | e
        · simp [m', e]
        · simp [m', e, e.symm]
    have comm (p : I) : update (update (m p) (a p) empty) (seen p 0) empty = update (m' p) (a p) empty :=
      funext fun b => by simp only [m', update_apply]; split_ifs <;> rfl
    refine ((older.trans add).trans (swap.within (fun p => (last p, old p)) fun w => ?_)).mono ?_
    · simp only [tally_pair, tally_succ (t := t), cells, differences, Fin.cons_zero, Fin.cons_succ, comm, old, last, before]
      constructor <;> ring
    · simp only [len_fun, len_bool, Fintype.card_fin]; push_cast; linarith

/-- With classical addresses, `t` accesses take about `(3k + 66) t² / 2` gates. -/
def logged (k c : ℕ) (hc : 3 * k + 66 ≤ 2 * c) :
    Storage .classical k (fun t => c * t ^ 2 + 2 ^ 13 * (k + 1) * t) fun t => t * (k + 64) where
  Store t := (Fin t → Address k) × (Fin t → Cell)
  len_eq t := by simp only [len_prod, len_fun, len_bool, Fintype.card_fin]; ring
  Fits := Covers
  store seen m := (differences seen, cells seen m)
  faithful h h' e := by
    obtain rfl := differences_injective (congrArg Prod.fst e)
    exact ⟨rfl, cells_injective h h' (congrArg Prod.snd e)⟩
  fits_update h a v b hb := (update_of_ne (hb 0).symm ..).trans (h b fun i => hb i.succ)
  fetch {t I} seen m a v h := by
    have spare := Rewrites.append (s := 0) (f := fun a : Address k => (a, empty)) (IsProj.id.prodMk (.const _)).hasCirc a
    have start : Rewrites _ (fun p => (a p, differences (seen p), cells (seen p) (m p)))
        fun p => (a p, a p, empty, differences (seen p), cells (seen p) (m p)) :=
      spare.within (fun p => (differences (seen p), cells (seen p) (m p))) fun w => by simp only [tally_pair, true_and]; omega
    refine ⟨_, inferInstance,
      fun p => (a p, offset (seen p) (a p), differences (seen p), cells (seen p) (update (m p) (a p) empty)), _, 0, ?_,
      start.trans ((scan seen m a h).within (fun p => a p) fun w => by simp only [tally_pair]; omega), .shuffle fun w => ?_⟩
    · have hc : (3 * k + 66 : ℝ) ≤ 2 * c := by exact_mod_cast hc
      simp only [len_prod, len_fun, len_bool, Fintype.card_fin]; push_cast
      nlinarith [k.cast_nonneg (α := ℝ), t.cast_nonneg (α := ℝ)]
    · simp only [tally_pair, tally_succ (t := t), cells, differences, Fin.cons_zero, Fin.cons_succ, Addressing.outcome, update_idem,
        update_self]
      ring

/-! ## The tree -/

/-- **The tree.** The first bit of the address decides whether the two halves of the memory change places, and so on. What is left
beside the fetched cell does not depend on that cell. -/
theorem tree (k : ℕ) : ∃ (R : Type) (_ : Bits R) (rest : Address k → Memory k → R), (∀ a m v, rest a (update m a v) = rest a m) ∧
    Rewrites (64 * 2 ^ k + 2 * k) (fun p : Address k × Memory k => (p.1, p.2)) fun p => (p.1, p.2 p.1, rest p.1 p.2) := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ => (), fun _ _ _ => rfl, (Rewrites.shuffle fun w => ?_).mono (by norm_num)⟩
    have one (p : Address 0 × Memory 0) : p.2 p.1 = p.2 default := congrArg _ (Subsingleton.elim _ _)
    have nothing : tally (fun _ : Address 0 × Memory 0 => ()) w = 0 := Finset.sum_eq_zero fun j => Empty.elim j
    simp only [tally_pair, one, nothing]
    rw [tally_array fun p : Address 0 × Memory 0 => p.2, Fintype.sum_eq_single default fun _ h => (h (Subsingleton.elim _ _)).elim]
    rfl
  | succ k ih =>
    obtain ⟨R, _, rest, free, fetch⟩ := ih
    let half (b : Bool) (m : Memory (k + 1)) : Memory k := fun a => m (Fin.cons b a)
    have halves (w) : tally (fun p : Address (k + 1) × Memory (k + 1) => p.2) w =
        tally (fun p : Address (k + 1) × Memory (k + 1) => half true p.2) w +
        tally (fun p : Address (k + 1) × Memory (k + 1) => half false p.2) w := by
      rw [tally_array, tally_array (fun p : Address (k + 1) × Memory (k + 1) => half true p.2),
        tally_array (fun p : Address (k + 1) × Memory (k + 1) => half false p.2),
        ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      rfl
    have address (w) : tally (fun p : Address (k + 1) × Memory (k + 1) => p.1) w =
        tally (fun p : Address (k + 1) × Memory (k + 1) => p.1 0) w +
        tally (fun p : Address (k + 1) × Memory (k + 1) => Fin.tail p.1) w := tally_succ _ w
    have swap : Rewrites _ _ fun p : Address (k + 1) × Memory (k + 1) => (p.1, half (p.1 0) p.2, half (!p.1 0) p.2) :=
      (Rewrites.swapIf (s := 0) (f := fun a : Address (k + 1) => a 0) (IsProj.apply 0).hasCirc (·.1) (half false ·.2)
        (half true ·.2)).congr fun p => by cases p.1 0 <;> rfl
    refine ⟨R × Memory k, inferInstance, fun a m => (rest (Fin.tail a) (half (a 0) m), half (!a 0) m), fun a m v => ?_,
      (((Rewrites.shuffle fun w => ?_).trans swap).trans ((fetch.comp fun p => (Fin.tail p.1, half (p.1 0) p.2)).within
        (fun p => (p.1 0, half (!p.1 0) p.2)) fun w => ?_)).mono ?_⟩
    · have iff (b : Bool) (x : Address k) : (Fin.cons b x : Address (k + 1)) = a ↔ b = a 0 ∧ x = Fin.tail a :=
        ⟨by rintro rfl; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact Fin.cons_self_tail a⟩
      refine Prod.ext ((congrArg _ (funext fun x => ?_)).trans (free _ (half (a 0) m) v)) (funext fun x => ?_) <;>
        simp [half, update_apply, iff]
    · simp only [tally_pair, halves]; omega
    · simp only [tally_pair, address, half, Fin.cons_self_tail]; omega
    · simp only [len_fun, len_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, pow_succ]; push_cast; linarith

/-- With quantum addresses, an access takes two gates for each qubit of the memory. -/
def whole (k : ℕ) : Storage .quantum k (fun t => (128 * 2 ^ k + 4 * k + 2 ^ 12) * t) fun _ => 2 ^ k * 64 where
  Store _ := Memory k
  len_eq _ := by simp only [len_fun, len_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  Fits seen _ := ∀ i, seen i = fun _ => false
  store _ m := m
  faithful h h' e := ⟨funext fun i => (h i).trans (h' i).symm, e⟩
  fits_update h _ _ := Fin.cases rfl h
  fetch {t I} _ m a v _ := by
    obtain ⟨R, _, rest, free, fetch⟩ := tree k
    have out (m : I → Memory k) : Rewrites _ (fun p => (a p, m p)) fun p => (m p (a p), a p, rest (a p) (m p)) :=
      (fetch.comp fun p => (a p, m p)).trans (.shuffle fun w => by simp only [tally_pair]; omega)
    have back := (out fun p => update (m p) (a p) (v p)).symm
    simp only [update_self, free] at back
    exact ⟨_, _, _, _, _, by push_cast; linarith, out m, back⟩

end EKEX.RAM
