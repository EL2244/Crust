import QuantumSponge.Circuit.Route

/-! # Steps 2 and 4: the value of the path found

The simulator's own bits for that path are taken out of the list, used as a control in the Hadamard basis, and put back. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset Matrix Shared.Quantum Function
variable [Family] {X α L : Parameters → Type} [∀ p, Bits (α p)] {e : ∀ p, X p → α p}

/-- A reading whose value is a part of a hash plus something cheap. -/
theorem Local.read {q : ℕ} [Short α] [∀ p, Bits (L p)] [∀ p, Fintype (L p)] [∀ p, DecidableEq (L p)] [Short L]
    {U : ∀ p, X p → Op (L p)} {h : ∀ p : Parameters, Hash Message → X p → p.State} {g : ∀ p : Parameters, X p → L p → p.State}
    (hU : Local 0 e fun p _ => U p) (hh : Local q e fun p H x => basisMap (· + h p H x))
    (hg : Cheap (withRegister e L) fun p x => g p x.1 x.2) : Local q e fun p H x => readOp (U p x) fun l => h p H x + g p x l := by
  have both := cheap_register (e := e) (L := fun p : Parameters => p.State × L p)
  have unpack := hU.onRight (R := fun p : Parameters => p.State)
  have own : Local 0 e fun p _ x => basisMap fun l : p.State × L p => (l.1 + g p x l.2, l.2) :=
    .involution ((both.fst.add narrow_state.affordable ((cheap_context.pair both.snd).trans
      (hg.comap fun p (x : X p × p.State × L p) => (x.1, x.2.2)))).pair both.snd)
      fun _ _ _ => by simp only [add_assoc, ZModModule.add_self, add_zero]
  have whole := (unpack.mul (own.mul hh.onLeft)).mul unpack
  rw [Nat.zero_add] at whole
  refine whole.congr fun p H x => ?_
  rw [readOp, ← basisMap_id (ι := L p), basisMap_prod, basisMap_mul_basisMap]
  simp only [comp_def, Prod.map, id, add_assoc]

section
variable {p : Parameters} {t : ℕ} (H : Hash Message) (z : p.Point) (μ : p.Records)

/-- The root has no registers. -/
def openHidden (q : Path p.r) : Op p.State := hadamardOn (if q = [] then 0 else 1)

theorem openHidden_nil : openHidden ([] : Path p.r) = 1 := by rw [openHidden, ite_eq_left rfl, hadamardOn_zero]

theorem openHidden_of_ne {q : Path p.r} (h : q ≠ []) : openHidden q = hadamardWord _ := by rw [openHidden, ite_eq_right h, hadamardOn_one]

theorem value_nil (y : p.State) : p.scheme.value H [] y = y := by
  have : p.scheme.owner [] = none :=
    Option.eq_none_iff_forall_ne_some.2 fun _ h => p.scheme.path_ne_nil _ _ (p.scheme.owner_eq_some.1 h).2
  funext i
  rw [Scheme.value, Scheme.hashBit, this]
  rfl

/-- The memory without the simulator's own bits for the path found. -/
def withoutHidden : p.Records := (update μ.1 (foundPath z μ) (0, (μ.1 (foundPath z μ)).2), μ.2)

theorem fits_withoutHidden (fits : p.scheme.Fits t μ) : p.scheme.Fits t (withoutHidden z μ) :=
  fits_of_erased fits le_rfl (fun k blank => by rcases eq_or_ne k (foundPath z μ) with rfl | ne <;> simp [withoutHidden, *])
    (Subset.refl μ.2)

theorem foundPath_update (q : Path p.r) (h : p.State) : foundPath z (update μ.1 q (h, (μ.1 q).2), μ.2) = foundPath z μ := by
  have same (k) : (update μ.1 q (h, (μ.1 q).2) k).2 = (μ.1 k).2 := by by_cases eq : k = q <;> simp [eq]
  simp only [foundPath, Scheme.found, same]

theorem foundPath_withoutHidden : foundPath z (withoutHidden z μ) = foundPath z μ := foundPath_update z μ _ _

theorem row_fetch_eq (fits : p.scheme.Fits t μ) (T : p.Records → Ket (p.State × p.State)) (y : p.State) :
    p.scheme.row t (p.scheme.fetch H (p.scheme.found z μ)) (fun y' ν => T (withoutHidden z ν) (y', (ν.1 (foundPath z ν)).1)) y μ =
      (T (withoutHidden z μ) ᵥ* readOp (openHidden (foundPath z μ)) (p.scheme.value H (foundPath z μ))) (y, (μ.1 (foundPath z μ)).1) := by
  rw [vecMul_readOp]
  by_cases root : foundPath z μ = []
  · have idle : p.scheme.fetch H (p.scheme.found z μ) = addConstant 0 := by
      unfold foundPath at root
      rcases h : p.scheme.found z μ with _ | _ | _ <;> first | rfl | simp [h] at root
    rw [idle, Scheme.row_addConstant fits, root, openHidden_nil, through_one, value_nil, (tree_of_fits fits).2.2.2]
  · obtain ⟨a, q, found⟩ : ∃ a q, p.scheme.found z μ = some (a :: q) := by
      unfold foundPath at root
      rcases h : p.scheme.found z μ with _ | _ | _ <;> first | exact ⟨_, _, rfl⟩ | simp [h] at root
    have path : foundPath z μ = a :: q := by rw [foundPath, found]; rfl
    rw [openHidden_of_ne root, found, Scheme.fetch,
      Scheme.row_atPath (fits.update_prefix found (List.prefix_refl _) (List.cons_ne_nil _ _)), through_kronecker_one]
    simp only [withoutHidden, foundPath_update, path, update_self, update_idem]

end

omit [Family] in
theorem vecMul_fetchStep {Φ Z M Ω G Msg A : Type} {b t : ℕ} (C : Scheme Φ Z M Ω G Msg b) [Fintype Ω] [DecidableEq Ω] [Fintype G]
    [DecidableEq G] [Fintype A] [DecidableEq A] [Finite M] [Fintype Z] [DecidableEq Z]
    (H : Hash Msg) {F : Ket (((Z × A) × Word b) × C.Memory t)}
    (T : Word b → Records M Ω G b → ℂ) {q : Z × A} (y : Word b) (μ : C.Memory t) (same : ∀ y ν, F ((q, y), ν) = T y ν) :
    (F ᵥ* C.fetchStep H t) ((q, y), μ) = C.row t (C.fetch H (C.found q.1 μ)) T y μ := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_eq_single q (fun _ _ ne => by simp [Scheme.fetchStep, ne]) (by simp)]
  simp only [same, Scheme.fetchStep, of_apply, ite_true, Scheme.row]

theorem Locates.openHidden [Short α] {T : ∀ p : Parameters, X p → Finset (Path p.r)} {q : ∀ p : Parameters, X p → Path p.r}
    (h : Locates e T q) : Local 0 e fun p _ x => openHidden (q p x) :=
  .hadamardOn narrow_state.affordable (h.isRoot.choose narrow_state (.const fun _ => 0) (.const fun _ => 1))

/-- Two memories that differ only in the simulator's own bits for the path found. -/
theorem Knows.setHidden {n : Parameters → ℕ} [stage : Stage n] {μ ν : ∀ p : Parameters, X p → p.Records}
    {z : ∀ p : Parameters, X p → p.Point} {h : ∀ p : Parameters, X p → p.State}
    (K : Knows e μ) (hz : Cheap e z) (hh : Cheap e h) (fits : ∀ (p : Parameters) x, p.scheme.Fits (n p) (ν p x))
    (eq : ∀ p x, (update (μ p x).1 (foundPath (z p x) (μ p x)) (h p x, ((μ p x).1 (foundPath (z p x) (μ p x))).2), (μ p x).2) = ν p x) :
    Knows e ν := by
  obtain rfl : _ = ν := funext fun p => funext (eq p)
  have found := (K.found hz).1
  refine ⟨K.cells.write found (fun _ _ _ ne => (update_of_ne ne _ _).symm) (fun p x => ?_) (fun p x => (tree_of_fits (fits p x)).1)
    (fun p x => (tree_of_fits (fits p x)).2.1.trans (by have := stage.le p; show _ ≤ p.t + 3; omega))
    ((hh.scalar narrow_state).congr fun _ _ _ => by simp only [update_self])
    ((K.cells.readLabel found).congr fun _ _ _ => by simp only [update_self]), K.entries⟩
  have live := live_foundPath (z p x)
    (update (μ p x).1 (foundPath (z p x) (μ p x)) (h p x, ((μ p x).1 (foundPath (z p x) (μ p x))).2), (μ p x).2)
  rw [foundPath_update] at live
  exact live.prefix (List.dropLast_prefix _)

variable (n : Parameters → ℕ) [Stage n]

/-- Adds the value of the path found to a word, with the simulator's own bits for that path in a second word. -/
theorem local_fetch : Local Family.size (registerCode n) fun p H (x : Registers n p) =>
    readOp (openHidden (foundPath x.point x.memory)) (p.scheme.value H (foundPath x.point x.memory)) := by
  have all := sees_all n
  have found := (all.memory.found all.point).1
  have spelled := all.memory.spell (n := n) (fun _ x => x.fits) found
  have reading := Local.read (g := fun p (x : Registers n p) => p.scheme.value 0 (foundPath x.point x.memory))
    found.openHidden spelled.addHash (spelled.ownBits (fun p (x : Registers n p × p.State) => x.1) cheap_context cheap_register)
  exact reading.congr fun p H x => congrArg (readOp _) (funext fun l => (p.value_eq_add H _ l).symm)

/-- The memory without those bits, and beside it the work register and the bits. -/
def hiddenApart (p : Parameters) (x : Registers n p) : Registers n p × p.State × p.State :=
  ((((x.point, x.response), 0), ⟨withoutHidden x.point x.memory, fits_withoutHidden _ _ x.fits⟩),
    x.work, (x.memory.1 (foundPath x.point x.memory)).1)

theorem cheap_hiddenApart :
    Interchangeable (registerCode n) fun p x => (registerCode n p (hiddenApart n p x).1, (hiddenApart n p x).2) where
  there := by
    have all := sees_all n
    have rest := all.memory.setHidden (n := n) (ν := fun p x => withoutHidden x.point x.memory) all.point (.const fun _ => 0)
      (fun _ x => fits_withoutHidden _ _ x.fits) fun _ _ => rfl
    have bits := all.memory.cells.readHidden (all.memory.found all.point).1
    have kept : Sees (registerCode n) fun p x => (hiddenApart n p x).1 := ⟨all.point, all.response, .const fun _ => 0, rest⟩
    exact kept.code.pair (all.work.pair bits)
  back := by
    have parts := Cheap.refl (e := fun p x => (registerCode n p (hiddenApart n p x).1, (hiddenApart n p x).2))
    have kept := parts.fst.sees fun p x => (hiddenApart n p x).1
    have whole := kept.memory.setHidden (n := n) (ν := fun _ x => x.memory) kept.point parts.snd.snd (fun _ x => x.fits) fun p x => by
      simp only [hiddenApart, Registers.point, Registers.memory, foundPath_withoutHidden]
      simp only [withoutHidden, update_self, update_idem, Prod.mk.eta, update_eq_self]
    exact Sees.code (f := fun _ x => x) ⟨kept.point, kept.response, parts.snd.fst, whole⟩

/-- Steps 2 and 4 are circuits of quasi-linear size with one query to each hash function. -/
theorem fast_fetch : Fast Family.size (registerCode n) (registerCode n) fun p H T => T ᵥ* p.scheme.fetchStep H (n p) := by
  refine (local_fetch n).fast.recoded (hiddenApart n) (hiddenApart n) (cheap_hiddenApart n) (cheap_hiddenApart n)
    fun p H T ⟨⟨q, y⟩, μ⟩ => ?_
  obtain ⟨G, hG⟩ : ∃ G : p.Records → Ket (p.State × p.State), ∀ ν l, T (((q, 0), ν), l) = G ν.val l :=
    ⟨extend Subtype.val (fun ν l => T (((q, 0), ν), l)) 0, fun ν l => by rw [Subtype.val_injective.extend_apply]⟩
  rw [vecMul_fetchStep p.scheme H (fun y' ν => G (withoutHidden q.1 ν) (y', (ν.1 (foundPath q.1 ν)).1)) y μ
    (fun _ _ => by simp only [hiddenApart, Registers.point, Registers.response, Registers.work, Registers.memory, hG]),
    row_fetch_eq H q.1 μ.val μ.2 G y]
  simp only [hiddenApart, Registers.point, Registers.response, Registers.work, Registers.memory, hG, foundPath_withoutHidden]

end QuantumSponge.Circuit
