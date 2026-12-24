import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Boolean.GateSets

/-! `HasCirc` counts the gates of a `Circuit` over the full binary basis. -/

noncomputable section

namespace Complexity

variable {ι κ : Type} {s : ℕ}

/-- A list of gates is a circuit. -/
theorem Gates.mapInSize (C : Gates ι κ s) :
    MapInSize .binary (fun x k => F2.toBool (C.run (fun i => F2.ofBool (x i)) k)) s := by
  let source (g : Fin s) (v : ι ⊕ F2 ⊕ Fin s) : ι ⊕ Bool ⊕ Fin s :=
    v.map id (Sum.elim (fun c => .inl (F2.toBool c)) fun g' => if g' < g then .inr g' else .inl false)
  let val (x : ι → Bool) (g : Fin s) := F2.toBool (C.value (fun i => F2.ofBool (x i)) g)
  have reads (x g v) : F2.ofBool ((source g v).elim x (Sum.elim id (val x))) =
      Gates.read (fun i => F2.ofBool (x i)) (C.value fun i => F2.ofBool (x i)) g v := by
    rcases v with i | c | g'
    · rfl
    · exact F2.ofBool_toBool c
    · by_cases h : g' < g <;> simp [source, val, Gates.read, h, show F2.ofBool false = 0 from rfl]
  have below (g v u) (h : source g v = .inr (.inr u)) : u < g := by
    rcases v with i | c | g'
    · cases h
    · cases h
    · by_cases lt : g' < g <;> simp [source, lt] at h
      exact h ▸ lt
  obtain ⟨D, e, size, gate, -, -, eval⟩ := Circuit.exists_of_graph (ι := ι) (κ := κ)
    (fun g => ⟨2, fun y => F2.toBool (C.op g (F2.ofBool (y 0)) (F2.ofBool (y 1)))⟩)
    (fun g (a : Fin 2) => source g (if a = 0 then C.left g else C.right g))
    (fun k => (C.out k).map id (Sum.map F2.toBool id)) Fin.val (fun g _ u => below g _ u) val fun x g =>
      congrArg F2.toBool ((C.value_eq _ g).trans (congrArg₂ (C.op g) (reads x g _).symm (reads x g _).symm))
  refine ⟨D, fun j => by rw [gate]; exact le_refl 2, by simp [size], eval.trans ?_⟩
  funext x k
  rw [Gates.run_apply]
  rcases C.out k with i | c | g <;> simp [val]

variable [Finite ι] [Finite κ]

theorem MapInSize.hasCirc {F : (ι → Bool) → κ → Bool} (h : MapInSize .binary F s) : HasCirc F s := by
  obtain ⟨C, binary, size, rfl⟩ := h
  have reads (w : Source ι C.size) : IsProj fun p : (ι → Bool) × (Fin C.size → Bool) => w.value p.1 p.2 := by
    cases w with
    | input i => exact (IsProj.apply i).comp IsProj.id.fst
    | const b => exact IsProj.const b
    | gate j => exact (IsProj.apply j).comp IsProj.id.snd
  have values : HasCirc C.value (Fintype.card (Fin C.size) * 1) := by
    refine HasCirc.rank Fin.val (step := fun j p => (C.gate j).fn fun a => (C.arg j a).value p.1 p.2) (fun j => ?_)
      (fun j x w w' same => congrArg _ (funext fun a => ?_)) C.value_eq
    · rcases GateSet.binary.cases (binary j) with ⟨b, hb⟩ | ⟨op, a, b, hop⟩
      · exact (IsProj.const b).hasCirc.congr fun _ => hb _
      · exact (((reads (C.arg j a)).hasCirc (s := 0)).boolOp op ((reads (C.arg j b)).hasCirc (s := 0))).congr fun _ => hop _
    · cases h : C.arg j a with
      | gate i => exact same i (C.acyclic j a i h)
      | _ => rfl
  exact ((values.share ((IsProj.pi fun k => reads (C.out k)).hasCirc (s := 0))).congr
    fun x => funext (C.eval_eq x)).mono (by simpa using size)

theorem hasCirc_iff_mapInSize {F : (ι → Bool) → κ → Bool} : HasCirc F s ↔ MapInSize .binary F s := by
  refine ⟨fun h => ?_, MapInSize.hasCirc⟩
  have inner : IsProj fun (x : ι → F2) i => F2.toBool (x i) := .pi fun i => (IsProj.apply i).toBool
  have outer : IsProj fun (y : κ → Bool) k => F2.ofBool (y k) := .pi fun k => (IsProj.apply k).ofBool
  obtain ⟨C, hC⟩ := hasCirc_iff_run.1 (outer.comp_circ (h.comp_proj inner))
  simpa [hC] using C.mapInSize

theorem hasCirc_iff_inSize {f : (ι → Bool) → Bool} : HasCirc f s ↔ InSize .binary f s :=
  ⟨fun h => hasCirc_iff_mapInSize.1 ((IsProj.pi (f := fun (b : Bool) (_ : Unit) => b) fun _ => .id).comp_circ h),
    fun h => (IsProj.apply (δ := fun _ : Unit => Bool) ()).comp_circ (MapInSize.hasCirc h)⟩

theorem InSize.hasCirc {f : (ι → Bool) → Bool} (h : InSize .binary f s) : HasCirc f s := hasCirc_iff_inSize.2 h

theorem HasCirc.inSize {f : (ι → Bool) → Bool} (h : HasCirc f s) : InSize .binary f s := hasCirc_iff_inSize.1 h

end Complexity
