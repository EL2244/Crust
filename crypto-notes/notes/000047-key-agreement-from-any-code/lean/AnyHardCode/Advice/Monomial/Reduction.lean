import AnyHardCode.Advice.Descent
import AnyHardCode.Advice.Monomial.Circuits

/-! # From masks to the descent, and back

One circuit writes two objects down as the descent expects them, and another turns its answer into a mask. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv PermGroups Shared
open scoped RightActions

/-- The question for a pair of strings: the action, the first string, and the second as an object of the induced action. -/
def StringAction.question (A : StringAction) (w : ℕ) (p : Str A.w × Str A.w) : Str w :=
  codeBits w ((⟨A, p.1⟩ : Σ A : StringAction, Str A.w), (1 : Perm (Fin A.ν)), p.2)

theorem SolvedBy.answer {i : Instance} {w : ℕ} {f : Str w → Str w} {g : Perm (Fin i.1.ν)}
    (solved : SolvedBy Instance.setting i f) (mem : g ∈ i.1.G) : ∃ h ∈ i.1.G,
      i.1.act.run (h, i.2.1) = i.1.act.run (g, i.2.1) ∧ f (i.1.question w (i.2.1, i.1.act.run (g, i.2.1))) = codeBits w h := by
  obtain ⟨h, found, same, output⟩ := solved g mem
  have code : enc ((⟨i.1, i.2.1⟩ : Σ A : StringAction, Str A.w), (1 : Perm (Fin i.1.ν)), i.1.act.run (g, i.2.1)) =
      enc (⟨i, g • i.origin⟩ : Σ i : Instance, i.Orbit) :=
    congrArg₂ Complexity.Tree.node rfl (congrArg enc (Instance.smul_origin mem).symm)
  exact ⟨h, found, (Instance.smul_origin_eq_iff found mem).1 same,
    (congrArg (fun t : Complexity.Tree => f (firstBits w t.word)) code).trans output⟩

/-- Objects are not much longer than their setting. -/
theorem exists_short {I : Type} [Coded I] {S : I → Setting} (hS : Setting.Efficient enc S) :
    ∃ w, PBound enc w ∧ ∀ i, Short S i (w i) :=
  (PBound.size.exists_forall_le hS.objects).imp fun _ => .imp_right fun le i y => (codeLength_eq _).trans_le (le ⟨i, y⟩)

/-- Questions and answers have polynomial length `w`, and small circuits write the questions. -/
theorem exists_width {α : Type} {e : α → Tree} {A : α → StringAction} (hA : PTime e A) :
    ∃ w s, PTime e w ∧ PBound e s ∧ (∀ a, 4 ≤ w a) ∧ (∀ a x, Short Instance.setting ⟨A a, x⟩ (w a)) ∧
      (∀ a (h : Perm (Fin (A a).ν)), codeLength h ≤ w a) ∧ ∀ a, HasCirc ((A a).question (w a)) (s a) := by
  have points : PTime e fun a => (A a).ν := PTree.fst hA
  have width : PTime e fun a => (A a).w := (PTree.snd hA).fst
  have instances : PTime (ext e fun a => {x // (A a).IsObject x}) fun p => (⟨A p.1, p.2⟩ : Instance) := by ptime
  obtain ⟨c, hc, short⟩ := exists_short Instance.efficient_setting
  obtain ⟨u, hu, questions⟩ := (hc.pull _ instances).exists_forall_le (by ptime)
  obtain ⟨v, hv, answers⟩ := exists_codeLength_le (Bounded.permutations (.fin points))
  obtain ⟨w, hw, le⟩ := ((hu.add hv.pbound).add (.const 4)).exists_ptime
  obtain ⟨s, hs, size⟩ := PTime.hasCirc (e := e) (f := fun a => (A a).question (w a)) (by polytime) (by ptime) (by ptime)
  exact ⟨w, s, hw, hs, fun a => le_of_add_le_right (le a),
    fun a x y => (short _ y).trans ((questions ⟨a, x⟩).trans (le_of_add_le_left (le_of_add_le_left (le a)))),
    fun a h => (answers a h).trans (le_of_add_le_right (le_of_add_le_left (le a))), size⟩

/-- Circuits of size `T` reduce the search problem of `X` to that of instances that are written with `w` bits. -/
structure Reduction (G X : Type) [Group G] [Bits G] [Bits X] [MulAction Gᵐᵒᵖ X] (w T : ℕ) where
  instanceOf : X → Instance
  ask : X × X → Str w
  read : Str w → G
  size_ask : HasCirc ask T
  size_read : HasCirc read T
  short : ∀ x, Short Instance.setting (instanceOf x) w
  solves : ∀ x f, SolvedBy Instance.setting (instanceOf x) f → ∀ g : G, x <• read (f (ask (x, x <• g))) = x <• g

/-- Every efficient action of the masks has such a reduction, of quasi-polynomial size. -/
theorem exists_reduction (F : Type) [Field F] [Finite F] [Bits F] [Faithful F] (b : ℕ) : ∃ q, QuasiPolyBounded q ∧
    ∀ (n : ℕ) (X : Type) [Bits X] [Faithful X] [MulAction (Mon F n)ᵐᵒᵖ X], EfficientAction (Mon F n) X (n ^ b) (quasiPoly b n) →
      ∃ w, 4 ≤ w ∧ w ≤ q n ∧ Nonempty (Reduction (Mon F n) X w (q n)) := by
  classical
  have := Fintype.ofFinite F
  let _ : Coded F := .ofFinite F
  let _ : Coded (Idx F) := .ofFinite _
  obtain ⟨e, q, programs, quasi, advice, length, action⟩ := exists_programs F b
  obtain ⟨w, s, hw, hs, four, short, answers, size_ask⟩ := exists_width action
  obtain ⟨N, hN, decodes⟩ := exists_netlist_on_codes (e := e)
    (f := fun a (h : Perm (Fin (Mon.degree F a.1))) => bits (Mon.ofPerm h⁻¹))
    (have masks := Mon.pspace (F := F) length.weaken; .bits masks.read masks.idx (by ptime)) (Mon.pspace length).idx hw answers
  obtain ⟨t, ht, size_read⟩ :=
    PTime.hasCirc (e := e) (f := fun a v => Mon.ofBits ((N a).run v)) (by ptime) (by ptime) (by ptime)
  obtain ⟨k, bound⟩ := (hw.pbound.add hs).add ht
  refine ⟨fun n => (q n + 1) ^ k, (quasi.add (.const 1)).pow (.const k), fun n X _ _ _ hX => ?_⟩
  obtain ⟨c, name, correct⟩ := exists_circuits hX
  have small : w ⟨n, c⟩ + s ⟨n, c⟩ + t ⟨n, c⟩ ≤ (q n + 1) ^ k := (bound _).trans (by grw [advice])
  have names := (correct.wires.comp IsProj.id.fst).prodMk (correct.wires.comp IsProj.id.snd)
  beta_reduce
  refine ⟨w ⟨n, c⟩, four _, by omega, ⟨fun x => ⟨c.action (programs ⟨n, c⟩), name x, correct.isObject _ x⟩, _, _,
    ((size_ask ⟨n, c⟩).comp_proj names).mono (by omega), (size_read ⟨n, c⟩).mono (by omega), fun _ => short ⟨n, c⟩ _,
    fun x f solved g => ?_⟩⟩
  obtain ⟨_, ⟨h, rfl⟩, same, output⟩ := solved.answer (g := Mon.toPerm g⁻¹) ⟨g⁻¹, rfl⟩
  simp only [correct.run_act, inv_inv] at same output
  simpa only [output, decodes, Mon.ofBits_bits, ← map_inv, Mon.ofPerm_toPerm] using correct.injective same

end AnyHardCode.Advice
