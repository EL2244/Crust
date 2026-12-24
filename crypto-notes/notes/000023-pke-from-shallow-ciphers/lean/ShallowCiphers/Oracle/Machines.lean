import ShallowCiphers.Oracle.Circuits
import Shared.Complexity.Classes.Oracle
import Shared.Cryptography.Efficient

/-! # From machines to circuits, relative to an oracle

The length of a question is not known in advance. So in each round the circuit asks about every prefix of the wires that hold
the question, and picks out the answer that the machine wanted. -/

noncomputable section
namespace ShallowCiphers.Oracle
open Complexity Cryptography

variable {O : Oracle} {α : Type} {e : α → Tree} {X Y : α → Type}
  [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]

/-- The answers to all the prefixes of a string. -/
def askPrefixes (O : Oracle) {B : ℕ} (y : Str B) : Str (B + 1) := fun l => O.ask l (resize B l y)

theorem hasCirc_askPrefixes (B : ℕ) : O.HasCirc (O.askPrefixes (B := B)) ((B + 1) * (B + 1)) := by
  simpa using HasCircWith.pi_const (G := O.gates) (f := O.askPrefixes (B := B)) (s := B + 1) fun l =>
    ((HasCirc.ask l).comp_proj isProj_resize).mono l.2

/-- One of these prefixes is the question. -/
theorem askPrefixes_getD {B : ℕ} {q : List F2} (short : q.length ≤ B) :
    (List.ofFn (O.askPrefixes fun j : Fin B => q.getD j 0)).getD q.length 0 = O.answer q := by
  have lt : q.length < B + 1 := by omega
  rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_ofFn]
  refine congrArg (O.ask q.length) (funext fun i => ?_)
  simp [resize_apply, i.2.trans_le short]

private theorem take_ofFn_getD {l : List F2} {R i : ℕ} (le : i ≤ l.length) (fits : l.length ≤ R) :
    (List.ofFn fun j : Fin R => l.getD j 0).take i = l.take i := by
  refine List.ext_getElem (by simp; omega) fun j lt _ => ?_
  have : j < l.length := by simp at lt; omega
  simp [this]

private theorem take_answers {A B : Type} (M : OracleAlgorithm A (List F2) F2 B) (x : A) {i j : ℕ} (le : i ≤ j) :
    (M.answers O.answer x j).take i = M.answers O.answer x i := by
  induction le with
  | refl => exact List.take_of_length_le (M.length_answers _ x i).le
  | step le ih => rwa [OracleAlgorithm.answers, List.take_append_of_le_length (by rwa [M.length_answers])]

/-- **A machine with the oracle has circuits of polynomial size with oracle gates.** -/
theorem hasCirc_of_oTime {f : ∀ a, X a → Y a} (hf : OTime (ext e X) (fun p => f p.1 p.2) fun _ => O.answer)
    (hX : PSpace e X) (shortX : Bounded e X) (hY : PSpace e Y) (readY : Recognized e Y) {y₀ : ∀ a, Y a} (hy : PTime e y₀) :
    ∃ T, PBound e T ∧ ∀ a, O.HasCirc (f a) (T a) := by
  have : Nonempty Tree := ⟨.nil⟩
  obtain ⟨M, hM, computes⟩ := OTime.exists_algorithm (x := ext e X) (Y := Tree) (f := fun p => enc (f p.1 p.2)) hf
  have rounds : PTime (ext e X) fun p => M.rounds (ext e X p) := hM.rounds.ptime.pull _ PTree.self
  obtain ⟨_, bound, le⟩ := rounds.pbound.exists_forall_le shortX
  obtain ⟨R, hR, le'⟩ := bound.exists_ptime
  have enough (a x) : M.rounds (ext e X ⟨a, x⟩) ≤ R a := (le ⟨a, x⟩).trans (le' a)
  have query : Efficient M.query := efficient_iff.2 (hM.query.ptime.pull (fun p : Σ _, _ => (p.1, p.2)) PTree.self)
  have output : Efficient M.output := efficient_iff.2 (hM.output.ptime.pull (fun p : Σ _, _ => (p.1, p.2)) PTree.self)
  -- The question in round i, from the input and the answers so far.
  let e' := ext e fun a => Fin (R a)
  let Z (a : Σ a, Fin (R a)) : Type := X a.1 × Str (R a.1)
  let question (a : Σ a, Fin (R a)) (z : Z a) : List F2 := M.query (ext e X ⟨a.1, z.1⟩) ((List.ofFn z.2).take a.2)
  have hR' : PTime e' fun a => R a.1 := hR.weaken
  have hZ : PSpace e' Z := (hX.pull _ ptree_ext).prod (.cube hR')
  have shortZ : Bounded e' Z := (shortX.pull _ ptree_ext).prod (by ptime)
  have input : PTime (ext e' Z) fun p => ext e X ⟨p.1.1, p.2.1⟩ := (PTree.self.fst.fst).node PTime.var.fst
  have asks : PTime (ext e' Z) fun p => question p.1 p.2 := query.call input (by ptime)
  obtain ⟨_, bound, le⟩ := asks.length.pbound.exists_forall_le shortZ
  obtain ⟨B, hB, le'⟩ := bound.exists_ptime
  have short (a z) : (question a z).length ≤ B a := (le ⟨a, z⟩).trans (le' a)
  obtain ⟨W, hW, write⟩ := PTime.hasCirc (e := e') (X := Z)
    (f := fun a z (j : Fin (B a)) => (question a z).getD j 0) (by ptime) hZ (.cube hB)
  obtain ⟨P, hP, pick⟩ := PTime.hasCirc (e := e') (X := fun a => Z a × Str (B a + 1))
    (f := fun a z (j : Fin (R a.1)) => if j = a.2 then (List.ofFn z.2).getD (question a z.1).length 0 else z.1.2 j)
    (by
      have := asks.pull (e' := ext e' fun a => Z a × Str (B a + 1)) (fun p => ⟨p.1, p.2.1⟩) (ptree_ext.node PTime.var.fst)
      ptime) (hZ.prod (.cube hB.succ)) (.cube hR')
  obtain ⟨S, hS, stepSize⟩ := ((hW.add (hB.succ.pbound.mul hB.succ.pbound)).add hP).exists_forall_le (Listed.fin hR).bounded
  obtain ⟨F, hF, finish⟩ := PTime.hasCirc (e := e) (X := fun a => X a × Str (R a))
    (f := fun a z => (ofCode (Y a) (M.output (ext e X ⟨a, z.1⟩)
      ((List.ofFn z.2).take (M.rounds (ext e X ⟨a, z.1⟩))))).getD (y₀ a))
    (by
      have input : PTime (ext e fun a => X a × Str (R a)) fun p => ext e X ⟨p.1, p.2.1⟩ := ptree_ext.node PTime.var.fst
      exact (PTime.ofCode (readY.pull _ ptree_ext)
        (output.call input (.take (hM.rounds.ptime.pull _ input) (by ptime)))).optionGetD hy.weaken)
    (hX.prod (.cube hR)) hY
  refine ⟨fun a => 0 + R a * S a + F a, ((PBound.const 0).add (hR.pbound.mul hS)).add hF, fun a => ?_⟩
  let state (i : ℕ) (x : X a) : Str (R a) := fun j => (M.answers O.answer (ext e X ⟨a, x⟩) i).getD j 0
  have answers : O.HasCirc (state (R a)) (0 + R a * S a) := by
    refine HasCirc.iterate (step := fun i z j => if h : i < R a then
      if j = ⟨i, h⟩ then O.answer (question ⟨a, i, h⟩ z) else z.2 j else 0) ?_ (fun i lt => ?_) fun i lt x => ?_
    · exact (IsProj.const 0).with
    · simp only [dite_eq_left lt]
      refine (((hasCirc_askPrefixes _).comp (write ⟨a, i, lt⟩).with).share (pick ⟨a, i, lt⟩).with).congr
        (fun z => ?_) |>.mono (le_trans (by simp only [Nat.succ_eq_add_one]; omega) (stepSize ⟨a, i, lt⟩))
      simp only [askPrefixes_getD (short _ _)]
    · funext j
      have length := M.length_answers O.answer (ext e X ⟨a, x⟩) i
      have before : (List.ofFn (state i x)).take i = M.answers O.answer (ext e X ⟨a, x⟩) i :=
        (take_ofFn_getD length.ge (length.le.trans lt.le)).trans (List.take_of_length_le length.le)
      simp only [dite_eq_left lt, question, before, state, OracleAlgorithm.answers, Fin.ext_iff]
      split_ifs with here
      · rw [here, List.getD_eq_getElem?_getD, List.getElem?_append_right length.le, length, Nat.sub_self]
        rfl
      · rcases lt_or_gt_of_ne here with lt | gt
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, length, lt]
        · simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  refine (answers.share (finish a).with).congr fun x => ?_
  have length := M.length_answers O.answer (ext e X ⟨a, x⟩) (R a)
  simp only [state]
  rw [take_ofFn_getD ((enough a x).trans length.ge) length.le, take_answers M _ (enough a x)]
  exact (congrArg (fun t => (ofCode (Y a) t).getD (y₀ a)) (computes ⟨a, x⟩)).trans (by simp) |>.symm

end ShallowCiphers.Oracle
