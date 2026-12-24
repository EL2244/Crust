import TensorIsomorphism.Forms.Ladder

/-! # The ladder of forms and its preimage samplers take polynomial time -/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix Form

/-! ## The moves -/

section Moves
variable {α : Type} {F : α → GF} {τ : FormType} {k u v : α → ℕ}

section
variable {e : α → Tree} {f : ∀ a, Form (F a) τ (v a)}

@[ptime] theorem ptime_gain (hv : PTime e v) : PTime e fun a => τ.gain (v a) := by
  unfold FormType.gain
  polytime

@[ptime] theorem ptime_matrix (hF : PTime e F) (hv : PTime e v) (hf : PTime e f) : PTime e fun a => (f a).matrix := by
  cases τ <;> simp only [Form.matrix] <;> polytime

@[ptime] theorem ptime_ofMatrix {A : ∀ a, Mat (F a) (v a) (v a)} (hF : PTime e F) (hv : PTime e v) (hA : PTime e A) :
    PTime e fun a => ofMatrix τ (A a) := by
  unfold ofMatrix
  polytime

@[ptime] theorem ptime_subst {Q : ∀ a, Mat (F a) (u a) (v a)} (hF : PTime e F) (hu : PTime e u) (hv : PTime e v)
    (hQ : PTime e Q) (hf : PTime e f) : PTime e fun a => (f a).subst (Q a) :=
  ptime_ofMatrix hF hu (by polytime)

@[ptime] theorem ptime_bilinear (hF : PTime e F) (hv : PTime e v) (hf : PTime e f) :
    PTime e fun a => (f a).bilinear := by
  unfold bilinear
  polytime

@[ptime] theorem ptime_subspaceBasis {f : ∀ a, Fin (k a) → Form (F a) τ (v a)} (hF : PTime e F) (hk : PTime e k)
    (hv : PTime e v) (hf : PTime e f) (hu : PTime e u) : PTime e fun a => subspaceBasis (f a) (u a) := by
  unfold subspaceBasis
  polytime

@[ptime] theorem ptime_extension {f : ∀ a, Fin (k a) → Form (F a) τ (v a)} (hF : PTime e F) (hk : PTime e k)
    (hv : PTime e v) (hf : PTime e f) (hu : PTime e u) : PTime e fun a => extension (f a) (u a) := by
  have clearRow {G : ∀ a, Mat (F a) (v a) (v a - (k a + 1))} (hG : PTime e G) :
      PTime e fun a => of fun (i : Fin (v a)) j => if i.val = u a then 0 else G a i j := by polytime
  exact clearRow (.genInverse (pField_field hF) (.fin hv) (ptime_subspaceBasis hF hk hv hf hu))

@[ptime] theorem ptime_smul_form {c : ∀ a, F a} (hF : PTime e F) (hv : PTime e v) (hc : PTime e c) (hf : PTime e f) :
    PTime e fun a => c a • f a :=
  show PTime e fun a j i => c a * f a j i by polytime

theorem ptime_sum_forms {f : ∀ a, Fin (k a) → Form (F a) τ (v a)} {w : ∀ a, Fin (k a) → F a} (hF : PTime e F)
    (hk : PTime e k) (hv : PTime e v) (hf : PTime e f) (hw : PTime e w) : PTime e fun a => ∑ i, w a i • f a i := by
  polytime

theorem ptime_subst_all {Q : ∀ a, Mat (F a) (u a) (v a)} {f : ∀ a, Fin (k a) → Form (F a) τ (v a)} (hF : PTime e F)
    (hk : PTime e k) (hu : PTime e u) (hv : PTime e v) (hQ : PTime e Q) (hf : PTime e f) :
    PTime e fun a i => (f a i).subst (Q a) :=
  .lam (.fin hk) (ptime_subst hF.weaken hu.weaken hv.weaken hQ.weaken hf.unlam)

@[ptime] theorem pUniform_form (hF : PTime e F) (hv : PTime e v) : PUniform e fun a => Form (F a) τ (v a) :=
  ⟨inferInstance, inferInstance,
    .congr (ν := fun a => Law.pi fun j : Fin (v a) => unif (Fin (τ.gain j) → F a)) (by polytime) fun _ => unif_pi _⟩

end

variable [Coded α] (τ) (hF : PTime enc F) (hk : PTime enc k) (hv : PTime enc v)
include hF hv

theorem form_slices : Slices F fun a => Form (F a) τ (v a) :=
  ⟨hF, by polytime, by polytime, by polytime, by polytime, inferInstance, by polytime⟩

include hk

theorem newVariable_feasible :
    Move.Feasible (fun a => (newVariable : ListMove (F a) (k a) (Form (F a) τ (v a)) _ _)) fun a =>
      1 / (F a).q ^ k a := by
  refine Grow.feasible (fun _ => splitVariable) (form_slices τ hF hv) (form_slices τ hF hv.succ) hk
    (ptime_gain hv) ?_ ?_
  · exact show PTime (ext enc fun a => Form (F a) τ (v a + 1)) fun p =>
      (fun (j : Fin (v p.1)) (i : Fin (τ.gain j)) => p.2 ⟨j, Nat.lt_succ_of_lt j.2⟩ ⟨i, i.2⟩,
        fun i : Fin (τ.gain (v p.1)) => p.2 ⟨v p.1, Nat.lt_succ_self _⟩ ⟨i, i.2⟩) by polytime
  · exact .congr (f := fun (p : Σ a, Form (F a) τ (v a) × (Fin (τ.gain (v a)) → F a)) (j : Fin (v p.1 + 1))
      (i : Fin (τ.gain j)) => if h : j.val < v p.1 then orZero (p.2.1 ⟨j, h⟩) i else orZero p.2.2 i) (by polytime)
      fun p => funext fun j => funext fun i => (orZero_val _ i).symm.trans (orZero_addVariable p.2.1 p.2.2 j i)

theorem restrict_feasible :
    Move.Feasible (fun a => (restrict : ListMove (F a) (k a) (Form (F a) τ (v a)) _ _)) fun _ => 0 := by
  have fewer : PTime enc fun a => v a - (k a + 1) := by polytime
  refine (form_slices τ hF hv).feasible_of_lift (form_slices τ hF fewer) hk hk
    (child := fun a (u : Position (v a)) f i => (f i).subst (subspaceBasis f u)) (fun a => restrict_lifts (v := v a))
    (fun _ f w => (firstNonzeroColumn (∑ i, w i • f i).bilinear, w)) (by polytime) ?_ ?_ ?_
  · exact ptime_subst_all hF.weaken hk.weaken fewer.weaken hv.weaken
      (ptime_subspaceBasis hF.weaken hk.weaken hv.weaken PTime.var.snd PTime.var.fst.finVal) PTime.var.snd
  · exact ptime_subst_all hF.weaken hk.weaken hv.weaken fewer.weaken
      (ptime_extension hF.weaken hk.weaken hv.weaken PTime.var.snd.fst PTime.var.fst.finVal) PTime.var.snd.snd
  · exact .pair (ptime_firstNonzeroColumn hF.weaken hv.weaken hv.weaken (ptime_bilinear hF.weaken hv.weaken
      (ptime_sum_forms hF.weaken hk.weaken hv.weaken PTime.var.fst PTime.var.snd))) PTime.var.snd

end Moves

/-! ## The ladder -/

variable {α : Type} [Coded α] {F : α → GF} {n : α → ℕ} (τ : FormType) (hF : PTime enc F) (hn : PTime enc n)
include hn

theorem ptime_formFormat {j : α → ℕ} (hj : PTime enc j) : PTime enc fun a => formFormat (F a) τ (n a) (j a) := by
  refine PTime.recurrence_of_small (σ := fun a => formFormat (F a) τ (n a)) (b := fun a => 12 * n a + 7)
    (f := fun a _ f => if n a < f.1 then (f.1 - 1, f.2) else if f.2 ≤ 2 * n a then (f.1 + τ.gain f.2 - 1, f.2 + 1)
      else (f.1, f.2 - (f.1 + 1)))
    (fun a i _ => by rw [formFormat, formStep]; split_ifs <;> rfl) hj (hn.pair hn) (by polytime) (by polytime)
      fun a i _ => ?_
  have := formFormat_le (F := F a) (τ := τ) (n := n a) i
  show (enc (formFormat (F a) τ (n a) i).1).size + (enc (formFormat (F a) τ (n a) i).2).size + 1 ≤ _
  rw [size_enc_nat, size_enc_nat]
  omega

include hF

theorem formStep_feasible {k v : α → ℕ} (hk : PTime enc k) (hv : PTime enc v) :
    Move.Feasible (fun a => (formStep (F a) τ (n a) (k a) (v a)).2) fun a => 1 / (F a).q ^ k a := by
  have cutting := cut_feasible (form_slices τ hF hv) hk
  have adding := (newVariable_feasible τ hF hk hv).andThen (cut_feasible (form_slices τ hF hv.succ) (by polytime))
  exact .ite (Y := fun a (f : ℕ × ℕ) => Fin f.1 → Form (F a) τ f.2) (V := fun a f => Fin f.1 → F a) (by polytime)
    (cutting.mono fun a => ((F a).inv_pow_pos _).le)
    (.ite (Y := fun a (f : ℕ × ℕ) => Fin f.1 → Form (F a) τ f.2) (V := fun a f => Fin f.1 → F a) (by polytime)
      (adding.mono (by simp)) ((restrict_feasible τ hF hk hv).mono fun a => ((F a).inv_pow_pos _).le))

theorem formLadder_moves : Move.Feasible
    (fun l : α × ℕ =>
      (formStep (F l.1) τ (n l.1) (formFormat (F l.1) τ (n l.1) l.2).1 (formFormat (F l.1) τ (n l.1) l.2).2).2)
    fun l => 1 / (F l.1).q ^ (formFormat (F l.1) τ (n l.1) l.2).1 :=
  have hn' : PTime enc fun l : α × ℕ => n l.1 := hn.pull _ PTree.self.fst
  have format := ptime_formFormat (F := fun l : α × ℕ => F l.1) τ hn' PTime.self.snd
  formStep_feasible τ (hF.pull _ PTree.self.fst) hn' format.fst format.snd

theorem formLadder_efficient : Ladder.IsEfficient fun a => formLadder (F a) τ (n a) := by
  have top : NearlySamplable fun a =>
      law fun f : Fin (n a) → Form (F a) τ (n a) => (f, (unitVector 0 : Fin (n a) → F a)) := by
    efficiently
  have hF' : PTime enc fun l : α × ℕ => F l.1 := hF.pull _ PTree.self.fst
  have format := ptime_formFormat (F := fun l : α × ℕ => F l.1) τ (hn.pull Prod.fst PTree.self.fst) PTime.self.snd
  refine ⟨?_, top, ?_, (form_slices τ hF' format.snd).written.arrow (.fin format.fst), ?_, ?_, ?_, ?_, ?_,
    (formLadder_moves τ hF hn).toIsEfficient, ?_⟩
  all_goals dsimp +instances only [formLadder]; efficiently

end TensorIsomorphism
