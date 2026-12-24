import BlockCiphers.ShortWitnesses.KeysWithoutSampler.HidingUnselectedEntries
import BlockCiphers.ShortWitnesses.Summation.MaskedPositionsAndLabels
import BlockCiphers.ShortWitnesses.Summation.SizeOfNode

/-! A conditional ciphertext (`lock`) is built from two garbled circuits and a table of lower ones (`liftH`), with a
simulator and size bounds (`exists_liftH`). The first circuit reveals the masked position of the selected cell and
its key. The ciphertext at that position yields labels, on which the second circuit selects the payload. -/

open scoped Classical

section
noncomputable section

namespace Pke.Kdm.Block

open Finset

variable {lam s W : ℕ} {ε δ : ℝ} {D : Type} [Fintype D] (B : Block lam D s ε)

/-- The masked place of the selected cell together with its key. The constants are the position, the mask
and the keys. -/
noncomputable def place (p : (Hot B.Θ × B.Cell × (B.Cell → Key lam)) × (B.Wd → F2)) : Str.of (B.Cell × Key lam) :=
  (B.deal.cell p.2 p.1.1 + p.1.2.1, p.1.2.2 (B.deal.cell p.2 p.1.1 + p.1.2.1))

/-- The constants are the payloads, the masks of the select bits and the variable; the inputs are the word
and the select bits. -/
abbrev ChoiceIn (A : Str) : Type := ((F2 → A) × (F2 × B.U → F2) × Hot B.Lt) × (B.Wd ⊕ F2 × B.U → F2)

/-- The payload that the term selects. -/
noncomputable def choice (A : Str) (p : B.ChoiceIn A) : A :=
  p.1.1 (∑ u, B.basic (B.deal.word fun o => p.2 (.inl o)) u *
    (p.2 (.inr (p.2 (.inl (some p.1.2.2)), u)) + p.1.2.1 (p.2 (.inl (some p.1.2.2)), u)))

/-- The masks of the select bits, paired with the keys of the labels. -/
abbrev Masks : Type := (F2 × B.U → F2) × (F2 × B.U → F2 → Key lam)

/-- The labels assigned to the bits n. -/
def Masks.lab {B : Block lam D s ε} (m : B.Masks) (n : F2 × B.U → F2) : B.Labels :=
  fun p => (n p + m.1 p, m.2 p (n p + m.1 p))

variable {B} {Pt K A : Str} {σ : LockSig lam Pt K B.Labels}
  (G₂ : Garbling B.place s δ W) (G₁ : Garbling (B.choice A) s δ W) (pad₁ : Key lam → G₁.Pd) (padT : Key lam → σ.T)

/-- The mask obtained by evaluating the second garbling on the word and the labels. -/
def evLabels (x : B.Wd → F2) (act : B.Wd → G₁.Pd) (L : B.Labels) (r : G₁.R) : A :=
  G₁.ev (Sum.elim x fun p => (L p).1, Sum.elim act fun p => pad₁ (L p).2, r)

variable (σ) in
/-- The opening circuit takes as input the side information, the string, the assignment and the answers. -/
abbrev LiftIn : Type := ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → G₂.Pd × G₁.Pd)) ×
  ((G₂.R × B.Cell × Key lam) × (G₁.R × A) × (B.Cell → σ.T)) × (σ.X.X → F2) × (σ.Q.Q → K)

/-- Recover the place and its key, open the lower lock at that place, and evaluate the choice on the labels. -/
noncomputable def liftOp (p : LiftIn σ G₂ G₁) : A × (σ.X.X → Key lam) :=
  let hk : B.Cell × Key lam := p.2.1.1.2 + G₂.ev (p.1.2.1, fun o => (p.1.2.2 o).1, p.2.1.1.1)
  let low := σ.op (p.1.1 hk.1, p.2.1.2.2 hk.1 + padT hk.2, p.2.2)
  (p.2.1.2.1.2 + evLabels G₁ pad₁ p.1.2.1 (fun o => (p.1.2.2 o).2) low.1 p.2.1.2.1.1, low.2)

variable {pad₁ padT}

/-- The garbled place and the table of the lower locks reveal a single uniform place along with its key. -/
theorem sim_place [DecidableEq B.Cell] (hT : Pseudorandom s ε padT) (x : B.Wd → F2) (act : B.Wd → G₂.Pd) (θ : B.Θ)
    (S : B.Cell → B.Cell → σ.T) :
    (law fun p : (B.Cell × (B.Cell → Key lam)) × G₂.Ω × (B.Wd → F2 → G₂.Pd) =>
      (G₂.gb p.2.1 ((θ, p.1), plant₂ act x p.2.2), fun h => S (h + p.1.1) h + padT (p.1.2 h)))
      ≈[s, δ + Fintype.card B.Cell * ε]
      law fun p : G₂.R × (B.Cell × Key lam) × (B.Cell → σ.T) => ((p.1, G₂.ev (x, act, p.1) + p.2.1),
        Function.update p.2.2 p.2.1.1 (S (B.deal.cell x θ) p.2.1.1 + padT p.2.1.2)) := by
  have shown := Indist.shift_advice (masked_table hT (B.deal.cell x θ) S)
    (Φ := fun (r : G₂.R) q => ((r, G₂.ev (x, act, r) + q.1), q.2)) fun r => by fun_prop
  refine Indist.trans ?_ shown
  rw [← law_equiv (Equiv.prodComm _ G₂.R)]
  refine Indist.law_prod fun ξ => ?_
  exact (G₂.sim (θ, ξ) x act).map_shift (f := fun T => (T, fun h => S (h + ξ.1) h + padT (ξ.2 h))) (by fun_prop)

/-- The full chain of hybrids, when the strings of the lower locks are shifts of the labels. -/
theorem sim_lift [DecidableEq B.Cell] (h₁ : Pseudorandom s ε pad₁) (hT : Pseudorandom s ε padT) (x : B.Wd → F2)
    (act : B.Wd → G₂.Pd × G₁.Pd) {Ω : B.Cell → Type} [∀ h, Finite (Ω h)] [∀ h, Nonempty (Ω h)]
    {run : ∀ h, Ω h → B.Labels → σ.T} (hrun : ∀ h ω, IsShift (run h ω)) (j : B.Lt × B.En) (θ : B.Θ)
    (n : B.Cell → B.Share) (a : F2 → A) :
    (law fun p : ((B.Cell × (B.Cell → Key lam)) × B.Masks × G₂.Ω × G₁.Ω) × (B.Wd → F2 → G₂.Pd × G₁.Pd) × ∀ h, Ω h =>
      (G₂.gb p.1.2.2.1 ((θ, p.1.1), fun o b => (plant₂ act x p.2.1 o b).1),
        G₁.gb p.1.2.2.2 ((a, p.1.2.1.1, j.1),
          Sum.elim (fun o b => (plant₂ act x p.2.1 o b).2) fun q b => pad₁ (p.1.2.1.2 q b)),
        fun h => run h (p.2.2 h) (p.1.2.1.lab (B.part (n (h + p.1.1.1)) j)) + padT (p.1.1.2 h)))
      ≈[s, δ + Fintype.card B.Cell * ε + (Fintype.card (F2 × B.U) * ε + δ)]
      law fun p : ((G₂.R × (B.Cell × Key lam) × (B.Cell → σ.T)) × ∀ h, Ω h) × B.Labels × G₁.R =>
        ((p.1.1.1, G₂.ev (x, fun o => (act o).1, p.1.1.1) + p.1.1.2.1),
          (p.2.2, evLabels G₁ pad₁ x (fun o => (act o).2) p.2.1 p.2.2 + a (B.term x (n (B.deal.cell x θ)) j)),
          Function.update p.1.1.2.2 p.1.1.2.1.1 (run _ (p.1.2 p.1.1.2.1.1) p.2.1 + padT p.1.1.2.1.2)) := by
  let Up := G₂.R × (B.Cell × Key lam) × (B.Cell → σ.T)
  let Low := B.Masks × G₁.Ω × (B.Wd → F2 → G₁.Pd)
  let gb₁ (q : Low) := G₁.gb q.2.1 ((a, q.1.1, j.1),
    Sum.elim (plant₂ (fun o => (act o).2) x q.2.2) fun p b => pad₁ (q.1.2 p b))
  -- the view once the place is simulated, built from the garbled choice and the labels of the selected cell
  let Φ (ξ : Up × ∀ h, Ω h) (q : (G₁.R × A) × B.Labels) := ((ξ.1.1, G₂.ev (x, fun o => (act o).1, ξ.1.1) + ξ.1.2.1),
    q.1, Function.update ξ.1.2.2 ξ.1.2.1.1 (run _ (ξ.2 ξ.1.2.1.1) q.2 + padT ξ.1.2.1.2))
  have hΦ ξ : IsShift (Φ ξ) := .prodMk (.const _) <| .prodMk (.fst .id) <|
    (IsProj.isShift (f := Function.update ξ.1.2.2 ξ.1.2.1.1) (by fun_prop)).comp
      (((hrun _ _).comp (.snd .id)).add_const _)
  let e₁ : (Low × ∀ h, Ω h) × (B.Cell × (B.Cell → Key lam)) × G₂.Ω × (B.Wd → F2 → G₂.Pd) ≃
      ((B.Cell × (B.Cell → Key lam)) × B.Masks × G₂.Ω × G₁.Ω) × (B.Wd → F2 → G₂.Pd × G₁.Pd) × ∀ h, Ω h :=
    ⟨fun p => ((p.2.1, p.1.1.1, p.2.2.1, p.1.1.2.1), fun o b => (p.2.2.2 o b, p.1.1.2.2 o b), p.1.2),
      fun p => (((p.1.2.1, p.1.2.2.2, fun o b => (p.2.1 o b).2), p.2.2), p.1.1, p.1.2.2.1,
        fun o b => (p.2.1 o b).1), fun _ => rfl, fun _ => rfl⟩
  let e₂ : (Low × ∀ h, Ω h) × Up ≃ (Up × ∀ h, Ω h) × Low :=
    ⟨fun p => ((p.2, p.1.2), p.1.1), fun p => ((p.2, p.1.2), p.1.1), fun _ => rfl, fun _ => rfl⟩
  have lower := Indist.shift_advice
    (G₁.sim_labels h₁ (fun π => (a, π, j.1)) x (fun o => (act o).2) (B.part (n (B.deal.cell x θ)) j)
      (v := a (B.term x (n (B.deal.cell x θ)) j)) fun π => congrArg a (sum_congr rfl fun u _ => by
        simp [part, add_assoc, CharTwo.add_self_eq_zero])) hΦ
  refine Indist.trans ?_ lower
  rw [← law_equiv e₁, ← law_equiv e₂]
  refine Indist.law_prod fun ξ => ?_
  have upper := (sim_place G₂ hT x (fun o => (act o).1) θ
    fun c h => run h (ξ.2 h) (ξ.1.1.lab (B.part (n c) j))).map_shift (f := fun T => (T.1, gb₁ ξ.1, T.2)) (by fun_prop)
  rw [law_map, law_map] at upper
  convert upper using 2
  · refine funext fun p => Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact congrArg (fun T => G₂.gb p.2.1 ((θ, p.1), T)) (funext₂ fun o b => apply_plant₂ Prod.fst ..)
    · exact congrArg (fun T => G₁.gb ξ.1.2.1 ((a, ξ.1.1.1, j.1), Sum.elim T fun q b => pad₁ (ξ.1.1.2 q b)))
        (funext₂ fun o b => apply_plant₂ Prod.snd ..)
  · rfl

/-- The resulting lock. Its coins consist of the mask and the keys of the places, the masks of the select
bits and the keys of the labels, and the coins of the garblings. -/
noncomputable def lift (h₁ : Pseudorandom s ε pad₁) (hT : Pseudorandom s ε padT) {δ' : ℝ}
    (hδ : δ + Fintype.card B.Cell * ε + (Fintype.card (F2 × B.U) * ε + δ) ≤ δ') : B.Lift σ A δ' where
  T := .of ((G₂.R × B.Cell × Key lam) × (G₁.R × A) × (B.Cell → σ.T))
  Pd := .of (G₂.Pd × G₁.Pd)
  Ω := (B.Cell × (B.Cell → Key lam)) × B.Masks × G₂.Ω × G₁.Ω
  op := liftOp G₂ G₁ pad₁ padT
  perm ω h := h + ω.1.1
  lab ω := ω.2.1.lab
  make ω l θ a Tb S := (G₂.gb ω.2.2.1 ((θ, ω.1), fun o b => (Tb o b).1),
    G₁.gb ω.2.2.2 ((a, ω.2.1.1, l), Sum.elim (fun o b => (Tb o b).2) fun p b => pad₁ (ω.2.1.2 p b)),
    fun h => S h + padT (ω.1.2 h))
  lab_shift ω := .pi fun p => (IsShift.of_F2 fun b => (b + ω.2.1.1 p, ω.2.1.2 p (b + ω.2.1.1 p))).comp (.apply p)
  shift ω l θ a Tb := by fun_prop
  shift_pad ω l θ a S := ((G₂.shift _ _).map (.fst .id)).prodMk <|
    ((((G₁.shift _ _).sumElim_left _).map (.snd .id))).prodMk (.const _)
  sim P env x act I := by
    classical
    let ev₂ (r : G₂.R) : B.Cell × Key lam := G₂.ev (x, fun o => (act o).1, r)
    refine ⟨{ Ω := ((G₂.R × (B.Cell × Key lam) × (B.Cell → σ.T)) × ∀ h, (I h).Ω) × B.Labels × G₁.R
              wit ω := (I ω.1.1.2.1.1).wit (ω.1.2 _)
              sim ω q := ((ω.1.1.1, ev₂ ω.1.1.1 + ω.1.1.2.1),
                (ω.2.2, evLabels G₁ pad₁ x (fun o => (act o).2) ω.2.1 ω.2.2 + q.1),
                Function.update ω.1.1.2.2 ω.1.1.2.1.1 ((I ω.1.1.2.1.1).sim (ω.1.2 _) (ω.2.1, q.2) + padT ω.1.1.2.1.2))
              shift ω := ?_
              opens ω a Y := ?_ }, fun j θ n a Y => ?_⟩
    · exact .prodMk (.const _) <| .prodMk (by fun_prop) <|
        (IsProj.isShift (f := Function.update ω.1.1.2.2 ω.1.1.2.1.1) (by fun_prop)).comp
          ((((I _).shift _).comp (by fun_prop)).add_const _)
    · have place : ev₂ ω.1.1.1 + ω.1.1.2.1 + ev₂ ω.1.1.1 = ω.1.1.2.1 := LinearBits.add_add_cancel_middle ..
      simp only [liftOp]
      erw [place]
      simp only [Function.update_self, LinearBits.add_add_cancel_right, (I _).opens,
        LinearBits.add_add_cancel_middle]
    · exact (sim_lift G₂ G₁ h₁ hT x act (run := fun h ω L => (I h).run L Y ω)
        (fun h ω => ((I h).shift ω).comp (by fun_prop)) j θ n a).mono le_rfl hδ

end Pke.Kdm.Block
end
end

noncomputable section
namespace Pke.Kdm.Block
open Finset
section
variable {lam s W : ℕ} {ε δ : ℝ} {D : Type} [Fintype D] (B : Block lam D s ε)
variable {B} {Pt K A : Str} {σ : LockSig lam Pt K B.Labels}
  (G₂ : GarblingH B.place s δ W) (G₁ : GarblingH (B.choice A) s δ W) (pad₁ : Key lam → G₁.Pd) (padT : Key lam → σ.T)

/-- The mask obtained by evaluating the second garbling on the word and the labels. -/
def evLabelsH (x : B.Wd → F2) (act : B.Wd → G₁.Pd) (L : B.Labels) (r : G₁.R) : A :=
  G₁.ev (Sum.elim x fun p => (L p).1, Sum.elim act fun p => pad₁ (L p).2, r)

variable (σ) in
/-- The opening circuit takes as input the side information, the string, the assignment and the answers. -/
abbrev LiftInH : Type := ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → G₂.Pd × G₁.Pd)) ×
  ((G₂.R × B.Cell × Key lam) × (G₁.R × A) × (B.Cell → σ.T)) × (σ.X.X → F2) × (σ.Q.Q → K)

/-- Recover the place and its key, open the lower lock at that place, and evaluate the choice on the labels. -/
noncomputable def liftOpH (p : LiftInH σ G₂ G₁) : A × (σ.X.X → Key lam) :=
  let hk : B.Cell × Key lam := p.2.1.1.2 + G₂.ev (p.1.2.1, fun o => (p.1.2.2 o).1, p.2.1.1.1)
  let low := σ.op (p.1.1 hk.1, p.2.1.2.2 hk.1 + padT hk.2, p.2.2)
  (p.2.1.2.1.2 + evLabelsH G₁ pad₁ p.1.2.1 (fun o => (p.1.2.2 o).2) low.1 p.2.1.2.1.1, low.2)

variable {pad₁ padT} {Ω₁ ΩT : Type} [Finite Ω₁] [Nonempty Ω₁] [Finite ΩT] [Nonempty ΩT] {d₁ : Ω₁ → Key lam} {dT : ΩT → Key lam}

variable (B Ω₁) in
/-- Masks for the select bits, together with the coins for the keys of the labels. -/
abbrev MasksH : Type := (F2 × B.U → F2) × (F2 × B.U → F2 → Ω₁)

variable (d₁) in
/-- The labels assigned to the bits n. -/
def labH (m : B.MasksH Ω₁) (n : F2 × B.U → F2) : B.Labels := fun p => (n p + m.1 p, d₁ (m.2 p (n p + m.1 p)))

/-- The garbled place and the table of the lower locks reveal a single uniform place along with its key. -/
theorem sim_placeH [DecidableEq B.Cell] (hT : Pseudorandom s ε fun ω => padT (dT ω)) (x : B.Wd → F2) (act : B.Wd → G₂.Pd) (θ : B.Θ)
    (S : B.Cell → B.Cell → σ.T) :
    (law fun p : (B.Cell × (B.Cell → ΩT)) × G₂.Ω × (B.Wd → F2 → G₂.Pd) =>
      (G₂.gb p.2.1 ((θ, p.1.1, fun h => dT (p.1.2 h)), plant₂ act x p.2.2), fun h => S (h + p.1.1) h + padT (dT (p.1.2 h))))
      ≈[s, δ + Fintype.card B.Cell * ε]
      law fun p : G₂.Sm × (B.Cell × ΩT) × (B.Cell → σ.T) => ((G₂.rows p.1 x act, G₂.ev (x, act, G₂.rows p.1 x act) + (p.2.1.1, dT p.2.1.2)),
        Function.update p.2.2 p.2.1.1 (S (B.deal.cell x θ) p.2.1.1 + padT (dT p.2.1.2))) := by
  have shown := Indist.shift_advice (masked_tableH dT hT (B.deal.cell x θ) S)
    (Φ := fun (r : G₂.Sm) q => ((G₂.rows r x act, G₂.ev (x, act, G₂.rows r x act) + q.1), q.2)) fun r => by fun_prop
  refine Indist.trans ?_ shown
  rw [← law_equiv (Equiv.prodComm _ G₂.Sm)]
  refine Indist.law_prod fun ξ => ?_
  exact (G₂.sim (θ, ξ.1, fun h => dT (ξ.2 h)) x act).map_shift
    (f := fun T => (T, fun h => S (h + ξ.1) h + padT (dT (ξ.2 h)))) (by fun_prop)

variable (d₁) in
/-- The revealed labels. -/
def shownH (L : F2 × B.U → F2 × Ω₁) : B.Labels := fun p => ((L p).1, d₁ (L p).2)

variable (pad₁ d₁) in
/-- The rows of the second garbling, as simulated. -/
def rowsH (x : B.Wd → F2) (act : B.Wd → G₁.Pd) (p : (F2 × B.U → F2 × Ω₁) × G₁.Sm) : G₁.R :=
  G₁.rows p.2 (Sum.elim x fun q => (p.1 q).1) (Sum.elim act fun q => pad₁ (d₁ (p.1 q).2))

/-- The full chain of hybrids, when the strings of the lower locks are shifts of the labels. -/
theorem sim_liftH [DecidableEq B.Cell] (h₁ : Pseudorandom s ε fun ω => pad₁ (d₁ ω)) (hT : Pseudorandom s ε fun ω => padT (dT ω)) (x : B.Wd → F2)
    (act : B.Wd → G₂.Pd × G₁.Pd) {Ω : B.Cell → Type} [∀ h, Finite (Ω h)] [∀ h, Nonempty (Ω h)]
    {run : ∀ h, Ω h → B.Labels → σ.T} (hrun : ∀ h ω, IsShift (run h ω)) (j : B.Lt × B.En) (θ : B.Θ)
    (n : B.Cell → B.Share) (a : F2 → A) :
    (law fun p : ((B.Cell × (B.Cell → ΩT)) × B.MasksH Ω₁ × G₂.Ω × G₁.Ω) × (B.Wd → F2 → G₂.Pd × G₁.Pd) × ∀ h, Ω h =>
      (G₂.gb p.1.2.2.1 ((θ, p.1.1.1, fun h => dT (p.1.1.2 h)), fun o b => (plant₂ act x p.2.1 o b).1),
        G₁.gb p.1.2.2.2 ((a, p.1.2.1.1, j.1),
          Sum.elim (fun o b => (plant₂ act x p.2.1 o b).2) fun q b => pad₁ (d₁ (p.1.2.1.2 q b))),
        fun h => run h (p.2.2 h) (labH d₁ p.1.2.1 (B.part (n (h + p.1.1.1)) j)) + padT (dT (p.1.1.2 h))))
      ≈[s, δ + Fintype.card B.Cell * ε + (Fintype.card (F2 × B.U) * ε + δ)]
      law fun p : ((G₂.Sm × (B.Cell × ΩT) × (B.Cell → σ.T)) × ∀ h, Ω h) × (F2 × B.U → F2 × Ω₁) × G₁.Sm =>
        ((G₂.rows p.1.1.1 x fun o => (act o).1,
            G₂.ev (x, fun o => (act o).1, G₂.rows p.1.1.1 x fun o => (act o).1) + (p.1.1.2.1.1, dT p.1.1.2.1.2)),
          (rowsH G₁ pad₁ d₁ x (fun o => (act o).2) p.2, evLabelsH G₁ pad₁ x (fun o => (act o).2) (shownH d₁ p.2.1)
            (rowsH G₁ pad₁ d₁ x (fun o => (act o).2) p.2) + a (B.term x (n (B.deal.cell x θ)) j)),
          Function.update p.1.1.2.2 p.1.1.2.1.1 (run _ (p.1.2 p.1.1.2.1.1) (shownH d₁ p.2.1) + padT (dT p.1.1.2.1.2))) := by
  let Up := G₂.Sm × (B.Cell × ΩT) × (B.Cell → σ.T)
  let Low := B.MasksH Ω₁ × G₁.Ω × (B.Wd → F2 → G₁.Pd)
  let gb₁ (q : Low) := G₁.gb q.2.1 ((a, q.1.1, j.1),
    Sum.elim (plant₂ (fun o => (act o).2) x q.2.2) fun p b => pad₁ (d₁ (q.1.2 p b)))
  -- the view once the place is simulated, built from the garbled choice and the labels of the selected cell
  let Φ (ξ : Up × ∀ h, Ω h) (q : (G₁.R × A) × B.Labels) := ((G₂.rows ξ.1.1 x fun o => (act o).1,
      G₂.ev (x, fun o => (act o).1, G₂.rows ξ.1.1 x fun o => (act o).1) + (ξ.1.2.1.1, dT ξ.1.2.1.2)),
    q.1, Function.update ξ.1.2.2 ξ.1.2.1.1 (run _ (ξ.2 ξ.1.2.1.1) q.2 + padT (dT ξ.1.2.1.2)))
  have hΦ ξ : IsShift (Φ ξ) := .prodMk (.const _) <| .prodMk (.fst .id) <|
    (IsProj.isShift (f := Function.update ξ.1.2.2 ξ.1.2.1.1) (by fun_prop)).comp
      (((hrun _ _).comp (.snd .id)).add_const _)
  let e₁ : (Low × ∀ h, Ω h) × (B.Cell × (B.Cell → ΩT)) × G₂.Ω × (B.Wd → F2 → G₂.Pd) ≃
      ((B.Cell × (B.Cell → ΩT)) × B.MasksH Ω₁ × G₂.Ω × G₁.Ω) × (B.Wd → F2 → G₂.Pd × G₁.Pd) × ∀ h, Ω h :=
    ⟨fun p => ((p.2.1, p.1.1.1, p.2.2.1, p.1.1.2.1), fun o b => (p.2.2.2 o b, p.1.1.2.2 o b), p.1.2),
      fun p => (((p.1.2.1, p.1.2.2.2, fun o b => (p.2.1 o b).2), p.2.2), p.1.1, p.1.2.2.1,
        fun o b => (p.2.1 o b).1), fun _ => rfl, fun _ => rfl⟩
  let e₂ : (Low × ∀ h, Ω h) × Up ≃ (Up × ∀ h, Ω h) × Low :=
    ⟨fun p => ((p.2, p.1.2), p.1.1), fun p => ((p.2, p.1.2), p.1.1), fun _ => rfl, fun _ => rfl⟩
  have lower := Indist.shift_advice
    (G₁.sim_labels d₁ h₁ (fun π => (a, π, j.1)) x (fun o => (act o).2) (B.part (n (B.deal.cell x θ)) j)
      (v := a (B.term x (n (B.deal.cell x θ)) j)) fun π => congrArg a (sum_congr rfl fun u _ => by
        simp [part, add_assoc, CharTwo.add_self_eq_zero])) hΦ
  refine Indist.trans ?_ lower
  rw [← law_equiv e₁, ← law_equiv e₂]
  refine Indist.law_prod fun ξ => ?_
  have upper := (sim_placeH G₂ hT x (fun o => (act o).1) θ
    fun c h => run h (ξ.2 h) (labH d₁ ξ.1.1 (B.part (n c) j))).map_shift (f := fun T => (T.1, gb₁ ξ.1, T.2)) (by fun_prop)
  rw [law_map, law_map] at upper
  convert upper using 2
  · refine funext fun p => Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact congrArg (fun T => G₂.gb p.2.1 ((θ, p.1.1, fun h => dT (p.1.2 h)), T)) (funext₂ fun o b => apply_plant₂ Prod.fst ..)
    · exact congrArg (fun T => G₁.gb ξ.1.2.1 ((a, ξ.1.1.1, j.1), Sum.elim T fun q b => pad₁ (d₁ (ξ.1.1.2 q b))))
        (funext₂ fun o b => apply_plant₂ Prod.snd ..)
  · rfl

/-- The resulting lock. Its coins consist of the mask and the keys of the places, the masks of the select
bits and the keys of the labels, and the coins of the garblings. -/
noncomputable def liftH (h₁ : Pseudorandom s ε fun ω => pad₁ (d₁ ω)) (hT : Pseudorandom s ε fun ω => padT (dT ω)) {δ' : ℝ}
    (hδ : δ + Fintype.card B.Cell * ε + (Fintype.card (F2 × B.U) * ε + δ) ≤ δ') : B.Lift σ A δ' where
  T := .of ((G₂.R × B.Cell × Key lam) × (G₁.R × A) × (B.Cell → σ.T))
  Pd := .of (G₂.Pd × G₁.Pd)
  Ω := (B.Cell × (B.Cell → ΩT)) × B.MasksH Ω₁ × G₂.Ω × G₁.Ω
  op := liftOpH G₂ G₁ pad₁ padT
  perm ω h := h + ω.1.1
  lab ω := labH d₁ ω.2.1
  make ω l θ a Tb S := (G₂.gb ω.2.2.1 ((θ, ω.1.1, fun h => dT (ω.1.2 h)), fun o b => (Tb o b).1),
    G₁.gb ω.2.2.2 ((a, ω.2.1.1, l), Sum.elim (fun o b => (Tb o b).2) fun p b => pad₁ (d₁ (ω.2.1.2 p b))),
    fun h => S h + padT (dT (ω.1.2 h)))
  lab_shift ω := .pi fun p => (IsShift.of_F2 fun b => (b + ω.2.1.1 p, d₁ (ω.2.1.2 p (b + ω.2.1.1 p)))).comp (.apply p)
  shift ω l θ a Tb := by fun_prop
  shift_pad ω l θ a S := ((G₂.shift _ _).map (.fst .id)).prodMk <|
    ((((G₁.shift _ _).sumElim_left _).map (.snd .id))).prodMk (.const _)
  sim P env x act I := by
    classical
    let r₂ (r : G₂.Sm) : G₂.R := G₂.rows r x fun o => (act o).1
    let ev₂ (r : G₂.Sm) : B.Cell × Key lam := G₂.ev (x, fun o => (act o).1, r₂ r)
    refine ⟨{ Ω := ((G₂.Sm × (B.Cell × ΩT) × (B.Cell → σ.T)) × ∀ h, (I h).Ω) × (F2 × B.U → F2 × Ω₁) × G₁.Sm
              wit ω := (I ω.1.1.2.1.1).wit (ω.1.2 _)
              sim ω q := ((r₂ ω.1.1.1, ev₂ ω.1.1.1 + (ω.1.1.2.1.1, dT ω.1.1.2.1.2)),
                (rowsH G₁ pad₁ d₁ x (fun o => (act o).2) ω.2, evLabelsH G₁ pad₁ x (fun o => (act o).2) (shownH d₁ ω.2.1)
                  (rowsH G₁ pad₁ d₁ x (fun o => (act o).2) ω.2) + q.1),
                Function.update ω.1.1.2.2 ω.1.1.2.1.1 ((I ω.1.1.2.1.1).sim (ω.1.2 _) (shownH d₁ ω.2.1, q.2) + padT (dT ω.1.1.2.1.2)))
              shift ω := ?_
              opens ω a Y := ?_ }, fun j θ n a Y => ?_⟩
    · exact .prodMk (.const _) <| .prodMk (by fun_prop) <|
        (IsProj.isShift (f := Function.update ω.1.1.2.2 ω.1.1.2.1.1) (by fun_prop)).comp
          ((((I _).shift _).comp (by fun_prop)).add_const _)
    · have place : ev₂ ω.1.1.1 + (ω.1.1.2.1.1, dT ω.1.1.2.1.2) + ev₂ ω.1.1.1 = (ω.1.1.2.1.1, dT ω.1.1.2.1.2) := LinearBits.add_add_cancel_middle ..
      simp only [liftOpH]
      erw [place]
      simp only [Function.update_self, LinearBits.add_add_cancel_right, (I _).opens,
        LinearBits.add_add_cancel_middle]
    · exact (sim_liftH G₂ G₁ h₁ hT x act (run := fun h ω L => (I h).run L Y ω)
        (fun h ω => ((I h).shift ω).comp (by fun_prop)) j θ n a).mono le_rfl hδ

end
section Sizes

variable {lam s N : ℕ} {ε δ : ℝ} {D : Type} [Fintype D] {B : Block lam D s ε}

theorem Bounded.hasCirc_placeH (h : Bounded B N) : HasCirc B.place (9 * N ^ 3) := by
  have cell := (HasCirc.cases (ν := Hot B.Θ) (t := 0)
    (a := fun p : (Hot B.Θ × B.Cell × (B.Cell → Key lam)) × (B.Wd → F2) => p.1.1) (IsProj.hasCirc (by fun_prop))
    fun θ => (h.hasCirc_cell θ).comp_proj IsProj.id.snd).add
    (IsProj.hasCirc (s := 0) (f := fun p => p.1.2.1) (by fun_prop))
  have key : HasCirc (fun q : ((Hot B.Θ × B.Cell × (B.Cell → Key lam)) × (B.Wd → F2)) × B.Cell => q.1.1.2.2 q.2) _ :=
    .lookup (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  refine (cell.share ((IsProj.hasCirc (s := 0) (f := fun q => q.2) (by fun_prop)).prodMk key)).mono ?_
  obtain ⟨⟨h2, hk, hΘ, hC, hl, -⟩, -⟩ := h
  simp only [len_fun, len_hot, len_F2, Fintype.card_fin, mul_one]
  calc _ ≤ 0 + N * (N * (N + 1) + N + 2 * N) + 0 + N + (0 + (0 + 0 + N * (N + 2 * N))) := by gcongr; exact hΘ
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (N * N) h2, Nat.mul_le_mul_right N h2]

theorem Bounded.hasCirc_choiceH (h : Bounded B N) {A : Str} (hA : len A ≤ N) :
    HasCirc (B.choice A) (9 * N ^ 3) := by
  have lit : HasCirc (fun p : B.ChoiceIn A => p.2 (.inl (some p.1.2.2))) _ :=
    .lookup (ν := Hot B.Lt) (T := fun (p : B.ChoiceIn A) l => p.2 (.inl (some l))) (s := 0) (t := 0)
      (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have share := ((IsProj.hasCirc (s := 0) (f := fun (p : B.ChoiceIn A) b u => p.2 (.inr (b, u))) (by fun_prop)).add
    (IsProj.hasCirc (s := 0) (f := fun (p : B.ChoiceIn A) b u => p.1.2.1 (b, u)) (by fun_prop))).lookup lit
  have inner : HasCirc (fun q : (B.U → F2) × (B.U → F2) => ∑ u, q.1 u * q.2 u) _ :=
    .sum univ fun u _ => IsProj.op (· * ·) (by fun_prop) (by fun_prop)
  have term := HasCirc.comp₂ (φ := fun v w => ∑ u, v u * w u) inner (h.basic_circ.comp_proj
    (f := fun p : B.ChoiceIn A => B.deal.word fun o => p.2 (.inl o)) (by unfold Deal.word; fun_prop)) share
  refine ((IsProj.hasCirc (s := 0) (f := fun p : B.ChoiceIn A => p.1.1) (by fun_prop)).lookup term).mono ?_
  have h2 := h.two_le
  have hU := h.card_U
  have hL : Fintype.card (Hot B.Lt) ≤ N := h.card_Lt
  have hL' := h.card_Lt
  simp only [len_fun, len_hot, len_F2, ZMod.card, card_univ, mul_one]
  nlinarith [Nat.mul_le_mul hL hL', Nat.mul_le_mul_right (N * N) h2, Nat.mul_le_mul_right N h2]

variable {Pt K A : Str} {σ : LockSig lam Pt K B.Labels} {W t C : ℕ}
  (G₂ : GarblingH B.place s δ W) (G₁ : GarblingH (B.choice A) s δ W) {pad₁ : Key lam → G₁.Pd} {padT : Key lam → σ.T}

theorem hasCirc_liftOpH (h₁ : LocalCirc pad₁ t) (hT : LocalCirc padT t) (hσ : HasCirc σ.op C) :
    HasCirc (liftOpH G₂ G₁ pad₁ padT) (2 * W + len (B.Cell × Key lam) + len A + C + len σ.T * (t + 1) +
      Fintype.card B.Cell * (2 * len B.Cell + 2 * len σ.Env + 2 * len σ.T) +
      Fintype.card (F2 × B.U) * (len G₁.Pd * t)) := by
  have place : HasCirc (β := B.Cell × Key lam)
      (fun p : LiftInH σ G₂ G₁ => p.2.1.1.2 + G₂.ev (p.1.2.1, fun o => (p.1.2.2 o).1, p.2.1.1.1)) _ :=
    (IsProj.hasCirc (s := 0) (by fun_prop)).add (G₂.ev_circ.comp_proj (by fun_prop))
  have read {V : Str} {T : LiftInH σ G₂ G₁ → B.Cell → V} (h : IsProj T) :
      HasCirc (fun q : LiftInH σ G₂ G₁ × B.Cell × Key lam => T q.1 q.2.1) _ :=
    .lookup (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have low := hσ.comp (place.share ((read (T := fun p => p.1.1) (by fun_prop)).prodMk
    (((read (T := fun p => p.2.1.2.2) (by fun_prop)).add (hT.hasCirc.comp_proj (f := fun q => q.2.2)
      (by fun_prop))).prodMk (IsProj.hasCirc (s := 0) (f := fun q => q.1.2.2) (by fun_prop)))))
  have pads : HasCirc (fun (q : LiftInH σ G₂ G₁ × B.Labels × (σ.X.X → Key lam)) p => pad₁ (q.2.1 p).2) _ :=
    .pi_const fun p => h₁.hasCirc.comp_proj (by fun_prop)
  have out : HasCirc (fun q : LiftInH σ G₂ G₁ × B.Labels × (σ.X.X → Key lam) =>
      evLabelsH G₁ pad₁ q.1.1.2.1 (fun o => (q.1.1.2.2 o).2) q.2.1 q.1.2.1.2.1.1) _ :=
    pads.share (g := fun r : (LiftInH σ G₂ G₁ × B.Labels × (σ.X.X → Key lam)) × (F2 × B.U → G₁.Pd) => G₁.ev
      (Sum.elim r.1.1.1.2.1 fun p => (r.1.2.1 p).1,
      Sum.elim (fun o => (r.1.1.1.2.2 o).2) r.2, r.1.1.2.1.2.1.1)) (G₁.ev_circ.comp_proj (by fun_prop))
  refine (low.share (((IsProj.hasCirc (s := 0) (f := fun q => q.1.2.1.2.1.2) (by fun_prop)).add out).prodMk
    (IsProj.hasCirc (s := 0) (f := fun q => q.2.2) (by fun_prop)))).mono (le_of_eq ?_)
  ring

end Sizes

/-- G is a bound for both garblings and is independent of the lower lock. -/
theorem exists_liftH (hg : GarbleStatementH) : ∃ c, ∀ {lam s M t : ℕ} {ε : ℝ}, SecH lam s ε M t → ∀ {D : Type} [Fintype D]
    (B : Block lam D s ε) {p a e W : ℕ}, B.Small p a e W → ∀ {Pt K : Str} (σ : LockSig lam Pt K B.Labels)
    (A : Str) {S g G : ℕ}, σ.Small S (S * t) g → len A ≤ W → (W + t + p + e * a) ^ c ≤ G → G ≤ M → S ≤ M →
    ∃ L : B.Lift σ A (G * ε), len L.Pd ≤ G ∧ L.sig.Small (8 * a * (S + G)) (8 * a * (S + G) * t) g := by
  obtain ⟨c₀, garble⟩ := hg
  refine ⟨8 * c₀ + 3, fun {lam s M t ε} hs D _ B p a e W hB Pt K σ A S g G hσ hA hG hM hS => ?_⟩
  have hN := hB.bounded (Z := W + t + p + e * a) (by omega) (hB.le_mul.trans (by omega)) (by omega)
  have hC := hB.card_cell
  have ht : t ≤ W + t + p + e * a := by omega
  replace hA : len A ≤ W + t + p + e * a := by omega
  generalize W + t + p + e * a = N at hN hG ht hA
  have ⟨h2, hk, hΘ, hC', hl, hw, hL⟩ : 2 ≤ N ∧ lam ≤ N ∧ Fintype.card B.Θ ≤ N ∧ Fintype.card B.Cell ≤ N ∧
      len B.Cell ≤ N ∧ Fintype.card B.Wd ≤ N ∧ Fintype.card B.Lt ≤ N :=
    ⟨hN.two_le, hN.key, hN.card_Θ, hN.card_cell, hN.len_cell, hN.card_Wd, hN.card_Lt⟩
  have hU : Fintype.card (F2 × B.U) ≤ N := by simpa using hN.card_U
  -- X is a bound for both garblings
  obtain ⟨X, hX⟩ : ∃ X, X = (N ^ 8) ^ c₀ := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Nat.one_le_pow _ _ (by positivity)
  have hNX : 4 * (N * X) ≤ G := by
    rw [pow_add, pow_mul, ← hX] at hG
    nlinarith [Nat.mul_le_mul_right (N * X) (Nat.mul_le_mul h2 h2)]
  have hXN : 2 * X ≤ N * X := Nat.mul_le_mul_right X h2
  have hN1 : N ≤ N * X := Nat.le_mul_of_pos_right N hX1
  have cube : 32 * N ^ 3 ≤ N ^ 8 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 5)).trans_eq (by ring)
  have sq : N * N ≤ N ^ 3 := by nlinarith
  have lin : 2 * N ≤ N * N := Nat.mul_le_mul_right N h2
  obtain ⟨G₂⟩ := garble (X := N ^ 8) hs B.place hN.hasCirc_placeH (by
    have := Nat.mul_le_mul hC' hk
    simp only [len_prod (α := Hot B.Θ), len_prod (α := B.Cell), len_hot, len_fun, Fintype.card_fin, len_F2, mul_one]
    omega) (by omega)
  obtain ⟨G₁⟩ := garble (X := N ^ 8) hs (B.choice A) (hN.hasCirc_choiceH hA) (by
    simp only [len_prod, len_hot, len_fun, len_F2, ZMod.card, Fintype.card_sum]
    omega) (by omega)
  subst hX
  generalize (N ^ 8) ^ c₀ = X at *
  obtain ⟨_, _, _, _, pad₁, h₁, hc₁⟩ := hs.pads G₁.Pd (G₁.len_Pd.trans (by omega))
  obtain ⟨_, _, _, _, padT, hT, hcT⟩ := hs.pads σ.T (hσ.len_T.trans hS)
  have ha : 1 ≤ a := Fintype.card_pos.trans_le hC
  have hP : len (G₂.Pd × G₁.Pd) ≤ 2 * X := by
    have := G₂.len_Pd
    have := G₁.len_Pd
    rw [len_prod]; omega
  have hGa : G ≤ a * G := Nat.le_mul_of_pos_left G ha
  have hSa : S ≤ a * S := Nat.le_mul_of_pos_left S ha
  have size : 8 * a * (S + G) = 8 * (a * S) + 8 * (a * G) := by ring
  refine ⟨liftH G₂ G₁ h₁ hT ?_, hP.trans (by omega), ?_, ?_, hσ.card_X.trans (by omega), hσ.len_ans.trans (by omega),
    (hasCirc_liftOpH G₂ G₁ hc₁ hcT hσ.op_circ).mono ?_, hσ.card_Q⟩
  · have : ((X + Fintype.card B.Cell + (Fintype.card (F2 × B.U) + X) : ℕ) : ℝ) ≤ G := Nat.cast_le.2 (by omega)
    push_cast at this
    nlinarith [hs.nonneg]
  · have := G₂.len_R
    have := G₁.len_R
    have := Nat.mul_le_mul hC hσ.len_T
    change len ((G₂.R × B.Cell × Key lam) × (G₁.R × A) × (B.Cell → σ.T)) ≤ _
    simp only [len_prod (α := G₂.R × B.Cell × Key lam), len_prod (α := G₂.R), len_prod (α := B.Cell),
      len_prod (α := G₁.R × A), len_prod (α := G₁.R), len_fun, Fintype.card_fin, len_F2, mul_one]
    omega
  · have := Nat.mul_le_mul hC hσ.len_Env
    have := Nat.mul_le_mul hw hP
    change len ((B.Cell → σ.Env) × (B.Wd → F2) × (B.Wd → G₂.Pd × G₁.Pd)) ≤ _
    simp only [len_prod (α := B.Cell → σ.Env), len_prod (α := B.Wd → F2), len_fun, len_F2]
    nlinarith
  · have hK : len (B.Cell × Key lam) ≤ 2 * N := by
      simp only [len_prod (α := B.Cell), len_fun, Fintype.card_fin, len_F2]
      omega
    have ht1 := hs.one_le
    calc _ ≤ 2 * X + 2 * N + N + S * t + S * (t + 1) + a * (2 * N + 2 * S + 2 * S) + N * (X * t) := by
          gcongr
          exacts [hσ.len_T, hσ.len_Env, hσ.len_T, G₁.len_Pd]
      _ ≤ (2 * X + 2 * N + N) * t + S * t + S * (t + t) + a * (G + 4 * S) * t + N * X * t := by
          have grow (b : ℕ) : b ≤ b * t := Nat.le_mul_of_pos_right b ht1
          have : a * (2 * N + 2 * S + 2 * S) ≤ a * (G + 4 * S) * t :=
            (Nat.mul_le_mul_left a (by omega)).trans (grow _)
          rw [mul_assoc N]
          exact add_le_add_left (add_le_add (add_le_add (add_le_add_left (grow _) _) (by gcongr)) this) _
      _ = (2 * X + 3 * N + N * X + 3 * S + a * G + 4 * (a * S)) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right t (by omega)

end Pke.Kdm.Block
