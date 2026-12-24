import BlockCiphers.ShortWitnesses.Summation.DataOfAddedStage
import BlockCiphers.ShortWitnesses.Summation.SizeOfNode

/-! A summation scheme (`Release`) for the later stages, used once for each bit of an encoding, gives a summation
scheme for the bits of the present stage (`Lift.releaseH`). Its size is bounded when the pseudorandom pads are
computed by local circuits (`Lift.small_releaseH`). -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm.Block

open Finset

variable {lam s : ℕ} {ε δ δ' : ℝ} {D : Type} [Fintype D] {B : Block lam D s ε} {Pt K A : Str}
  {σ : LockSig lam Pt K B.Labels} (L : B.Lift σ A δ) (R : Release L.sig B.Θ s δ') {p a e W C N G g t : ℕ}

theorem Lift.len_pad (hB : B.Small p a e W) (hC : Fintype.card R.Call ≤ C) (hG : len L.Pd ≤ G) :
    len (L.Pad R) ≤ lam + e * C * G := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hB.card_bits hC) hG
  simpa using this

/-- The input type of the opening circuit. -/
abbrev Lift.Input : Type := (((B.Lt × B.En) × R.Call) × B.Cell → σ.Env) × (B.deal.Sealed × (B.Lt × B.En → R.Out)) ×
  ((L.Coords R).X → F2) × ((L.queries R).Q → K)

theorem Lift.hasCirc_entries {pad : Key lam → L.Pad R} (hc : LocalCirc pad t) (hB : B.Small p a e W)
    (hR : HasCirc R.op N) (hG : HasCirc B.unsealEntries G) :
    HasCirc (L.entries R pad) (G + (e + 1) * (len (L.Pad R) * t) + e * N) := by
  have pads : HasCirc (fun (p : L.Input R) o => pad (B.unsealEntries (p.2.1.1, fun o => p.2.2.1 (.inl o),
      fun j => p.2.2.1 (.inr ⟨j, R.sum⟩)) o)) ((e + 1) * (len (L.Pad R) * t) + G) :=
    ((HasCirc.pi_const fun o => hc.hasCirc.comp_proj (.apply o)).mono (Nat.mul_le_mul_right _ hB.card_Wd)).comp
      (hG.comp_proj (by fun_prop))
  have later : HasCirc (fun (p : L.Input R × (B.Wd → L.Pad R)) (j : B.Lt × B.En) => R.op
      (fun c => (fun h => p.1.1 ((j, c), h), fun o => p.1.2.2.1 (.inl o), fun o => (p.2 o).2 (j, c)), p.1.2.1.2 j,
        fun a => p.1.2.2.1 (.inr ⟨j, a⟩), fun i => p.1.2.2.2 ⟨j, i⟩)) (e * N) :=
    (HasCirc.pi_const fun j => hR.comp_proj (by fun_prop)).mono (Nat.mul_le_mul_right _ hB.card_bits)
  have out : IsProj fun q : (L.Input R × (B.Wd → L.Pad R)) × (B.Lt × B.En → R.X.X → Key lam) =>
      (Sum.elim (fun o => (q.1.2 o).1) fun a => q.2 a.1 a.2 : (L.Coords R).X → Key lam) := by fun_prop
  exact (pads.share (later.share (out.hasCirc (s := 0)))).mono (by omega)

theorem Lift.small_release {pad : Key lam → L.Pad R} (hpad : Pseudorandom s ε pad) (hc : LocalCirc pad t)
    (hB : B.Small p a e W) (hR : R.Small N g) (hC : Fintype.card R.Call ≤ C) (hG : len L.Pd ≤ G)
    (hW : (e + 1) * (2 * W + 40 * lam + 10) ≤ G) :
    Fintype.card (L.release R hpad).Call ≤ e * a * C ∧
      (L.release R hpad).Small (e * N + (e * a * C + G + (e + 1) * (lam + e * C * G) * t)) (e * g) := by
  have call : Fintype.card (((B.Lt × B.En) × R.Call) × B.Cell) ≤ e * a * C := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.mul_right_comm e]
    exact Nat.mul_le_mul (Nat.mul_le_mul hB.card_bits hC) hB.card_cell
  have copies {n n' : ℕ} (h : n ≤ n') : Fintype.card (B.Lt × B.En) * n ≤ e * n' := Nat.mul_le_mul hB.card_bits h
  have sealed : 8 * e * lam ≤ G := le_trans (by nlinarith [Nat.zero_le (e * W), Nat.zero_le (e * lam)]) hW
  have succ : e + 1 ≤ G := (Nat.le_mul_of_pos_right _ (by omega)).trans hW
  refine ⟨call, call.trans (by omega), ?_, ?_, ?_, ?_⟩
  · have : len (B.deal.Sealed × (B.Lt × B.En → R.Out)) ≤ 8 * e * lam + e * N := by
      rw [len_prod, len_fun (α := R.Out)]
      exact Nat.add_le_add hB.len_sealed (copies hR.len_Out)
    exact this.trans (by omega)
  · have : Fintype.card (B.Wd ⊕ Σ _ : B.Lt × B.En, R.X.X) ≤ e + 1 + e * N := by
      rw [Fintype.card_sum, Fintype.card_sigma, sum_const, card_univ, smul_eq_mul]
      exact Nat.add_le_add hB.card_Wd (copies hR.card_X)
    exact this.trans (by omega)
  · have := Nat.mul_le_mul_left (e + 1) (Nat.mul_le_mul_right t (L.len_pad R hB hC hG))
    refine (L.hasCirc_entries R hc hB hR.op_circ (hB.hasCirc_unsealEntries.mono hW)).mono ?_
    rw [Nat.mul_assoc (e + 1)]
    omega
  · have : Fintype.card (Σ _ : B.Lt × B.En, R.Q.Q) ≤ e * g := by
      rw [Fintype.card_sigma, sum_const, card_univ, smul_eq_mul]
      exact copies hR.card_Q
    exact this

end Pke.Kdm.Block
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm.Block
open Finset
variable {lam s : ℕ} {ε δ δ' : ℝ} {D : Type} [Fintype D] {B : Block lam D s ε} {Pt K A : Str}
  {σ : LockSig lam Pt K B.Labels} (L : B.Lift σ A δ) (R : Release L.sig B.Θ s δ') {p a e W C N G g t : ℕ}
/-- The release for the bits of the present stage. -/
noncomputable def Lift.releaseH {Ωk : Type} [Finite Ωk] [Nonempty Ωk] {dk : Ωk → Key lam} {pad : Key lam → L.Pad R}
    (hpad : Pseudorandom s ε fun ω => pad (dk ω)) :
    Release σ D s (Fintype.card B.Wd * ε + (3 * ε + ε) +
      Fintype.card (B.Lt × B.En) * (Fintype.card R.Call * δ + δ')) where
  Ω := L.Coins R × (F2 → B.Ω) × (B.Wd → F2 → Ωk)
  Call := ((B.Lt × B.En) × R.Call) × B.Cell
  Out := .of (B.deal.Sealed × (B.Lt × B.En → R.Out))
  X := L.Coords R
  Q := L.queries R
  sum := .inl none
  sum_two := id
  sides h := Coord.hasSides_two.sum (.sigma fun _ => R.sides h)
  idx ω c := let h := L.perm (ω.1.2 c.1) c.2
    B.pt (ω.2.1 h.1) (R.idx (ω.1.1 c.1.1) c.1.2, h.2)
  pay ω c b := let h := L.perm (ω.1.2 c.1) c.2
    L.lab (ω.1.2 c.1) (B.part (B.N (ω.2.1 h.1) h.1 (R.idx (ω.1.1 c.1.1) c.1.2, h.2) b) c.1.1)
  sub ω c := R.sub (ω.1.1 c.1.1) c.1.2
  asm ω := L.out R ω.1 (B.deal.sealEntries ω.2.1 fun o b => dk (ω.2.2 o b)) fun o b => pad (dk (ω.2.2 o b))
  mat ω := L.mat R ω.1 fun o b => pad (dk (ω.2.2 o b))
  op := L.entries R pad
  shift ω := (IsShift.const _).prodMk <| .pi fun j => (R.shift _).comp <| .pi fun c =>
    (L.shift _ _ _ _ _).comp <| .pi fun h => .apply _
  secure P env I β := by
    obtain ⟨Ξ, _, _, x, n, G, E, hx, hG, node⟩ := B.deal.nodeH hpad β
    -- the view, written in terms of sealed entries, shares and pads
    let Φ (ξ : L.Coins R × ∀ c, (I c).Ω) (E : B.deal.Sealed) (n : B.deal.Shares) (T : B.Wd → F2 → L.Pad R) :=
      (L.out R ξ.1 E T fun c => (I c).run (L.lab (ξ.1.2 c.1) (B.part
        (n.at (R.idx (ξ.1.1 c.1.1) c.1.2) (L.perm (ξ.1.2 c.1) c.2)) c.1.1)) (R.sub (ξ.1.1 c.1.1) c.1.2) (ξ.2 c),
        L.mat R ξ.1 T)
    have first := Indist.law_prod (Ξ := L.Coins R × ∀ c, (I c).Ω)
      (X := fun p : _ × (F2 → B.Ω) × (B.Wd → F2 → Ωk) =>
        Φ p.1 (B.deal.sealEntries p.2.1 fun a b => dk (p.2.2 a b)) (B.deal.shares β p.2.1) fun a b => pad (dk (p.2.2 a b)))
      (Y := fun p : _ × Ξ × (B.Wd → F2 → L.Pad R) =>
        Φ p.1 (E p.2.1) (n p.2.1) (plant₂ (fun a => pad (G p.2.1 a)) (x p.2.1) p.2.2))
      fun ξ => node (Φ ξ) (fun T => ?_) fun E n => ?_
    · rw [law_right_comm]
      refine Coord.Planted.trans first ?_
      -- with the node fixed, the other coins split according to the bit of the encoding and the call
      let Ω (j : B.Lt × B.En) (c : R.Call) := L.Ω × (B.Wd → F2 → L.Pd) × ∀ h, (I ((j, c), h)).Ω
      let e₂ : Ξ × (B.Wd → F2 → Key lam) × (∀ j, R.Ω × ∀ c, Ω j c) ≃
          (L.Coins R × ∀ c, (I c).Ω) × Ξ × (B.Wd → F2 → L.Pad R) :=
        ⟨fun p => (((fun j => (p.2.2 j).1, fun c => ((p.2.2 c.1).2 c.2).1), fun c => ((p.2.2 c.1.1).2 c.1.2).2.2 c.2),
            p.1, fun o b => (p.2.1 o b, fun c => ((p.2.2 c.1).2 c.2).2.1 o b)),
          fun p => (p.2.1, fun o b => (p.2.2 o b).1, fun j => (p.1.1.1 j, fun c =>
            (p.1.1.2 (j, c), fun o b => (p.2.2 o b).2 (j, c), fun h => p.1.2 ((j, c), h)))), fun _ => rfl, fun _ => rfl⟩
      rw [← law_equiv e₂, law_prod]
      refine Coord.Planted.mix fun ξ => ?_
      choose I' hI' using fun j c =>
        L.sim P (fun h => env ((j, c), h)) (x ξ) (fun o => (pad (G ξ o)).2 (j, c)) fun h => I ((j, c), h)
      have later j := R.replace (I' j) (fun θ => B.term (x ξ) ((n ξ).at θ (B.deal.cell (x ξ) θ)) j) (Ω := Ω j)
        (fun c ω θ a Y => L.make ω.1 j.1 θ a (plant₂ (fun o => (pad (G ξ o)).2 (j, c)) (x ξ) ω.2.1) fun h =>
          (I ((j, c), h)).run (L.lab ω.1 (B.part ((n ξ).at θ (L.perm ω.1 h)) j)) Y (ω.2.2 h))
        fun c θ a Y => hI' j c j θ ((n ξ).at θ) a Y
      have := Coord.Planted.glue (c₀ := .two B.Wd) later (F := fun o => (E ξ, o)) (by fun_prop)
        (fun o => (pad (G ξ o)).1) (x ξ)
        (g' := fun o y => L.entries R pad (env, o, y, fun q => P ((L.queries R).point y q)))
        (good' := fun _ y => y (.inl none) = ∑ j, β j) fun o y hy => ?_
      · refine this.congr fun p => Prod.ext (Prod.ext rfl (funext fun j => ?_)) (funext fun a => ?_)
        · refine congrArg (R.asm _) (funext fun c => congrFun (congrArg (L.make _ _ _ _) (funext₂ fun o b => ?_)) _)
          exact apply_plant₂ (fun τ : L.Pad R => τ.2 (j, c)) ..
        · cases a with
          | inl o => exact funext fun b => (apply_plant₂ Prod.fst ..).trans (congrFun₂ (Coord.plant_two ..).symm o b)
          | inr q => rfl
      · have opened : B.unsealEntries (E ξ, x ξ, fun j => y j R.sum) = G ξ := by
          rw [← hG ξ]; exact congrArg (fun c => B.unsealEntries (E ξ, x ξ, c)) (funext hy)
        refine ⟨hx ξ, fun a _ => ?_, fun j a => ?_⟩
        · exact congrArg (fun G' : B.Wd → Key lam => (pad (G' a)).1) opened
        · simp only [Lift.entries, Sum.elim_inl, Sum.elim_inr, opened]
          exact congrArg (fun w => R.op (_, o j, y j, w) a) (funext fun q => congrArg P (Queries.point_lift ..))
    · refine .prodMk (.prodMk (by fun_prop) <| .pi fun j => (R.shift _).comp <| .pi fun c =>
        (L.shift _ _ _ _ _).comp <| .pi fun h => ((I _).shift _).comp <| .prodMk ((L.lab_shift _).comp ?_) (.const _))
        (.const _)
      unfold part Deal.Shares.at
      fun_prop
    · refine .prodMk (.prodMk (.const _) <| .pi fun j => .comp (R.shift _) <| .pi fun c =>
        (L.shift_pad _ _ _ _ _).map (f := fun τ : L.Pad R => τ.2 (j, c)) (by fun_prop)) (.pi fun o => ?_)
      cases o with
      | inl o => exact .pi fun b => .comp (.fst .id) (.entry o b)
      | inr q => exact .const _

theorem Lift.small_releaseH {Ωk : Type} [Finite Ωk] [Nonempty Ωk] {dk : Ωk → Key lam} {pad : Key lam → L.Pad R}
    (hpad : Pseudorandom s ε fun ω => pad (dk ω)) (hc : LocalCirc pad t)
    (hB : B.Small p a e W) (hR : R.Small N g) (hC : Fintype.card R.Call ≤ C) (hG : len L.Pd ≤ G)
    (hW : (e + 1) * (2 * W + 40 * lam + 10) ≤ G) :
    Fintype.card (L.releaseH R hpad).Call ≤ e * a * C ∧
      (L.releaseH R hpad).Small (e * N + (e * a * C + G + (e + 1) * (lam + e * C * G) * t)) (e * g) := by
  have call : Fintype.card (((B.Lt × B.En) × R.Call) × B.Cell) ≤ e * a * C := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.mul_right_comm e]
    exact Nat.mul_le_mul (Nat.mul_le_mul hB.card_bits hC) hB.card_cell
  have copies {n n' : ℕ} (h : n ≤ n') : Fintype.card (B.Lt × B.En) * n ≤ e * n' := Nat.mul_le_mul hB.card_bits h
  have sealed : 8 * e * lam ≤ G := le_trans (by nlinarith [Nat.zero_le (e * W), Nat.zero_le (e * lam)]) hW
  have succ : e + 1 ≤ G := (Nat.le_mul_of_pos_right _ (by omega)).trans hW
  refine ⟨call, call.trans (by omega), ?_, ?_, ?_, ?_⟩
  · have : len (B.deal.Sealed × (B.Lt × B.En → R.Out)) ≤ 8 * e * lam + e * N := by
      rw [len_prod, len_fun (α := R.Out)]
      exact Nat.add_le_add hB.len_sealed (copies hR.len_Out)
    exact this.trans (by omega)
  · have : Fintype.card (B.Wd ⊕ Σ _ : B.Lt × B.En, R.X.X) ≤ e + 1 + e * N := by
      rw [Fintype.card_sum, Fintype.card_sigma, sum_const, card_univ, smul_eq_mul]
      exact Nat.add_le_add hB.card_Wd (copies hR.card_X)
    exact this.trans (by omega)
  · have := Nat.mul_le_mul_left (e + 1) (Nat.mul_le_mul_right t (L.len_pad R hB hC hG))
    refine (L.hasCirc_entries R hc hB hR.op_circ (hB.hasCirc_unsealEntries.mono hW)).mono ?_
    rw [Nat.mul_assoc (e + 1)]
    omega
  · have : Fintype.card (Σ _ : B.Lt × B.En, R.Q.Q) ≤ e * g := by
      rw [Fintype.card_sigma, sum_const, card_univ, smul_eq_mul]
      exact copies hR.card_Q
    exact this

end Pke.Kdm.Block
