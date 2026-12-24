import BlockCiphers.ShortWitnesses.KeysWithoutSampler.SimulatingPointAndPermute
import BlockCiphers.ShortWitnesses.Summation.PseudorandomOneTimePads
import ThreeXors.Background.Circuits.PlacementOnUniversalTopology

/-! Given a pseudorandom generator with long enough output, every circuit with hidden constants has a blind garbling
of polynomial size and with polynomial loss in security (`garbleStatement`). The circuit is laid out on chains,
which are then garbled. A circuit without inputs simply publishes its value. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

theorem hasCirc_chainEv {lam W n t : ℕ} {pad : Key lam → Pads lam W} (h : LocalCirc pad t) :
    HasCirc (fun (p : (Fin n → F2) × (Fin n → Pads lam W) × (Row W → Label lam)) (i : Fin W) =>
      chainEv pad p.1 p.2.1 p.2.2 i) (W ^ 2 * (16 * lam + 24 + len (Pads lam W) * t)) := by
  refine IsProj.comp_circ (g := fun (v : Fin W → F2 × Pads lam W) i => (v i).1) (by fun_prop)
    (hasCirc_chain W (.const _) (by fun_prop) fun i j => ?_)
  split_ifs with hij
  · let r (v : F2 × F2) : Row W := (⟨i, hij.1⟩, ⟨j, hij.2⟩, v)
    have label := HasCirc.cases
      (α := ((Fin n → F2) × (Fin n → Pads lam W) × (Row W → Label lam)) × (F2 × Pads lam W) × F2 × Pads lam W)
      (a := fun p => (p.2.1.1, p.2.2.1)) (f := fun v p => p.1.2.2 (r v) + p.2.1.2 (r v, 0) + p.2.2.2 (r v, 1))
      (IsProj.hasCirc (s := 0) (by fun_prop)) fun v => ((IsProj.hasCirc (s := 0) (by fun_prop)).add
        (IsProj.hasCirc (s := 0) (by fun_prop))).add (IsProj.hasCirc (s := 0) (by fun_prop))
    have read : HasCirc (fun L : Label lam => (L 0, pad (Fin.tail L))) (0 + len (Pads lam W) * t) :=
      (IsProj.apply 0).hasCirc.prodMk (h.hasCirc.comp_proj (IsProj.tail .id))
    refine (read.comp label).mono ?_
    generalize len (Pads lam W) * t = u
    simp only [len_fun, len_F2, len_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  · exact IsProj.hasCirc (by fun_prop)

variable {C I : Type} {O : Str} [Bits C] [Fintype I] {f : C × (I → F2) → O} {s T W : ℕ} {δ : ℝ}

/-- If there are no inputs, the garbling simply publishes the value. -/
theorem garbling_of_isEmpty [IsEmpty I] (hf : HasCirc f T) (hW : T ≤ W) (hδ : 0 ≤ δ) : Nonempty (Garbling f s δ W) :=
  ⟨{ Pd := .of (Empty → F2), R := .of (Empty → F2), Ω := Unit
     gb _ p := (0, f (p.1, 0)), ev _ := 0
     len_Pd := by simp, len_R := by simp
     gb_circ _ := (((IsProj.const _).hasCirc (s := 0)).prodMk (hf.comp_proj (by fun_prop))).mono (by omega)
     ev_circ := (IsProj.const _).hasCirc
     shift _ c := .const (0, f (c, 0))
     sim c x _ := by
      dsimp only
      rw [law_const, law_congr (Y := fun _ => (0, f (c, 0))) fun r => by
        rw [zero_add, Subsingleton.elim r 0, Subsingleton.elim x 0], law_const]
      exact (Indist.refl _).mono le_rfl hδ }⟩

theorem garbleStatement : GarbleStatement := by
  refine ⟨12, fun {lam s M t T ε} hs C I O _ _ f hf W hW hM => ?_⟩
  have hlam := hs.two_le
  have ht := hs.one_le
  have hε := hs.nonneg
  generalize hB : T + len C + Fintype.card I + len O + lam + t = B at hW
  have up {k : ℕ} (hk : k ≤ 12) : B ^ k ≤ W := hW ▸ Nat.pow_le_pow_right (by omega) hk
  rcases isEmpty_or_nonempty I with _ | _
  · exact garbling_of_isEmpty hf (le_trans (by rw [pow_one]; omega) (up (k := 1) (by omega))) (by positivity)
  -- enumerate the inputs and the output bits, then lay out f on the chains
  let n := Fintype.card I
  let m := len O
  let w := n + (T + len C) + m
  let eI : Fin n ≃ I := (Fintype.equivFin I).symm
  let eO : Idx O ≃ Fin m := Finite.equivFin _
  let out := ofBits O eO
  have out_proj : IsProj out := isProj_ofBits eO
  have hn : 1 ≤ n := Fintype.card_pos
  obtain ⟨code, code_proj, run⟩ := placementStatement (s := T + len C) (fun (p : C × (Fin n → F2)) (o : Fin m) =>
    bit (eO.symm o) (f (p.1, fun a => p.2 (eI.symm a)))) (IsProj.comp_circ (g := fun y o => bit (eO.symm o) y)
      (by fun_prop) (hf.comp_proj (by fun_prop))) le_rfl hn
  let table (c : C) (r : Row w) : F2 := code c (rowEquiv _ r)
  -- size bounds
  have four : 4 ≤ B := by omega
  obtain ⟨hw, hl, ht, hm⟩ : w ≤ B ∧ lam ≤ B ∧ t ≤ B ∧ m ≤ B := by omega
  have len_Pd : len (Pads lam w) ≤ B ^ 5 :=
    (by simp; ring : _ = 8 * w * w * (lam + 1)).trans_le (by monomial_bound four)
  have len_R : len (Row w → Label lam) ≤ B ^ 5 :=
    (by simp; ring : _ = 4 * w * w * (lam + 1)).trans_le (by monomial_bound four)
  obtain ⟨pad, hpad, pad_local⟩ := hs.pads (.of (Pads lam w)) (len_Pd.trans ((up (by omega)).trans hM))
  obtain ⟨Ω, _, _, gb, gb_local, shift, sim⟩ := chainStatement (n := n) (N := T + len C) (m := m) pad hpad hn
  refine ⟨{
    Pd := .of (Pads lam w), R := .of (Row w → Label lam), Ω := Ω
    gb ω p := Prod.map id out (gb ω (table p.1, fun a => p.2 (eI a)))
    ev p := out fun o => chainEv pad (fun a => p.1 (eI a)) (fun a => p.2.1 (eI a)) p.2.2 (Fin.natAdd _ o : Fin w)
    len_Pd := len_Pd.trans (up (by omega))
    len_R := len_R.trans (up (by omega))
    gb_circ ω := ?_, ev_circ := ?_, shift ω c := ?_, sim c x act := ?_ }⟩
  · refine IsProj.comp_circ (g := Prod.map id out) (by unfold Prod.map; fun_prop)
      (((gb_local ω).hasCirc.comp_proj (by fun_prop)).mono (le_trans ?_ (up (k := 7) (by omega))))
    rw [len_prod, len_fun (ι := Fin m), Fintype.card_fin, len_F2]
    monomial_bound four
  · refine IsProj.comp_circ (g := fun v : Fin w → F2 => out fun o => v (Fin.natAdd _ o)) (by fun_prop)
      (((hasCirc_chainEv pad_local).comp_proj (f := fun p : (I → F2) × (I → Pads lam w) × (Row w → Label lam) =>
        (fun a => p.1 (eI a), fun a => p.2.1 (eI a), p.2.2)) (by fun_prop)).mono (le_trans ?_ (up le_rfl)))
    monomial_bound four
  · exact EntryShift.comp (g := Prod.map id out) (IsProj.isShift (by unfold Prod.map; fun_prop))
      ((shift ω (table c)).restrict eI.injective)
  · have coins : (law fun p : Ω × (I → F2 → Pads lam w) => (p.1, fun a => p.2 (eI a))) = unif _ :=
      law_bijective ((Equiv.refl Ω).prodCongr (eI.symm.arrowCongr (.refl _))).bijective
    have := (sim (table c) (fun a => x (eI a)) fun a => act (eI a)).map_proj (f := Prod.map id out)
      (by unfold Prod.map; fun_prop)
    rw [law_map, law_map, ← law_comp coins] at this
    have value (o : Fin m) :
        chainVal (table c) (fun a => x (eI a)) (n + (T + len C) + o) = bit (eO.symm o) (f (c, x)) := by
      simpa only [Equiv.apply_symm_apply] using (run_eq_chainVal _ _ o).symm.trans
        (congrFun (run c fun a => x (eI a)) o)
    convert this.mono le_rfl (mul_le_mul_of_nonneg_right (c := (W : ℝ)) ?_ hε) using 2
    · rfl
    · refine funext fun R => Prod.ext rfl (Faithful.inj (funext fun j => ?_))
      simp [bits, LinearBits.bit_add, out, bit_ofBits, value]
    · exact_mod_cast (Nat.pow_le_pow_left hw 2).trans (up (by omega))

/-- A single bound X covering the circuit size and all lengths suffices. -/
theorem GarbleStatement.of_le (h : GarbleStatement) : ∃ c₀, ∀ {lam s M t T X : ℕ} {ε : ℝ}, Sec lam s ε M t →
    ∀ {C I : Type} {O : Str} [Bits C] [Fintype I] (f : C × (I → F2) → O), HasCirc f T →
      T + len C + Fintype.card I + len O + lam + t ≤ X → X ^ c₀ ≤ M →
      Nonempty (Garbling f s ((X ^ c₀ : ℕ) * ε) (X ^ c₀)) := by
  obtain ⟨c₀, h⟩ := h
  refine ⟨c₀, fun hs C I O _ _ f hf hX hM => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hX
  exact h hs f (hf.mono (Nat.le_add_right _ d)) _ (congrArg (· ^ c₀) (by omega)) hM

end Pke.Kdm
