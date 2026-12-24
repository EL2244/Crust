import CircuitMinimization.Sums.Solver.OneSided
import CircuitMinimization.Sums.Solver.TwoSided

/-! # A solver of the hint problem finds what is planted

When the oracle of a planting has a small circuit, the decoder can answer its own queries, and a ciphertext with uniform labels is an
instance of the hint problem. The solver finds its hidden bits, among them f z. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str Coord)

variable {C : Cipher} {n Z y : ℕ} (solver : Notions.HintSolved n (n ^ 3) Z) (t_le : C.t ≤ y) (n_le : n ≤ Z) (secure : Z ^ 15 ≤ C.S)
include solver t_le n_le secure

/-- The solver finds any hidden bit of a small instance whose labels are keys. -/
theorem finds_bit (room : y ^ 36 ≤ n) {X : Coord} {D : Str} {g : D → (X.X → F2) → X.X → C.Key}
    (circuit : HasCirc (fun p : D × _ => g p.1 p.2) y) (few : Fintype.card X.X ≤ y) (short : len D ≤ y) (a : X.X) :
    X.Finds g (· a) (Z ^ 15) (1 / 16 + (Z ^ 11 : ℕ) * C.ε) := by
  have lam_le := C.lam_le.trans t_le
  have big : 24 ≤ y := C.long_keys.trans lam_le
  have below {m : ℕ} (k : ℕ) (h : m ≤ y ^ k) (hk : k ≤ 36 := by decide) : m ≤ Z :=
    h.trans ((Nat.pow_le_pow_right (by omega) hk).trans (room.trans n_le))
  have yZ : y ≤ Z := below 1 (pow_one y).ge
  have bigZ : 24 ≤ Z := by omega
  -- The labels are lengthened to lists of elements of a large field.
  obtain ⟨K⟩ := exists_binField (h := Fintype.card X.X + (C.lam + 5)) (by omega)
  have card : 2 ^ Fintype.card X.X * 32 ≤ Fintype.card K := by
    rw [K.card, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.le_add_left 5 _))
  obtain ⟨ξ⟩ : Nonempty (Option X.X ↪ K) := Function.Embedding.nonempty_of_card_le (by
    have := Nat.lt_two_pow_self (n := Fintype.card X.X)
    rw [Fintype.card_option]
    omega)
  have field : len K ≤ y ^ 2 := by rw [K.len_eq]; monomial_bound big
  let P : Str := .of (X.Pad K)
  let D' : Str := .of (D × (X.X → F2 → (C.on P).Ct))
  have cost : C.t * (len P + 1) ≤ y ^ 5 := by simp only [P, len_prod, len_fun]; monomial_bound big
  have text := (C.on P).short.trans cost
  let g' (d : D') (x : X.X → F2) (a : X.X) : X.Pad K := (C.on P).dec (g d.1 x a, d.2 a (x a))
  have circuit' : HasCirc (fun p : D' × _ => g' p.1 p.2) (y ^ 7) := by
    let S := ((D × (X.X → F2 → (C.on P).Ct)) × (X.X → F2)) × (X.X → C.Key)
    have each (a : X.X) := ((C.on P).circuit.mono cost).comp
      ((IsProj.hasCirc (f := fun s : S => s.2 a) (s := 0) (by unfold S; fun_prop)).prodMk
        ((IsProj.hasCirc (f := fun s : S => s.1.1.2 a) (s := 0) (by unfold S; fun_prop)).lookup
          (IsProj.hasCirc (f := fun s : S => s.1.2 a) (s := 0) (by unfold S; fun_prop))))
    refine ((circuit.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)).share (.pi_const each)).mono ?_
    rw [ZMod.card, len_F2]
    monomial_bound big
  have two_sided := finds_all solver C (D := .of (D' × (X.X → X.X → K))) (E := .of K) (y := y ^ 9)
    (g := fun d x => X.opened ξ (g' d.1 x) d.2 x) (K.len_eq.ge.trans' (by omega))
    (((Coord.hasCirc_opened ξ).comp ((circuit'.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)).prodMk
      ((IsProj.id.fst.snd.prodMk IsProj.id.snd).hasCirc (s := 0)))).mono (by monomial_bound big))
    (by monomial_bound big) (by monomial_bound big) (by rwa [← pow_mul]) n_le (le_trans (by monomial_bound bigZ) secure)
  have one_sided : X.Finds g' (· a) (Z ^ 14) (1 / 32 + (Z ^ 10 : ℕ) * C.ε + 1 / 32) := by
    refine (finds_of_two_sided ξ (circuit'.mono (below 7 le_rfl)) a two_sided).mono ?_ (add_le_add le_rfl ?_)
    · have : len D' ≤ Z := below 7 (by simp only [D', len_prod, len_fun, ZMod.card]; monomial_bound big)
      have := below 2 field
      have := few.trans yZ
      monomial_bound bigZ
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul]
      exact_mod_cast card
  refine (finds_of_longer law_id P .id (g := g) (m := Z) one_sided (le_trans (by monomial_bound bigZ) secure)
    (below 7 (by monomial_bound big))).mono (by monomial_bound bigZ) ?_
  have : ((Z ^ 10 : ℕ) + Z : ℝ) ≤ (Z ^ 11 : ℕ) := by rw [← Nat.cast_add]; exact Nat.cast_le.2 (by monomial_bound bigZ)
  linarith [mul_le_mul_of_nonneg_right this C.ε_nonneg]

/-- **What can be planted with an easy oracle is easy,** if the hint problem is. -/
theorem Planting.hasCirc {G A : Str} {O : G → F2} {f : A → F2} (P : Planting C O f y y) (easy : HasCirc O y) (short : len G ≤ y)
    (input : len A ≤ y) (room : y ^ 108 ≤ n) (negligible : (Z ^ 15 : ℕ) * C.ε ≤ 1) : HasCirc f (Z ^ 20) := by
  classical
  have big : 24 ≤ y := (C.long_keys.trans C.lam_le).trans t_le
  have yZ : y ≤ Z := (Nat.le_self_pow (by omega) y).trans (room.trans n_le)
  have bigZ : 24 ≤ Z := by omega
  obtain ⟨text, few, queries, decoder⟩ := P.small
  let X : Coord := ⟨P.format.X ⊕ P.format.Q × Idx G, Sum.elim (fun _ => True) fun _ => False⟩
  let labels (U : X.X → F2 → C.Key) : P.format.Labels := (fun a => U (.inl a) 1, fun q j => U (.inr (q, j)))
  let points (x : X.X → F2) := strings G fun i => x (.inr i)
  let flat (v : V 0 × P.format.Selection) : X.X → C.Key := Sum.elim v.2.1 fun i => v.2.2 i.1 i.2
  let g (c : P.format.Ct) (x : X.X → F2) := flat (P.format.dec (c, (fun a => x (.inl a), points x), fun q => O (points x q)))
  have free : IsProj points := (isProj_strings G).comp (by fun_prop)
  have answers : HasCirc (fun (p : P.format.Ct × (X.X → F2)) q => O (points p.2 q)) (Fintype.card P.format.Q * y) :=
    .pi_const fun q => easy.comp_proj ((IsProj.apply q).comp (free.comp IsProj.id.snd))
  have arrange : IsProj fun s : (P.format.Ct × (X.X → F2)) × (P.format.Q → F2) =>
      (s.1.1, (fun a => s.1.2 (.inl a), points s.1.2), s.2) :=
    .prodMk IsProj.id.fst.fst (.prodMk (.prodMk (by fun_prop) (free.comp IsProj.id.fst.snd)) IsProj.id.snd)
  have flatten : IsProj flat := .sumElim IsProj.id.snd.fst (by fun_prop)
  have circuit : HasCirc (fun p : P.format.Ct × _ => g p.1 p.2) (Fintype.card P.format.Q * y + y) :=
    answers.share (flatten.comp_circ (decoder.comp_proj arrange))
  obtain ⟨R, _, _, solve, small, solves⟩ := finds_bit solver (y := y ^ 3) (by monomial_bound big) n_le secure (by rwa [← pow_mul])
    (X := X) (circuit.mono (by monomial_bound big))
    (by simp only [X, Fintype.card_sum, Fintype.card_prod, card_idx]; monomial_bound big) (by monomial_bound big) (.inl P.out)
  obtain ⟨Ω, enc, affine, near⟩ := Prepared.together fun U => P.prepared (labels U)
  -- Run the solver on the prepared ciphertext. A majority of such runs, with fixed coins, is always right.
  refine (hasCirc_of_random (A := fun (p : R × (X.X → F2 → C.Key) × Ω) z => solve p.1 (enc p.2.1 p.2.2 z, p.2.1))
    (fun p => (small p.1).comp ((affine _ _).hasCirc.prodMk ((IsProj.const _).hasCirc (s := 0)))) fun z => ?_).mono
    (by have := text.trans yZ; have := input.trans yZ; monomial_bound bigZ)
  let I := P.simulator z
  let x (ξ : I.Ξ) : X.X → F2 := Sum.elim (I.witness ξ).1 fun i => bit i.2 ((I.witness ξ).2 i.1)
  have simulated : C.Near y (law fun p : (X.X → F2 → C.Key) × Ω => (enc p.1 p.2 z, p.1))
      (law fun p : (X.X → F2 → C.Key) × I.Ξ => (I.run (labels p.1) 0 p.2, p.1)) :=
    Indist.law_prod fun U => by
      have := Indist.map_proj (near U z) (f := fun c => (c, U)) (by fun_prop)
      rwa [law_map, law_map] at this
  have plant (ξ : I.Ξ) : (law fun p : (X.X → C.Key) × (X.X → F2 → C.Key) => X.plant p.1 (x ξ) p.2) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun p : (X.X → C.Key) × (X.X → F2 → C.Key) => X.plant p.1 (x ξ) p.2) fun p q =>
      funext fun a => funext fun b => by simp only [Pi.add_apply, Coord.plant]; split_ifs <;> rfl)
      fun U => ⟨(fun a => U a (x ξ a), U), funext fun a => funext fun b => ite_eq_right_iff.2 fun h => by rw [h.1]⟩
  have split : (law fun p : (I.Ξ × (X.X → C.Key)) × (X.X → F2 → C.Key) => (X.plant p.1.2 (x p.1.1) p.2, p.1.1)) = unif _ :=
    (law_comp (reorder (fun p : (I.Ξ × (X.X → C.Key)) × (X.X → F2 → C.Key) => ((p.1.2, p.2), p.1.1))
      fun p => ((p.2, p.1.1), p.1.2)) fun p => (X.plant p.1.1 (x p.2) p.1.2, p.2)).trans ((law_comp_fst plant fun p => p).trans law_id)
  refine ((simulated.recoin law_id split).error_le (fun r => (small r).mono secure) (η := 1 / 16 + (Z ^ 11 : ℕ) * C.ε) ?_).trans ?_
  · -- The simulator reads only the selected labels, and the decoder recovers them.
    rintro ⟨ξ, Λ⟩
    have selected (U) : I.run (labels (X.plant Λ (x ξ) U)) 0 ξ = I.run (labels fun a _ => Λ a) 0 ξ := by
      refine congrArg (I.write ξ · 0) (Prod.ext (funext fun a => ?_) (funext fun q => funext fun j => ite_eq_left ⟨rfl, (·.1)⟩))
      rcases F2.eq_zero_or_one ((I.witness ξ).1 a) with h | h <;> simp [Format.select, labels, Coord.plant, x, h]
    have decoded (U) : X.plant (g (I.run (labels fun a _ => Λ a) 0 ξ) (x ξ)) (x ξ) U = X.plant Λ (x ξ) U := by
      have opens : g (I.run (labels fun a _ => Λ a) 0 ξ) (x ξ) = flat (0, P.format.select (labels fun a _ => Λ a) (I.witness ξ)) := by
        simp only [g, points, x, Sum.elim_inl, Sum.elim_inr, strings_bits]
        exact congrArg flat (I.opens ξ _ 0)
      rw [opens]
      funext a b
      refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
      rcases a with a | a
      exacts [ite_eq_left (F2.eq_one_of_ne_zero fun zero => h.2 ⟨trivial, zero⟩), rfl]
    have := solves (I.run (labels fun a _ => Λ a) 0 ξ) (x ξ)
    simp only [decoded] at this
    simp only [selected]
    exact P.value z ξ ▸ this
  · have : (8 * ((Z ^ 11 : ℕ) + y) : ℝ) ≤ (Z ^ 15 : ℕ) := by exact_mod_cast (by monomial_bound bigZ : 8 * (Z ^ 11 + y) ≤ Z ^ 15)
    linarith [mul_le_mul_of_nonneg_right this C.ε_nonneg]

end CircuitMinimization.Sums
