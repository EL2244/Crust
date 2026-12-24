import NashFromLpn.Boxes.Spare
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# Changing the output at a random leaf (Lemma 7.2)

The simulator may lie about the value at a leaf, if that leaf is random and secret. The proof puts the lie into the spare box,
which makes it true, and then finds that the spare box looks random anyway. The key `κ[z] + H z` has one term for each of these
two moves.
-/

noncomputable section
namespace NashFromLpn.Spare
open Complexity Cryptography PathHiding Matrix

section
variable {N D : ℕ} {X Out : Type} [Bits X] [Bits Out] [AddCommGroup Out] [LinearBits Out] [Coded (Idx Out)] [Finite Out]
  {G : Generator N} {P : TreeProgram X Out} {E : SimEncoding (State N D X Out) Out D} {A : Budget}

variable (G P E) in
/-- The generator and the encoding are small, and as secure as the budget says. -/
structure Secure (A : Budget) : Prop where
  generator : SecureGenerator A G
  size : E.HasSize A.size
  simulatable : E.Simulatable (program G P D) A.S A.ε
  depth : D ≤ A.size
  box : len (Box N Out) ≤ A.size
  tiny : 1 / 2 ^ N ≤ A.ε

/-- **Lemma 7.2(b).** Given the truth, the simulator works at every leaf. -/
theorem simulate_truth (h : Secure G P E A) (a : X) (z : Str D) :
    law (publish E a) ∼[A, 2] law (simulate G E z (P.coPath a z) (P.value a z)) := by
  rw [law_prod (publish E a), law_prod (simulate G E z _ _)]
  refine Alike.fix_unless (k := 0) 1 ((rarely_opens G).trans (by simpa using h.tiny)) fun (κ, H, v) shut => .of_indist ?_
  have simulated := h.simulatable (a, 0, κ, H, v) z
  rwa [coPath_eq, value_of_not_opens G P a κ H v z shut] at simulated

end

/-- The leftover hash lemma. If the leaf has `3 N` random bits, then its key is nearly uniform even if `κ` and `H` are known. -/
theorem key_close_uniform {N D : ℕ} {Z : Str (3 * N) → Str D} (distinct : Function.Injective Z) (κ : Str D → Str N) :
    Close (1 / 2 ^ N) ((unif (Matrix (Fin N) (Fin D) F2)).bind fun H => law fun u => (H, κ (Z u) + H *ᵥ Z u))
      ((unif _).prod (unif _)) := by
  have universal : (law fun (H : Matrix (Fin N) (Fin D) F2) u => κ (Z u) + H *ᵥ Z u).IsUniversalHash :=
    isUniversalHash_of_law_sub fun u u' ne => by
      simp only [add_sub_add_comm, ← mulVec_sub]
      exact (law_comp (law_mulVec (m := Fin N) (v := Z u - Z u') (sub_ne_zero.2 (distinct.ne ne))) _).trans
        (law_add_left (κ (Z u) - κ (Z u')))
  refine (leftover_hash universal ((unif _).collision_le fun u => (mass_unif u).le)).mono ?_
  have square : (Fintype.card (Str N) * (1 / Fintype.card (Str (3 * N))) : ℝ) = (1 / 2 ^ N) ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_mul']
    field_simp
  rw [square, Real.sqrt_sq (by positivity)]
  exact half_le_self (by positivity)

/-- The coins may be drawn one after another. -/
private theorem law_extra {α K M V R : Type} [Finite K] [Nonempty K] [Finite M] [Nonempty M] [Finite V] [Nonempty V] [Finite R]
    [Nonempty R] (f : (K × M × V) × R → α) :
    law f = (unif M).bind fun H => (unif K).bind fun κ => (unif V).bind fun v => law fun ρ => f ((κ, H, v), ρ) := by
  rw [law_prod, Law.bind_comm, ← unif_prod_unif, ← unif_prod_unif]
  rfl

/-- **Lemma 7.2(c).** At a uniform one of `2 ^ (3 N)` leaves, the simulator may be given any value `o`. -/
theorem simulate_lie : ∃ e, ∀ {N D : ℕ} {X Out : Type} [Bits X] [Bits Out] [AddCommGroup Out] [LinearBits Out] [Coded (Idx Out)]
    [Finite Out] {G : Generator N} {P : TreeProgram X Out} {E : SimEncoding (State N D X Out) Out D} {A : Budget},
    Secure G P E A → ∀ (a : X) (o : Out) (Z : Str (3 * N) → Str D), Function.Injective Z →
      ((unif _).bind fun u => law (simulate G E (Z u) (P.coPath a (Z u)) o)) ∼[A, e] law (publish E a) := by
  apply Exists.intro
  intro N D X Out _ _ _ _ _ _ G P E A h a o Z distinct
  have depth := h.depth
  let key (κ : Str N) (H : Matrix (Fin N) (Fin D) F2) (u : Str (3 * N)) := (tree G).walk κ (List.ofFn (Z u)) + H *ᵥ Z u
  let simulated u H (Kv : (Fin D → Str N) × Box N Out) := E.sim (Z u) (siblings (Z u) (P.coPath a (Z u)) Kv.1 H Kv.2) o
  let encoded κ H v := E.enc (a, 0, κ, H, v)
  exact calc (unif _).bind fun u => law (simulate G E (Z u) (P.coPath a (Z u)) o)
    -- Step 1: store `o` in the spare box. The simulator sees only the punctured key, so `κ[z]` hides it.
    _ ∼[A, _] ((unif _).bind fun u => (unif _).bind fun H => (unif _).bind fun κ =>
        law (simulated u H (puncture G D κ (List.ofFn (Z u)), filled G o (key κ H u)))) :=
      .fix fun u => (Alike.fix fun H =>
        (punctured_key.choose_spec h.generator h.box D (List.ofFn (Z u)) (List.length_ofFn.trans_le depth) (H *ᵥ Z u)
          (0, o)).symm.bind (.of_small (unif _) (F := simulated u H) (by unfold simulated siblings; small [h.size.sim]))).congr
            (law_extra _) rfl
    -- Step 2: undo the simulation, which now tells the truth.
    _ ∼[A, 0] ((unif _).bind fun u => (unif _).bind fun H => (unif _).bind fun κ => law (encoded κ H (filled G o (key κ H u)))) :=
      .fix fun u => .fix fun H => .fix fun κ => .symm <| .of_indist <| by
        simpa only [coPath_eq, key, value_filled] using h.simulatable (a, 0, κ, H, filled G o (key κ H u)) (Z u)
    _ = (unif _).bind fun κ => (unif _).bind fun H => (unif _).bind fun u => law (encoded κ H (filled G o (key κ H u))) := by
      rw [Law.bind_comm]
      simp only [Law.bind_comm (unif (Str (3 * N))) (unif (Str N))]
      rw [Law.bind_comm]
    -- Step 3: the leaf now occurs only in the key, which `H z` makes uniform.
    _ ∼[A, 0] ((unif _).bind fun κ => (unif _).bind fun H => (unif _).bind fun k => law (encoded κ H (filled G o k))) :=
      .fix fun κ => .of_close ((key_close_uniform distinct fun z => (tree G).walk κ (List.ofFn z)).bind_left
        fun Hk => law (encoded κ Hk.1 (filled G o Hk.2))) h.tiny
    -- Step 4: under a uniform key, the spare box looks uniform.
    _ ∼[A, _] law (publish E a) :=
      (Alike.fix fun κ => Alike.fix fun H => (masked_alike.choose_spec h.generator h.box (0, o)).bind
        (.of_small (unif _) (F := encoded κ H) (by unfold encoded; small [h.size.encoding]))).congr rfl
          ((law_extra _).trans (Law.bind_comm ..))

/-- **If a path is random and secret, then the program may be changed along it, output and all.** -/
theorem change_random_path : ∃ e, ∀ {N D : ℕ} {X Out : Type} [Bits X] [Bits Out] [AddCommGroup Out] [LinearBits Out]
    [Coded (Idx Out)] [Finite Out] {G : Generator N} {P : TreeProgram X Out} {E : SimEncoding (State N D X Out) Out D}
    {A : Budget}, Secure G P E A → ∀ (a : X) (o : Out) (Z : Str (3 * N) → Str D) (changed : Str (3 * N) → X),
      Function.Injective Z → (∀ u, P.coPath (changed u) (Z u) = P.coPath a (Z u) ∧ P.value (changed u) (Z u) = o) →
        law (publish E a) ∼[A, e] (unif _).bind fun u => law (publish E (changed u)) := by
  obtain ⟨e, lie⟩ := simulate_lie
  refine ⟨e + 2 + 1, fun h a o Z changed distinct agree => (lie h a o Z distinct).symm.trans (.fix fun u => ?_)⟩
  simpa only [agree] using (simulate_truth h (changed u) (Z u)).symm

end NashFromLpn.Spare
