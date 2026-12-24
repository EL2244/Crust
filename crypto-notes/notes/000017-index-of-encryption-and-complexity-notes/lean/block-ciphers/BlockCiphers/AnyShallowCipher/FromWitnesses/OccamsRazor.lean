import BlockCiphers.AnyShallowCipher.Formulas

/-! Occam's razor. A shallow verifier checks that a key agrees with given values, a circuit that decides whether such a
key exists finds one bit by bit, and any key that agrees on enough inputs predicts well. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Natural Classical
variable {v p m M : ℕ}

def cpt (φ : KeyedFormula v p) (key : V v) (x : V p) : F2 := ev φ (Sum.elim key x)
abbrev Sm (m p : ℕ) : Type := Fin m × Option (Fin p) → F2
def Cons (φ : KeyedFormula v p) (y : Sm m p) (key : V v) : Prop := ∀ q, y (q, none) = cpt φ key fun j => y (q, some j)
abbrev Ix (m p v : ℕ) : Type := (Fin m × Option (Fin p)) ⊕ (Fin v ⊕ Fin v)
def Ok (φ : KeyedFormula v p) (y : Ix m p v → F2) (key : V v) : Prop :=
  Cons φ (fun u => y (.inl u)) key ∧ ∀ i, y (.inr (.inl i)) = 1 → key i = y (.inr (.inr i))

theorem f2 : ∀ b : F2, b = 0 ∨ b = 1 := by decide
theorem prod_one {τ : Type} [Fintype τ] (g : τ → F2) : ∏ i, g i = 1 ↔ ∀ i, g i = 1 :=
  ⟨fun h i => (f2 (g i)).resolve_left fun z => by rw [Finset.prod_eq_zero (Finset.mem_univ i) z] at h; exact absurd h (by decide),
    fun h => Finset.prod_eq_one fun i _ => h i⟩

theorem verifier (φ : KeyedFormula v p) (ι : Ix m p v → Fin M) {e : ℕ} (hm : m ≤ 2 ^ e) (hv : v ≤ 2 ^ e) :
    ∃ ψ : Formula (Fin M ⊕ Fin v), ψ.depth ≤ φ.depth + e + 3 ∧ ∀ y key, ψ.val (Sum.elim y key) = 1 ↔ Ok φ (fun u => y (ι u)) key := by
  have a (q : Fin m) : Dep (φ.depth + 2) fun z : Fin M ⊕ Fin v → F2 =>
      z (.inl (ι (.inl (q, none)))) + cpt φ (fun i => z (.inr i)) (fun j => z (.inl (ι (.inl (q, some j))))) + 1 := by
    have := Dep.formula (ι := Fin M ⊕ Fin v) (d := 0) (g := Sum.elim (fun i z => z (.inr i)) fun j z => z (.inl (ι (.inl (q, some j)))))
      (by rintro (i | i) <;> exact Dep.var _ _) φ
    refine ((Dep.op (fun a b => a + b + 1) (Dep.var _ (.inl (ι (.inl (q, none))))) this).mono (by omega)).congr fun z => ?_
    congr 2
    exact congrArg φ.val (funext fun i => by rcases i with i | i <;> rfl)
  have b (i : Fin v) : Dep (φ.depth + 2) fun z : Fin M ⊕ Fin v → F2 =>
      z (.inl (ι (.inr (.inl i)))) * (z (.inr i) + z (.inl (ι (.inr (.inr i))))) + 1 :=
    (Dep.op (fun a b => a * b + 1) (Dep.var 1 _) (Dep.op (· + ·) (Dep.var 0 _) (Dep.var 0 _))).mono (by omega)
  obtain ⟨ψ, d, eq⟩ := Dep.op (· * ·) (Dep.prod a e Finset.univ (by simpa using hm)) (Dep.prod b e Finset.univ (by simpa using hv))
  refine ⟨ψ, d.trans (by omega), fun y key => ?_⟩
  have m1 : ∀ a b : F2, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have m2 : ∀ a b : F2, a + b + 1 = 1 ↔ a = b := by decide
  have m3 : ∀ a b c : F2, a * (b + c) + 1 = 1 ↔ (a = 1 → b = c) := by decide
  refine (iff_of_eq (congrArg (fun t : F2 => t = 1) (eq (Sum.elim y key)).symm)).trans ?_
  simp only [m1, prod_one, m2, m3]
  rfl

theorem search (φ : KeyedFormula v p) {ι : Ix m p v → Fin M} (inj : Function.Injective ι) {D : V M → F2} {s : ℕ} (circ : HasCirc D s)
    (hD : ∀ y, D y = if ∃ key, Ok φ (fun u => y (ι u)) key then 1 else 0) :
    ∃ Sr : Sm m p → V v, HasCirc Sr (v * (s + 1)) ∧ ∀ y, (∃ key, Cons φ y key) → Cons φ y (Sr y) := by
  let raw (i : ℕ) (a : Sm m p × V v) : Ix m p v → F2 :=
    Sum.elim a.1 (Sum.elim (fun j => if j.val ≤ i then 1 else 0) fun j => if j.val = i then 0 else a.2 j)
  let inst (i : ℕ) (a : Sm m p × V v) : V M := Function.extend ι (raw i a) 0
  have at' (i a u) : inst i a (ι u) = raw i a u := inj.extend_apply ..
  let step (i : ℕ) (a : Sm m p × V v) : V v := fun j => if j.val = i then D (inst i a) + 1 else a.2 j
  let st : ℕ → Sm m p → V v := fun i y => Nat.rec 0 (fun i S => step i (y, S)) i
  have pr (i) : IsProj (inst i) := .extend _ (.sumElim IsProj.id.fst (.sumElim (.const _)
    (.pi fun j => .ite _ (.const _) ((IsProj.apply j).comp IsProj.id.snd)))) (.const _)
  have cs (i) : HasCirc (step i) (s + 1) := by
    have one : HasCirc (fun a => D (inst i a) + 1) (s + 1) :=
      ((circ.comp_proj (pr i)).op (fun p _ => p + 1) (IsProj.hasCirc (s := 0) (.const 0))).mono (by omega)
    have two : IsProj fun b : (Sm m p × V v) × F2 => (fun j => if j.val = i then b.2 else b.1.2 j : V v) :=
      .pi fun j => .ite _ IsProj.id.snd ((IsProj.apply j).comp IsProj.id.fst.snd)
    exact (one.share (two.hasCirc (s := 0))).mono (by omega)
  refine ⟨st v, ?_, fun y h0 => ?_⟩
  · simpa using HasCirc.iterate (st := st) (step := step) (n := v) ((IsProj.const 0).hasCirc (s := 0)) (fun i _ => cs i) fun i _ x => rfl
  have inv : ∀ i, ∃ key, Cons φ y key ∧ ∀ j : Fin v, j.val < i → key j = st i y j := by
    intro i
    induction i with
    | zero => exact let ⟨k, hk⟩ := h0; ⟨k, hk, fun j h => absurd h (Nat.not_lt_zero _)⟩
    | succ i ih =>
      have e (j : Fin v) : st (i + 1) y j = if j.val = i then D (inst i (y, st i y)) + 1 else st i y j := rfl
      have ok (key) : Ok φ (fun u => inst i (y, st i y) (ι u)) key ↔
          Cons φ y key ∧ ∀ j : Fin v, j.val ≤ i → key j = if j.val = i then 0 else st i y j := by
        simp only [at', Ok, raw, Sum.elim_inl, Sum.elim_inr]
        refine and_congr Iff.rfl (forall_congr' fun j => ?_)
        by_cases h : j.val ≤ i <;> simp [h]
      by_cases ex : ∃ key, Ok φ (fun u => inst i (y, st i y) (ι u)) key
      · obtain ⟨key, hk⟩ := id ex
        rw [ok] at hk
        refine ⟨key, hk.1, fun j hj => ?_⟩
        rw [e, hD, ite_eq_left ex, hk.2 j (by omega)]
        split
        · decide
        · rfl
      · obtain ⟨key, hk, pre⟩ := ih
        refine ⟨key, hk, fun j hj => ?_⟩
        rw [e, hD, ite_eq_right ex]
        split
        · next hji =>
          refine (f2 (key j)).elim (fun z => absurd ⟨key, (ok key).2 ⟨hk, fun j' hj' => ?_⟩⟩ ex) fun o => o.trans (by decide)
          split
          · next h => rw [show j' = j from Fin.ext (h.trans hji.symm), z]
          · exact pre j' (by omega)
        · exact pre j (by omega)
  obtain ⟨key, hk, pre⟩ := inv v
  rwa [show key = st v y from funext fun j => pre j j.2] at hk

def smp (φ : KeyedFormula v p) (key : V v) (xs : Fin m → V p) : Sm m p := fun u => u.2.elim (cpt φ key (xs u.1)) (xs u.1)
def Bad (φ : KeyedFormula v p) (Q : ℕ) (xs : Fin m → V p) : Prop := ∃ u : V v × V v,
  1 / (Q : ℝ) ≤ (unif (V p)).pr (fun x => cpt φ u.2 x ≠ cpt φ u.1 x) ∧ ∀ q, cpt φ u.1 (xs q) = cpt φ u.2 (xs q)

theorem rare_bad (φ : KeyedFormula v p) {Q T : ℕ} (hQ : 0 < Q) (h : 2 * Q * (T + 2 * v) ≤ m) : Rare T (Bad (m := m) φ Q) := by
  refine Rare.exists fun u => ?_
  by_cases far : 1 / (Q : ℝ) ≤ (unif (V p)).pr (fun x => cpt φ u.2 x ≠ cpt φ u.1 x)
  · refine (rare_card_le (ι := Fin m) (t := 0) hQ far (by simpa [two_mul v] using h)).mono fun xs hx => ?_
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun q _ ne => ne (hx.2 q).symm
  · exact rare_of_forall_not _ fun xs hx => far hx.1

/-- The learner: search, then evaluate. -/
theorem learner (φ : KeyedFormula v p) {Sr : Sm m p → V v} {s : ℕ} (circ : HasCirc Sr s) :
    HasCirc (fun a : Sm m p × V p => cpt φ (Sr a.1) a.2) (s + 2 ^ φ.depth) := by
  obtain ⟨t, ht, c⟩ := circ_formula (α := (Sm m p × V p) × V v) (g := fun i b => Sum.elim b.2 b.1.2 i)
    (fun i => (IsProj.apply i).comp (.sumElim IsProj.id.snd IsProj.id.fst.snd)) φ
  exact ((circ.comp_proj IsProj.id.fst).share c).mono (by omega)

theorem prob_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {l : List Ω} (h : Full l) {P : Ω → Prop} {E : ℕ}
    (le : (unif Ω).pr P ≤ 1 / (E : ℝ)) : prob l P ≤ 1 / (E : Rat) := by
  rw [← Bridge.prob_eq h, ← Rat.cast_le (K := ℝ), Pke.prob_eq]
  push_cast
  exact le

theorem good (φ : KeyedFormula v p) {Sr : Sm m p → V v} (hS : ∀ y, (∃ key, Cons φ y key) → Cons φ y (Sr y)) {Q : ℕ} {xs : Fin m → V p}
    (h : ¬Bad φ Q xs) (key : V v) : (unif (V p)).pr (fun x => cpt φ (Sr (smp φ key xs)) x ≠ cpt φ key x) ≤ 1 / (Q : ℝ) :=
  (not_le.1 fun far => h ⟨(key, _), far, hS (smp φ key xs) ⟨key, fun _ => rfl⟩⟩).le

/-- A learner in the terms of the proofs is one in the terms of the definitions. -/
theorem hasLearner_of_circuit (φ : KeyedFormula v p) {E s : ℕ} {A : (V p → F2) × V p → F2} (circ : HasCirc A s)
    (h : ∀ key, (unif (V p)).pr (fun x => A (cpt φ key, x) ≠ cpt φ key x) ≤ 1 / (E : ℝ)) : HasLearner φ E s := by
  refine ⟨fun (z : _ → F2) _ => (A (back fun j => z (.inl j), fun j => z (.inr j)) : F2), circ_iff.2 ?_, fun key => prob_le (full_bits p) ?_⟩
  · have := HasCirc.pi_const (ι := Unit) (f := fun (z : Fin (bits p).length ⊕ Fin p → F2) _ => A (back fun j => z (.inl j), fun j => z (.inr j)))
      fun _ => circ.comp_proj (.prodMk (proj_back.comp (.pi fun j => IsProj.apply _)) (.pi fun j => IsProj.apply _))
    simpa using this
  · refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (h key)
    exact congrArg (fun T => A (T, x) ≠ cpt φ key x) (back_tr (cpt φ key))

theorem occam_query (φ : KeyedFormula v p) {Sr : Sm m p → V v} {s E : ℕ} (circ : HasCirc Sr s)
    (hS : ∀ y, (∃ key, Cons φ y key) → Cons φ y (Sr y)) (hE : 0 < E) (h : 2 * E * (1 + 2 * v) ≤ m) : HasLearner φ E (s + 2 ^ φ.depth) := by
  obtain ⟨xs, hx⟩ := exists_not_of_rare (rare_bad φ hE h)
  refine hasLearner_of_circuit φ (A := fun a => cpt φ (Sr fun u => u.2.elim (a.1 (xs u.1)) (xs u.1)) a.2)
    ((learner φ circ).comp_proj (.prodMk (.pi fun u => .elim u.2 ((IsProj.apply _).comp IsProj.id.fst) (.const _)) IsProj.id.snd))
    fun key => good φ hS hx key

end BlockCiphers.AnyShallowCipher
