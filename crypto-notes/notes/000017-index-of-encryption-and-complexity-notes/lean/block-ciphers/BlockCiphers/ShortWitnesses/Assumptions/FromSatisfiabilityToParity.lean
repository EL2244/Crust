import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.SchemeSecurity.Background.Arithmetic.LogarithmicSlack
import BlockCiphers.ShortWitnesses.Assumptions.IsolationByAffineEquations

/-! Worst-case hardness of satisfiability implies hardness of parity-SAT (`ParitySatHard`) with any smaller exponent
(`satStep`, and `threeSatStep` for 3-SAT). The proof uses Valiant–Vazirani isolation and, as in Adleman's argument,
one choice of coins that serves all instances. -/

namespace SizeBridge
open Classical SizeModel SizeModel.Code SizeModel.KeyShrink SizeModel.Implications
open Filter (atTop eventually_atTop eventually_ge_atTop)
open Fintype (card card_fin card_prod)

theorem ofWB' {ι O I : Type} (C : Code.Plain O I) : ∀ {s : Nat} (D : ThreeXors.Circuit ι s)
    (ρ : I → ThreeXors.Wire ι s), ∃ s', s' ≤ s + C.size ∧ ∃ (D' : ThreeXors.Circuit ι s') (out : O → ThreeXors.Wire ι s'),
      ∀ x o, C.eval noOrc (fun i => tb ((ρ i).val x (D.gates x))) o = tb ((out o).val x (D'.gates x)) := by
  induction C with
  | out f => intro s D ρ; exact ⟨s, by omega, D, fun o => ρ (f o), fun _ _ => rfl⟩
  | nand a b k ih =>
    intro s D ρ
    obtain ⟨s', h, D', out, e⟩ := ih (D.gate (fun u v => fb (!(tb u && tb v))) (ρ a) (ρ b))
      fun i => i.elim (.inr (.inr (Fin.last s))) fun i => lift (ρ i)
    refine ⟨s', by simp only [Circ.size]; omega, D', out, fun x o => ?_⟩
    rw [← e, Circ.eval]; congr 1; funext i
    cases i with
    | none => simp only [ext, Option.elim, ThreeXors.Circuit.gates, last_val, tb_fb]
    | some i => simp only [ext, Option.elim, ThreeXors.Circuit.gates, lift_val]
  | const v k ih =>
    intro s D ρ
    obtain ⟨s', h, D', out, e⟩ := ih D fun i => i.elim (.inr (.inl (fb v))) ρ
    refine ⟨s', by simp only [Circ.size]; omega, D', out, fun x o => ?_⟩
    rw [← e, Circ.eval]; congr 1; funext i
    cases i with
    | none => exact (tb_fb v).symm
    | some i => rfl
  | orc q k ih =>
    intro s D ρ
    obtain ⟨s', h, D', out, e⟩ := ih D (Sum.elim ρ Empty.elim)
    refine ⟨s', by simp only [Circ.size]; omega, D', out, fun x o => ?_⟩
    rw [← e, Circ.eval]; congr 1; funext i
    cases i with
    | inl i => rfl
    | inr i => exact i.elim

theorem toPlain {ι O : Type} {f : Bits ι → Bits O} {S : Nat} (h : PComp S f) :
    ThreeXors.HasCircuit (fun x => up (f (dn x))) S := by
  obtain ⟨C, hs, h⟩ := h
  obtain ⟨s, a, D, out, e⟩ := ofWB' C .nil Sum.inl
  exact ⟨s, by omega, D, out, fun x k => by
    rw [← fb_tb (ThreeXors.Wire.val _ _ _), ← e]; exact congrArg fb (congrFun (h _).symm k)⟩

theorem pany {I K : Type} {s : Nat} (f : K → Bits I → Bool) (l : List K) (h : ∀ k ∈ l, PComp s fun x (_ : Unit) => f k x) :
    PComp (l.length * (s + 3) + 2) fun x (_ : Unit) => l.any fun k => f k x := by
  induction l with
  | nil => exact pmono (Comp.plain (Comp.consts fun _ => false)) (by simp) fun _ => by simp
  | cons a l ih =>
    have := Comp.plain (((pcomp_iff.1 (h a (by simp))).pair (pcomp_iff.1 (ih fun k m => h k (by simp [m])))).comp
      (Comp.or (Sum.inl ()) (Sum.inr ())))
    exact pmono this (by simp [Nat.add_mul]; omega) fun x => by funext _; simp

/-- Whether the number of solutions is odd. -/
noncomputable def oddSol {v : ℕ} (P : Bits (Fin v) → Prop) : Bool :=
  ((ThreeXors.bits v).filter fun x => decide (P (dn x))).length % 2 == 1

theorem oddSol_none {v : ℕ} {P : Bits (Fin v) → Prop} (h : ∀ x, ¬P x) : oddSol P = false := by simp [oddSol, h]

theorem oddSol_one {v : ℕ} {P : Bits (Fin v) → Prop} (h : ∃! x, P x) : oddSol P = true := by
  obtain ⟨c, hc, unique⟩ := h
  have e (x) : P (dn x) ↔ x = up c := ⟨fun p => by rw [← unique _ p, up_dn], fun e => by rwa [e, dn_up]⟩
  have one : ((ThreeXors.bits v).filter fun x => decide (P (dn x))).Perm [up c] :=
    (List.perm_ext_iff_of_nodup ((ThreeXors.full_bits v).1.filter _) (List.nodup_singleton _)).2 fun x => by
      simp [e, (ThreeXors.full_bits v).2]
  rw [oddSol, one.length_eq]; rfl

/-- Satisfiability is decided by the parities of solution counts under affine equations. -/
theorem decides {Y : Type} [Fintype Y] {v sA : ℕ} (P : Bits Y → Bits (Fin v) → Prop)
    (hA : ∀ l : List (Row v), l.length = v + 1 → PComp sA fun y (_ : Unit) => oddSol fun x => P y x ∧ ∀ r ∈ l, onRow r x) :
    PComp (8 * (v + 1) * (card Y + 1) * (sA + 3) + 2) fun y (_ : Unit) => decide (∃ x, P y x) := by
  obtain ⟨Q, count, length, isolates⟩ := exists_isolating (t := card Y + 1) P (by simp [Nat.pow_lt_pow_succ])
  refine pmono (pany _ Q fun l m => hA l (length l m)) (by rw [count]) fun y => funext fun _ => ?_
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨l, _, odd⟩ => ?_, fun h => (isolates y h).imp fun l p => ⟨p.1, oddSol_one p.2⟩⟩
  by_contra none
  rw [oddSol_none fun x hx => none ⟨x, hx.1⟩] at odd; cases odd

/-- The shared part of the argument: instances of at most 2^(c log v) bits, with a constraint of depth
c log v. -/
theorem satStep {a b a' b' c : ℕ} (hb' : 0 < b') (lt : a' * b < a * b') (Y : ℕ → Type) [∀ v, Fintype (Y v)]
    (P : ∀ v, Bits (Y v) → Bits (Fin v) → Prop)
    (hP : ∀ᶠ v : ℕ in atTop, card (Y v) ≤ 2 ^ (c * v.log2) ∧ Has (c * v.log2) fun y x => P v y (dn x))
    (H : ∀ᶠ v : ℕ in atTop, ∀ k, k ^ b ≤ v ^ a → ¬PComp (2 ^ k) fun y (_ : Unit) => decide (∃ x, P v y x)) :
    ThreeXors.ParitySatHard a' b' := by
  refine ⟨c + 13, eventually_atTop.1 ?_⟩
  filter_upwards [H, hP, slack (c + 14) hb' lt, eventually_ge_atTop 2] with v hard ⟨cY, hp⟩ s v2 k hk ⟨L, A, hA, ok⟩
  have lg : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have big : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
  have d := decides (P v) (sA := (5 * 2 ^ k + 2) * 5 + 2) fun l length => by
    have rows := has_all (Y := Y v) (fun r _ x => onRow r (dn x)) l
      (fun r _ => has_dot id r.1 (List.finRange v) (e := v.log2 + 1) (by simpa using big.le) r.2) (e := v.log2 + 1) (by omega)
    exact solve hA ok (((hp.mono (d' := c * v.log2 + 3 * (v.log2 + 1)) (by omega)).and (rows.mono (by omega))).mono
      (by rw [Nat.add_mul]; omega))
  refine hard _ (s k hk) (pmono d ?_ fun _ => rfl)
  have p := Nat.two_pow_pos k
  have p' := Nat.two_pow_pos (c * v.log2)
  have p'' := Nat.two_pow_pos (k + c * v.log2 + v.log2)
  calc _ ≤ 8 * 2 ^ (v.log2 + 1) * (2 * 2 ^ (c * v.log2)) * (40 * 2 ^ k) + 2 := by gcongr 8 * ?_ * ?_ * ?_ + 2 <;> omega
    _ = 1280 * 2 ^ (k + c * v.log2 + v.log2) + 2 := by ring
    _ ≤ 2 ^ (k + c * v.log2 + v.log2 + 11) := by rw [pow_add _ _ 11]; omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by simp only [Nat.add_mul, Nat.mul_add]; omega)

theorem tb_iff (u : Fin 2) : tb u = true ↔ u = 1 := by simp [tb]
theorem tb_inj (u w : Fin 2) : tb u = tb w ↔ u = w := by revert u w; decide
theorem no_plain {ι : Type} {q : ThreeXors.Bits ι → Prop} {p : Bits ι → Prop} {_ : ∀ y, Decidable (q y)}
    {_ : ∀ y, Decidable (p y)} {S : ℕ} (h : ¬ThreeXors.HasCircuit (fun y (_ : Unit) => if q y then 1 else 0) S)
    (e : ∀ y, q y ↔ p (dn y)) : ¬PComp S fun y (_ : Unit) => decide (p y) := fun k => by
  refine h (Eq.mp (congrArg (ThreeXors.HasCircuit · S) (funext fun y => funext fun u => ?_)) (toPlain k))
  by_cases r : p (dn y) <;> simp [up, fb, e, r]

theorem card_lit (v : Nat) : card (ThreeXors.Lit v) = 2 * v := by rw [card_prod, card_fin, card_fin]; omega

theorem threeSatStep {a b a' b' : Nat} (hb' : 0 < b') (lt : a' * b < a * b') (H : ThreeXors.ThreeSatHard a b) :
    ThreeXors.ParitySatHard a' b' := by
  refine satStep (c := 12) hb' lt (fun v => ThreeXors.Lit v × ThreeXors.Lit v × ThreeXors.Lit v)
    (fun v y x => ∀ c, y c = true → x c.1.1 = tb c.1.2 ∨ x c.2.1.1 = tb c.2.1.2 ∨ x c.2.2.1 = tb c.2.2.2)
    ((eventually_ge_atTop 2).mono fun v v2 => ?_) ((eventually_atTop.2 H).mono fun v h k hk => no_plain (h k hk) fun y => ?_)
  · have lg : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have l : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
    have c : card (ThreeXors.Lit v × ThreeXors.Lit v × ThreeXors.Lit v) ≤ 2 ^ (9 * v.log2) := by
      rw [card_prod, card_lit, card_prod, card_lit]
      have h : 2 * v ≤ 2 ^ (3 * v.log2) := Nat.le_trans (show _ ≤ 2 ^ (v.log2 + 2) by simp only [Nat.pow_succ] at *; omega)
        (Nat.pow_le_pow_right (by omega) (by omega))
      refine Nat.le_trans (Nat.mul_le_mul h (Nat.mul_le_mul h h)) (Nat.le_of_eq ?_)
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    refine ⟨Nat.le_trans c (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
    have := has_all (Y := ThreeXors.Lit v × ThreeXors.Lit v × ThreeXors.Lit v) (v := v) (d := 2)
      (fun c y x => (y c = false ∨ tb (x c.1.1) = tb c.1.2) ∨ (tb (x c.2.1.1) = tb c.2.1.2 ∨ tb (x c.2.2.1) = tb c.2.2.2))
      Finset.univ.toList (fun c _ => ((has_y c false).or (has_lit _ _)).or ((has_lit _ _).or (has_lit _ _)))
      ((Finset.length_toList _).trans_le c)
    refine (this.mono (by omega)).congr fun y x => ?_
    simp only [Finset.mem_toList, Finset.mem_univ, true_imp_iff, dn]
    refine forall_congr' fun c => ?_
    cases y c <;> simp
  · refine ⟨fun ⟨x, h⟩ => ⟨dn x, fun ⟨p, q, r⟩ e => ?_⟩, fun ⟨x, h⟩ => ⟨up x, fun p q r e => ?_⟩⟩
    · simpa only [dn, tb_inj] using h p q r ((tb_iff _).1 e)
    · have := h (p, q, r) ((tb_iff _).2 e)
      simpa only [← tb_inj, up, tb_fb] using this

theorem has_formula {Y : Type} {v : Nat} (φ : ThreeXors.Formula (Y ⊕ Fin v)) :
    ∀ b : Fin 2, Has (3 * φ.depth) fun (y : Bits Y) x => φ.val (Sum.elim (up y) x) = b := by
  induction φ with
  | var i =>
    intro b
    cases i with
    | inl o => exact (has_y o (tb b)).congr fun y x => by rw [← tb_inj]; simp only [ThreeXors.Formula.val, Sum.elim_inl, up, tb_fb]
    | inr i => exact (has_lit i (tb b)).congr fun y x => tb_inj _ _
  | const c => exact fun b => has_const (c = b)
  | gate op l r p q =>
    intro b
    have := has_any (Y := Y) (v := v) (d := 3 * max l.depth r.depth + 1)
      (fun (c : Fin 2 × Fin 2) y x => l.val (Sum.elim (up y) x) = c.1 ∧ r.val (Sum.elim (up y) x) = c.2)
      (Finset.univ.toList.filter fun c => decide (op c.1 c.2 = b))
      (fun c _ => ((p c.1).mono (by omega)).and ((q c.2).mono (by omega))) (e := 2)
      ((List.length_filter_le _ _).trans (by simp))
    refine (this.mono (by simp only [ThreeXors.Formula.depth]; omega)).congr fun y x => ?_
    simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq, ThreeXors.Formula.val]
    exact ⟨fun ⟨c, e, f, g⟩ => by rw [f, g, e], fun e => ⟨(_, _), e, rfl, rfl⟩⟩

theorem witnessStep {a b a' b' : Nat} (hb' : 0 < b') (lt : a' * b < a * b') (H : ThreeXors.ShortWitnessesAreHard a b) :
    ThreeXors.ParitySatHard a' b' := by
  obtain ⟨c, N, H⟩ := H
  let φ : ∀ v, ThreeXors.Formula (Fin (v ^ c) ⊕ Fin v) := fun v => if h : v ≥ N then choose (H v h) else .const 0
  have sp : ∀ v (h : v ≥ N), φ v = choose (H v h) := fun v h => dite_eq_left h
  refine satStep (c := 3 * c) hb' lt (fun v => Fin (v ^ c)) (fun v y x => (φ v).val (Sum.elim (up y) (up x)) = 1)
    (eventually_atTop.2 ⟨N + 2, fun v hv => ?_⟩)
    (eventually_atTop.2 ⟨N, fun v hv k hk => no_plain ((choose_spec (H v hv)).2 k hk) fun y => ?_⟩)
  · have lg : 1 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have cc : c * 1 ≤ c * v.log2 := Nat.mul_le_mul_left _ lg
    have d := (choose_spec (H v (by omega))).1
    rw [← sp v (by omega)] at d
    refine ⟨?_, ((has_formula (φ v) 1).mono (by rw [Nat.mul_assoc]; omega)).congr fun y x => by rw [up_dn]⟩
    rw [card_fin]
    exact Nat.le_trans (pow_le_log v c) (Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_add, Nat.mul_assoc]; omega))
  · rw [← sp v hv, up_dn]
    exact ⟨fun ⟨x, h⟩ => ⟨dn x, by rwa [up_dn]⟩, fun ⟨x, h⟩ => ⟨up x, h⟩⟩

end SizeBridge
