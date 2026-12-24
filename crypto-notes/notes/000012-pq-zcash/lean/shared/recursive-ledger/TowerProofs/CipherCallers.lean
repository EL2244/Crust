import TowerProofs.CipherSliceWorld
import TowerProofs.IopToolkit
/-! Cipher callers: idealCipher, then extractor_run_match on the cells of the slice. One level, the database measured at the end (against F^d, exact backward steps). -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open HashProofs.CompressedOracleModel
section
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
theorem bal_fst : IOP.Bal 1 (Prod.fst : A × B → A) := fun S => by
  rw [show ({y | y.1 ∈ S} : Finset (A × B)) = S ×ˢ univ by ext; simp, card_product, card_univ, Fintype.card_prod]; push_cast; exact le_of_eq (by ring)
theorem bal_ev (i : A) : IOP.Bal 1 fun c : A → B => c i := (bal_restrict (V := B) (fun _ : Unit => i) fun _ _ _ => rfl).equiv (.refl _) (Equiv.funUnique _ _)
theorem IOP.Bal.comp [Nonempty B] {f : A → B} {g : B → C} (a : IOP.Bal 1 f) (b : IOP.Bal 1 g) : IOP.Bal 1 fun x => g (f x) := fun S => by
  have x := a {y | g y ∈ S}; have y := b S; simp only [mf, mem_univ, true_and, one_mul] at x y ⊢
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < Fintype.card B by exact_mod_cast Fintype.card_pos)
  linarith [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℝ) (Fintype.card C)), mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]
theorem IOP.Bal.avg {f : A → B} (a : IOP.Bal 1 f) {G : B → ℝ} (g : ∀ y, 0 ≤ G y) : (∑ y, G y) * Fintype.card A ≤ (∑ x, G (f x)) * Fintype.card B := by
  rw [← sum_fiberwise' univ f, sum_mul, sum_mul]; refine sum_le_sum fun y _ => ?_
  have x := a (univ.erase y); have z := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := univ) (f · = y))
  simp only [mem_erase, mem_univ, and_true, one_mul, cast_card_erase_of_mem, card_univ, Nat.cast_add] at x z
  rw [sum_const, nsmul_eq_mul, mul_comm _ (G y), mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (g y)
  rw [eq_sub_of_add_eq' z] at x; linarith
end
variable {R Z O H : Type} [Fintype R] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q b c : ℕ}
theorem Pg2.Ok.val {t : Pg2 R Z O H} (o : t.Ok q b c) {w S} : ∀ φ, 0 ≤ t.val w S φ ∧ t.val w S φ ≤ n2 φ := by
  induction o with
  | ret => intro φ; rw [Pg2.val]; split; exacts [⟨n20, le_rfl⟩, ⟨le_rfl, n20⟩]
  | fw x u _ ih | bw x u _ ih => exact fun φ => ⟨(ih _).1, (ih _).2.trans ((n2_le fun _ => u _ _ _).trans (x φ))⟩
  | br x _ ih => exact fun φ => ⟨sum_nonneg fun _ _ => (ih _ _).1, (sum_le_sum fun _ _ => (ih _ _).2).trans (x φ)⟩
  | cal x _ ih => exact fun φ => ⟨sum_nonneg fun _ _ => (ih _ _ _).1, (sum_le_sum fun r _ => (ih _ _ _).2.trans_eq ((sum_eq_single r (fun s _ n => by simp [rp, n]) (by simp)).trans (by simp [rp]))).trans (x φ)⟩
noncomputable def anyOr {V : Type} (T : V → Prop) (d : V) : V := if h : ∃ u, T u then h.choose else d
/-- a keyed permutation of V; S = the slice; its point p is place (ow p).2 of cell (ow p).1; cells in J come from a public table -/
structure Slc (K V X Y I W : Type) where
  S : K × V → Prop
  ow : K × V → X × I
  inj : Injective ow
  J : X → Prop
  ρ : Y ≃ (I → V) × W
  po : K × V → V ≃ V
namespace Slc
variable {K V X Y I W : Type} [Fintype V] [Nonempty Y] (M : Slc K V X Y I W) (F : X → I → V) (E : K → Equiv.Perm V)
noncomputable def rd (p : K × V) (y : Y) : V := M.po p ((if M.J (M.ow p).1 then F (M.ow p).1 else (M.ρ y).1) (M.ow p).2)
noncomputable def fw (p : K × V) (c : Option Y) : V := if M.S p then M.rd F p (c.getD (Classical.arbitrary Y)) else E p.1 p.2
noncomputable def lc (k : K) : List V := (univ.filter fun u => M.S (k, u) ∧ ¬ M.J (M.ow (k, u)).1).toList
/-- the first cell point with T, else a table point with T, else the background -/
noncomputable def pick (p : K × V) (T : V → Prop) : V := (M.lc p.1)[(M.lc p.1).findIdx (T ·)]?.getD (anyOr (fun u => (M.S (p.1, u) ∧ M.J (M.ow (p.1, u)).1) ∧ T u) ((E p.1)⁻¹ p.2))
def ts (D : DB X Y) (p : K × V) (u : V) : Prop := ∃ y, (M.J (M.ow (p.1, u)).1 ∨ D (M.ow (p.1, u)).1 = some y) ∧ M.rd F (p.1, u) y = p.2
noncomputable def bw (D : DB X Y) (p : K × V) : V := M.pick E p (M.ts F D p)
omit [Nonempty Y] in
theorem pick_spec (p T) : M.S (p.1, M.pick E p T) ∧ T (M.pick E p T) ∨ (∀ u, M.S (p.1, u) → ¬ T u) ∧ M.pick E p T = (E p.1)⁻¹ p.2 := by
  unfold pick; by_cases l : (M.lc p.1).findIdx (T ·) < (M.lc p.1).length
  · rw [List.getElem?_eq_getElem l]; exact .inl ⟨(mf.1 (mem_toList.1 (List.getElem_mem l))).2.1, of_decide_eq_true (List.findIdx_getElem (p := (T ·)))⟩
  rw [List.getElem?_eq_none (not_lt.1 l), Option.getD_none, anyOr]; split
  · next h => exact .inl ⟨h.choose_spec.1.1, h.choose_spec.2⟩
  · next h => exact .inr ⟨fun u s t => l (List.findIdx_lt_length_of_exists ⟨u, mem_toList.2 (mf.2 ⟨mem_univ _, s, fun j => h ⟨u, ⟨s, j⟩, t⟩⟩), decide_eq_true t⟩), rfl⟩
variable [Fintype K] [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Nonempty V] {ν : ℝ} (dens : ∀ k, (#{v | M.S (k, v)} : ℝ) ≤ ν * Fintype.card V)
omit [Nonempty Y] in
theorem unif : IOP.Bal 1 fun (x : (X → I → V) × (X → Y)) p => M.rd x.1 p (x.2 (M.ow p).1) := by
  convert (bal_fst.comp (bal_restrict (V := V) (fun p => (M.ow p, decide (M.J (M.ow p).1))) fun _ _ e => M.inj (Prod.mk.inj e).1)).equiv (A' := (X → I → V) × (X → Y))
    ⟨fun x => (fun z => (bif z.2 then x.1 z.1.1 else (M.ρ (x.2 z.1.1)).1) z.1.2, fun z => (M.ρ (x.2 z)).2), fun y => (fun z i => y.1 ((z, i), true), fun z => M.ρ.symm (fun i => y.1 ((z, i), false), y.2 z)), fun x => by simp,
      fun y => Prod.ext (funext fun ⟨_, b⟩ => by cases b <;> simp) (by simp)⟩ (Equiv.piCongrRight M.po)
  simp [rd]
include dens
omit [Fintype K] [Fintype X] in
theorem back : Back (M.bw F E) ν := fun p => by
  have N : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have j : ∀ u (l : u < (M.lc p.1).length), ¬ M.J (M.ow (p.1, (M.lc p.1)[u])).1 := fun u l => (mf.1 (mem_toList.1 (List.getElem_mem l))).2.2
  refine ⟨fun D => (M.lc p.1).findIdx (M.ts F D p ·), ⟨_, fun u => (M.ow (p.1, (M.lc p.1).getD u p.2)).1,
    fun u c => ∃ y, c = some y ∧ M.rd F (p.1, (M.lc p.1).getD u p.2) y = p.2, fun _ => List.findIdx_le_length, fun D u l => ?_, (sum_le_card_nsmul _ _ (1 / Fintype.card V : ℝ) fun u l => ?_).trans ?_⟩, fun D D' e => ?_⟩
  · simp only [List.getD_eq_getElem _ _ l]
    exact ⟨by rintro rfl; exact (of_decide_eq_true (List.findIdx_getElem (w := l))).imp fun _ y => ⟨y.1.resolve_left (j _ l), y.2⟩, fun k ⟨y, a, b⟩ => of_decide_eq_false (List.not_of_lt_findIdx k) ⟨y, .inr a, b⟩⟩
  · have := ((bal_fst.comp (bal_ev (M.ow (p.1, (M.lc p.1)[u]'(mem_range.1 l))).2)).equiv M.ρ (M.po (p.1, (M.lc p.1)[u]'(mem_range.1 l)))) {p.2}
    rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) N]; refine le_trans (mul_le_mul_of_nonneg_right (Fmt.card_mono fun y k => ?_) N.le) (this.trans_eq (by simp))
    simpa [List.getElem?_eq_getElem (mem_range.1 l), rd, j] using k
  · rw [card_range, lc, length_toList, nsmul_eq_mul, mul_one_div, div_le_iff₀ N]; exact (Fmt.card_mono fun _ x => x.1).trans (dens p.1)
  · unfold bw pick; dsimp only at e; rw [e]
    congr 2; exact funext fun u => propext (and_congr_right fun s => by simp only [ts, s.2, true_or])
omit dens
/-- q forward and b backward queries and c forward calls to a uniform keyed permutation; against the extractor's run (uniform table F, background E), in which the measured database has Gd for the called pairs -/
def QE (q b c : ℕ) (Gd : (X → I → V) → ((K × V) × V → Prop) → DB X Y → Prop) (d β : ℝ) : Prop := ∀ (O H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] φ (t : Pg2 (K × V) V O H) L G, t.Ok q b c → t.Rd L [] → n2 φ ≤ 1 →
  √((∑ E, t.val (wCi E) G φ) / Fintype.card (K → Equiv.Perm V)) ≤ d + √((∑ E, ∑ F, t.ext (fun p => (M.ow p).1) (M.fw F E) (M.bw F E) G (fun o => Gd F (L o)) φ) / (Fintype.card (X → I → V) * Fintype.card (K → Equiv.Perm V)) + β)
include dens
theorem cipher {Ev : (X → I → V) → DB X Y → Prop} {e n β : ℝ} {Gd} (bad : (pr fun F => ¬ QI (q + c) (Ev F) e n) ≤ β) (g : ∀ F L D, ¬ Ev F D → (∀ x, L x → M.S x.1 → ∃ y, D (M.ow x.1).1 = some y ∧ M.rd F x.1 y = x.2) → Gd F L D) :
    M.QE q b c Gd (2 * (q + b + c) * √ν) ((amp q c e n + b * (4 * √(2 * ν))) ^ 2 + 2 * c / Fintype.card Y + β) := fun O H _ _ φ t L G o r u => by
  refine (idealCipher M.S (fun f E p => M.pick E p fun u => f (p.1, u) = p.2) dens (fun f E k u s a => (M.pick_spec E (k, f (k, u)) _).elim (fun x => a _ x.1 x.2) fun x => (x.1 u s rfl).elim)
    (fun f E k y a => (M.pick_spec E (k, y) _).elim (fun x => (a _ x.1 x.2).elim) (·.2)) o u G).1.trans ((add_comm _ _).trans_le (add_le_add_right (Real.sqrt_le_sqrt ?_) _))
  have N : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A := fun _ _ _ => by exact_mod_cast Fintype.card_pos
  generalize hB : (amp q c e n + b * (4 * √(2 * ν))) ^ 2 + 2 * c / Fintype.card Y = B
  have B0 : 0 ≤ B := hB ▸ by positivity
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← div_div, ← div_div, div_add' _ _ _ (N _).ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_div, sum_div, mul_comm, ← nsmul_eq_mul, ← card_univ (α := K → _), ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun E _ => ((div_le_div_iff₀ (N _) (N _)).2 (M.unif.avg fun f => (o.val φ).1)).trans ?_
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div, sum_div]
  refine le_trans ?_ (add_le_add_right (add_le_add_right bad _) _)
  rw [pr, add_div' _ _ _ (N _).ne', ← add_div, mul_comm, ← nsmul_eq_mul, ← card_univ (α := X → I → V), ← sum_const, card_filter, Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun F _ => ?_) (by positivity)
  have m : ∀ {A B : O → DB X Y → Prop}, (∀ o D, A o D → B o D) → t.ext (fun p => (M.ow p).1) (M.fw F E) (M.bw F E) G A φ ≤ t.ext (fun p => (M.ow p).1) (M.fw F E) (M.bw F E) G B φ := fun k =>
    Pg2.sum_le (fun o _ _ _ => by split; exacts [n2_le fun z => by have := k o z.2; simp only [rp]; split_ifs <;> first | (exfalso; tauto) | simp, le_rfl]) _ _ _ r nofun
  by_cases i : QI (q + c) (Ev F) e n
  · have w := extractor_run_match (a := fun p => (M.ow p).1) (π := M.fw F E) (S := G) i (M.back F E dens) o r u; rw [hB] at w
    refine le_trans (le_of_eq (congrArg (· / _) (sum_congr rfl fun h _ => congrArg (t.val · G φ) (funext₂ fun s p => ?_)))) (w.trans (add_le_add (m fun o D x => g _ _ _ x.1 fun p l s => (x.2 p l).imp fun _ y => ⟨y.1, (if_pos s).symm.trans y.2⟩) (le_add_of_nonneg_right (by positivity))))
    cases s; rfl
    refine congrArg (M.pick E p) (funext fun u => propext ⟨fun x => ⟨_, .inr rfl, x⟩, ?_⟩)
    rintro ⟨y, j | j, x⟩; exacts [by simpa only [rd, if_pos j] using x, by cases j; exact x]
  rw [if_pos i, Nat.cast_one]
  refine le_add_of_nonneg_of_le ?_ (le_add_of_nonneg_of_le B0 (div_le_one_of_le₀ ((sum_le_card_nsmul _ _ 1 fun _ _ => (o.val φ).2.trans u).trans_eq (by simp)) (by positivity)))
  have := Pg2.sum_add (t := t) (a := fun p => (M.ow p).1) (π := M.fw F E) (g := M.bw F E) (F := fun _ _ _ => 0) (G := fun _ _ _ => 0) [] (ini φ)
  simp only [add_zero, left_eq_add] at this; exact this.ge.trans (Pg2.sum_le (fun _ _ _ _ => by split; exacts [n20, le_rfl]) _ _ _ r nofun)
#print axioms cipher
end Slc
end TowerProofs
