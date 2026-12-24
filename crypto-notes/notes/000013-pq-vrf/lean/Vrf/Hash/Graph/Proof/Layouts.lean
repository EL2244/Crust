import Common.Tools.Same
import Vrf.Math.Chains.Main
import Vrf.Hash.Graph.Proof.Lower
import Vrf.Hash.Graph.Proof.Trees
/-! # Orders, layouts and the table of least proofs -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset

theorem everyOrder : EveryOrder := fun ι _ may _ W C L hW hL hC => by
  let : PartialOrder ι := { le := may, lt := fun a b => may a b ∧ ¬ may b a, le_refl := refl_of may,
                            le_trans := fun _ _ _ => trans_of may, le_antisymm := fun _ _ => antisymm_of may }
  obtain ⟨f, h1, h2⟩ := Math.Chains.layout (α := ι) hW hL
  refine ⟨fun a => ((f a).1.castLE hC, (f a).2), fun a b e => h1 ?_, fun a b c => (h2 a b ?_).1 c.2⟩
  · exact Prod.ext (Fin.castLE_injective hC (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · exact Fin.castLE_injective hC c.1
/-- An antichain meets each chain of a cover once. -/
theorem widthLe_of_cover {N W : ℕ} {may : Fin N → Fin N → Prop} (c : Fin N → ℕ) (hc : ∀ t, c t < W)
    (h : ∀ a b, c a = c b → may a b ∨ may b a) : WidthLe may W := fun A hA => by
  refine (card_le_card_of_injOn c (t := range W) (fun a _ => by simp [hc]) fun a ha b hb e => ?_).trans (card_range W).le
  by_contra n
  exact (h a b e).elim (hA ha hb n) (hA hb ha (Ne.symm n))
theorem width_of {N W : ℕ} {may : Fin N → Fin N → Prop} (le : WidthLe may W) (p : Fin W → Fin N) (hp : Function.Injective p)
    (h : ∀ a b, may (p a) (p b) → a = b) : Width may W := by
  refine ⟨le, univ.image p, fun x hx y hy n m => ?_, by rw [card_image_of_injective _ hp]; simp⟩
  obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  exact n (congrArg p (h a b m))
theorem div_mod_le {a b L : ℕ} (e : a / L = b / L) (l : a % L ≤ b % L) : a ≤ b := by
  rw [← Nat.div_add_mod a L, ← Nat.div_add_mod b L, e]; omega
theorem blocks {N C L : ℕ} (h : N ≤ C * L) : ∃ f : Fin N → Fin C × Fin L, (∀ t, ((f t).1.1, (f t).2.1) = (t / L, t % L)) ∧
    Lays (runs L) f := by
  have hL (t : Fin N) : 0 < L := Nat.pos_of_ne_zero fun e => by have := t.2; simp [e] at h; omega
  refine ⟨fun t => (⟨t / L, Nat.div_lt_of_lt_mul (mul_comm C L ▸ t.2.trans_le h)⟩, ⟨t % L, Nat.mod_lt _ (hL t)⟩),
    fun _ => rfl, fun a b e => ?_, fun a b c => ⟨congrArg Fin.val c.1, div_mod_le (congrArg Fin.val c.1) c.2⟩⟩
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  exact le_antisymm (div_mod_le e.1 e.2.le) (div_mod_le e.1.symm e.2.ge)
theorem window_of_mod {N w : ℕ} {a b : Fin N} (e : a.1 % w = b.1 % w) (l : a ≤ b) : window w a b := by
  refine l.eq_or_lt.imp_right fun l => ?_
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) ((Nat.modEq_iff_dvd' (le_of_lt l)).1 e)
  have : a.1 < b.1 := l
  omega
theorem rows : Rows := fun N w C L hw => by
  refine ⟨⟨width_of (widthLe_of_cover _ Fin.is_lt fun _ _ e => .inl (Fin.ext e)) id Function.injective_id fun _ _ e => e,
    fun _ _ e => (Prod.mk.inj e).1, fun _ _ c => c.1⟩, ⟨?_, fun h => ?_⟩, ⟨?_, ?_, fun hC hN => ?_⟩, ?_, ?_, blocks⟩
  · exact width_of (widthLe_of_cover (fun _ => 0) (fun t => by have := t.2; omega) fun a b _ => le_total a b)
      (Fin.castLE (min_le_right ..)) (Fin.castLE_injective _) fun a b _ => Fin.ext (by have := a.2; have := b.2; omega)
  · exact (blocks h).imp fun f hf => ⟨hf.1, hf.2.1, fun a b c => (hf.2.2 a b c).2⟩
  · exact { refl := fun _ => .inl rfl
            trans := fun a b c => by simp only [window, Fin.ext_iff]; omega
            antisymm := fun a b => by simp only [window, Fin.ext_iff]; omega }
  · refine width_of (widthLe_of_cover (·.1 % w) (fun t => lt_min (Nat.mod_lt _ hw) ((Nat.mod_le ..).trans_lt t.2))
      fun a b e => (le_total a b).imp (window_of_mod e) (window_of_mod e.symm))
      (Fin.castLE (min_le_right ..)) (Fin.castLE_injective _) fun a b => ?_
    have := b.2; simp only [window, Fin.ext_iff, Fin.val_castLE]; omega
  · refine ⟨fun t => (⟨t % w, (Nat.mod_lt _ hw).trans_le hC⟩, ⟨t / w, Nat.div_lt_of_lt_mul (t.2.trans_le hN)⟩), fun _ => rfl,
      fun a b e => ?_, fun a b c => window_of_mod (congrArg Fin.val c.1) ?_⟩
    · simp only [Prod.mk.injEq, Fin.mk.injEq] at e
      exact le_antisymm (div_mod_le e.2 e.1.le) (div_mod_le e.2.symm e.1.ge)
    · have e : a.1 % w = b.1 % w := congrArg Fin.val c.1
      have l : w * (a.1 / w) ≤ w * (b.1 / w) := Nat.mul_le_mul_left _ c.2
      have := Nat.div_add_mod a w; have := Nat.div_add_mod b w
      show a.1 ≤ b.1; omega
  · exact { refl := fun _ => ⟨rfl, le_rfl⟩
            trans := fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩
            antisymm := fun _ _ h k => le_antisymm h.2 k.2 }
  · have lt {a} : a < (N + w - 1) / w ↔ a * w < N := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hw, add_mul]; omega
    refine width_of (widthLe_of_cover (·.1 / w) (fun t => lt.2 ((Nat.div_mul_le_self ..).trans_lt t.2))
      fun a b e => (le_total a b).imp (⟨e, ·⟩) (⟨e.symm, ·⟩)) (fun a => ⟨a * w, lt.1 a.2⟩)
      (fun a b e => Fin.ext (Nat.eq_of_mul_eq_mul_right hw (congrArg Fin.val e))) fun a b m => Fin.ext ?_
    simpa [Nat.mul_div_cancel _ hw] using m.1

theorem least_row (L p h P : ℕ) (hP : P ≤ p) (hp : 0 < p) (e : P * 2 ^ h * L = 2 ^ 20) (n : p * 2 ^ h * L ≤ 2 ^ 20 ∨ h = 0)
    (l : L ≠ 1 → L + h < 2 * L) : ∃ h', bytes L h = bytes L h' ∧ (∃ P ≤ p, Fintype.card (Fin (P * 2 ^ h') × Fin L) = 2 ^ 20 ∧
    ∀ X Msg : Type, (∀ e : Point Node Node Msg ↪ X, Tight (chains e P h' L)) ∧
      ∀ e : Point Table.Key Half Msg ↪ X, Tight (tables e P h')) ∧ (L ≠ 1 → L + h' < 2 * L) ∧
    Each fun {_ _ ι _ _} _ G S P k T => Fintype.card ι = 2 ^ 20 → P = p →
      (L = 1 → ∀ O : Opens G S Eq, O.Broken ∨ h' + 1 ≤ k) ∧
      (T < 2 * L → ∀ [LinearOrder ι] (O : Opens G S (· ≤ ·)), O.Broken ∨ h' + 1 ≤ k) := by
  refine ⟨h, rfl, ⟨P, hP, by simpa using e, fun _ _ => ⟨(forests _ _ P h L).1, (forests _ _ P h L).2⟩⟩, l, fun _ _ ι _ _ _ G S _ k T hv z c e => ?_⟩
  subst e
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (by rw [c]; norm_num)
  have : IsPartialOrder ι Eq := { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ e _ => e }
  refine ⟨fun e O => (tradeOff _ _ _ _ _ G S _ k T hv z _ O).imp_right fun w => ?_, fun hT _ O =>
    (tradeOff _ _ _ _ _ G S _ k T hv z _ O).imp_right fun w => nodes_ge w.2.1 (w.2.2 ne) hp hT (c ▸ n)⟩
  refine nodes_ge (N := 2 ^ 20) (T := 1) (L := L) ?_ (w.2.2 ne) hp (by omega) n
  simpa [c] using w.1 univ fun _ _ _ _ e => e
theorem leastProofs : LeastProofs := fun r hr => by
  have : ∀ r ∈ least, ∃ h < 21, r.2.2 = bytes r.1 h ∧ 2 ^ 20 / (2 ^ h * r.1) ≤ r.2.1 ∧ 0 < r.2.1 ∧
      2 ^ 20 / (2 ^ h * r.1) * 2 ^ h * r.1 = 2 ^ 20 ∧ (r.2.1 * 2 ^ h * r.1 ≤ 2 ^ 20 ∨ h = 0) ∧
      (r.1 ≠ 1 → r.1 + h < 2 * r.1) := by decide +kernel
  obtain ⟨h, -, e, h1, h2, h3, h4, h5⟩ := this r hr
  exact e ▸ least_row _ _ h _ h1 h2 h3 h4 h5

section Same
variable {Q α β : Type} {R : Q → Type}
theorem anyOf_below (l : List α) (o : α → Prog Q R β) {P P' : α → β → Prop} (h : ∀ a y, P a y → P' a y) {u u' : Prop}
    (hu : u → u') : ((u ∨ ·) <$> anyOf l fun a => P a <$> o a).Below ((u' ∨ ·) <$> anyOf l fun a => P' a <$> o a) := by
  induction l generalizing u u' with
  | nil => exact .pure (Or.imp_left hu)
  | cons a l ih =>
    have e (P : α → β → Prop) (u : Prop) : ((u ∨ ·) <$> anyOf (a :: l) fun a => P a <$> o a) =
        o a >>= fun y => (((u ∨ P a y) ∨ ·) <$> anyOf l fun a => P a <$> o a) := by
      show _ <$> (_ >>= fun _ => anyOf l _ >>= _) = _
      simp only [bind_map_left, _root_.map_bind, bind_pure_comp, Functor.map_map, or_assoc]
    rw [e, e]
    exact .right _ fun y => ih (Or.imp hu (h a y))
theorem chance_mono (S : System Q R) (o : List (S.Act × Bool) → S.Entry → Prop) (h : ∀ l e, o l e → S.opens l e) (E : Env Q R)
    (a : ℕ) (B : Guesser S) {act done} (h1 : act = S.act) (h2 : done = S.done) : S.chance E (S.predicts a) B ≤
      System.chance { S with act, done, opens := o } E (System.predicts _ a) B := by
  subst h1 h2
  have e : System.host { S with opens := o } = S.host := by funext x s; rcases x with x | x | x | x <;> rfl
  have e' (l : S.Log) : System.acts (S := { S with opens := o }) l = System.acts l :=
    List.filterMap_congr fun ⟨x, _⟩ _ => by cases x <;> rfl
  simp only [System.chance, Quantum.Code.run, System.game, e]
  refine Prog.Below.pr (Prog.Below.right _ fun y => Prog.Below.right _ fun z => ?_) E
  have := anyOf_below (z.1.take a) (fun g => S.output z.2.1 g.1 z.2.2.1)
    (P := fun g y => System.Fresh z.2.2.2 g.1 ∧ y = some g.2)
    (P' := fun g y => System.Fresh (S := { S with opens := o }) z.2.2.2 g.1 ∧ y = some g.2)
    (fun g y => And.imp_left fun f => ⟨fun ⟨l', s, m⟩ => f.1 ⟨l', e' _ ▸ s, h _ _ m⟩, f.2⟩) (u := False) id
  simp only [false_or, id_map'] at this
  exact this
end Same
theorem laidOut : LaidOut := by
  refine ⟨fun _ _ _ _ _ _ G f _ _ _ hv z => ⟨fun a => hv (f a), (card_le_card fun r m => ?_).trans z.1, fun a => z.2 (f a)⟩,
    fun _ _ _ e s n may f l E a B => chance_mono ((ChainTree.scheme e s).system (laid e s n may f))
      ((ChainTree.scheme e s).system (ChainTree.users e s n)).opens (fun _ _ o => ?_) E a B
      (act := ((ChainTree.scheme e s).system (ChainTree.users e s n)).act)
      (done := ((ChainTree.scheme e s).system (ChainTree.users e s n)).done)
      (by funext _ x _; cases x <;> rfl) (by funext x _; cases x <;> rfl)⟩
  · simp only [HashGraph.roots, mem_filter] at m ⊢
    exact ⟨m.1, m.2.elim fun a m => ⟨f a, m⟩⟩
  · refine o.imp_right fun ⟨x, u, m, o⟩ => ⟨x, u, m, o.imp_right fun c a b ha hb => l.2 a b ?_⟩
    rw [ha, hb]; exact c
end Vrf.Hash.Graph
