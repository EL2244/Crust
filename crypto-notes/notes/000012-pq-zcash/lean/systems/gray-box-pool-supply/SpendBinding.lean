import TrustedRelation
open Finset QueryDatabase FeedForward
namespace GrayBox
variable {S Ak Kx J1 J2 K V E N : Type*} [Field K] [Field E] [AddCommGroup V] [Module K V]
  [AddCommGroup Ak] [Fintype J1] [Fintype J2] [AddCommGroup N] [Module K N]
  (f : FixedCode Ak J2 K V E N) (G : Prog S (S × Ak × Kx) (J1 → K) K V E N) (R : J1 ⊕ J2 → V)

open Classical in
/-- The page's nk(a''): the nullifier key of some fixed tuple of keys with that address, if there is one. -/
noncomputable def nkOf (a : V) : J1 → K := if h : ∃ z, G.addr f.em R z = a then G.nk h.choose.1 else 0

open Classical in
/-- The items of a record challenge: one for each output and each position in the window, and one for each input. -/
noncomputable def items (outs : Finset (Out K V E)) (window : Finset Kˣ) (bases : Finset N) : Finset (N × Option Kˣ) :=
  (outs ×ˢ window).image (fun q => (G.Nf (nkOf f G R q.1.a) q.2, some q.2)) ∪ bases.image fun c => (c, none)

theorem mem_items {outs : Finset (Out K V E)} {window : Finset Kˣ} {bases : Finset N} {t} :
    t ∈ items f G R outs window bases ↔
      (∃ o ∈ outs, ∃ q ∈ window, (G.Nf (nkOf f G R o.a) q, some q) = t) ∨ ∃ c ∈ bases, (c, none) = t := by
  simp only [items, mem_union, mem_image, mem_product, Prod.exists]
  exact or_congr_left ⟨fun ⟨o, q, h, e⟩ => ⟨o, h.1, q, h.2, e⟩, fun ⟨o, a, q, b, e⟩ => ⟨o, q, ⟨a, b⟩, e⟩⟩

/-- A batch of n slots with a window of P positions has at most 2n(P + 1) items. -/
theorem items_card (outs : Finset (Out K V E)) (window : Finset Kˣ) (bases : Finset N) (n P : ℕ)
    (h1 : outs.card ≤ 2 * n) (h2 : window.card ≤ P) (h3 : bases.card ≤ 2 * n) :
    (items f G R outs window bases).card ≤ 2 * n * (P + 1) := by
  classical
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product]
  have := Nat.mul_le_mul h1 h2
  nlinarith

variable {f G R} {nT : ℕ} {Y X D : Type*} [DecidableEq Y]
/-- **Theorem 3, the second part.** Slot j answers the record challenge (bat j), whose list holds the items of its
outputs, its window of positions and its inputs. Events 0, 2 and 7 are false. Let the record o, at position p,
have an opening z. Then no other record that can be opened has its nullifier, and every input that shows this
nullifier is real, opens o and has the same keys. -/
theorem no_burn (w : Ledger f G R nT) (h : w.Good) (q : D → Y) (ok : List (Y × X) → D → X → Prop)
    (coin : X → N × N) (l : List (Y × X))
    (outs : D → Finset (Out K V E)) (window : D → Finset Kˣ) (bases : D → Finset N)
    (C : List (Y × X) → D → Finset (N × Option Kˣ)) (bat : Fin nT → D)
    (hC : ∀ j, items f G R (outs (bat j)) (window (bat j)) (bases (bat j)) ⊆ C l (bat j))
    (asked : ∀ j, ∃ x, lg l (q (bat j)) = some x ∧ ok l (bat j) x ∧ coin x = (f.eta (w.chi j), w.eta' j))
    (listed : ∀ o, w.out o ∈ outs (bat o.1) ∧ w.base o ∈ bases (bat o.1))
    (expiry : ∀ o p, w.pos o = some p → p ∈ window (bat o.1)) (h7 : ¬ Event7 q C ok coin l)
    {o p z Vv} (hp : w.pos o = some p) (hz : Opens f G R (w.out o) (w.chi o.1) z Vv) :
    (∀ o' p' z' Vv', w.pos o' = some p' → Opens f G R (w.out o') (w.chi o'.1) z' Vv' →
      nullifier f G z' p' (w.chi o'.1) = nullifier f G z p (w.chi o.1) → o' = o) ∧
    ∀ i, w.nf i = nullifier f G z p (w.chi o.1) → w.dummy i = false ∧ Opens f G R (w.out o) (w.chi o.1) (w.z i) (w.Vv i) ∧
      G.nk (w.z i).1 = G.nk z.1 ∧ (w.z i).2.1 = z.2.1 := by
  classical
  choose x x1 x2 x3 using asked
  -- the nullifier of a record that can be opened is a record item
  have item : ∀ {o p z Vv}, w.pos o = some p → Opens f G R (w.out o) (w.chi o.1) z Vv →
      ∃ c, Rec q C l (bat o.1) (x o.1) (c, some p) ∧ nfp (c, some p) (coin (x o.1)) = nullifier f G z p (w.chi o.1) := by
    intro o p z Vv hp hz
    have e : ∃ z', G.addr f.em R z' = (w.out o).a := ⟨z, (h.opens hz).2⟩
    have k : nkOf f G R (w.out o).a = G.nk z.1 := by
      rw [nkOf, dif_pos e]; exact (keys_eq f.em G h.1 (e.choose_spec.trans (h.opens hz).2.symm)).1
    refine ⟨G.Nf (G.nk z.1) p, ⟨x1 _, ?_⟩, by rw [x3]; rfl⟩
    rw [← k]
    exact hC _ <| mem_union_left _ (mem_image.mpr ⟨(w.out o, p), mem_product.mpr ⟨(listed o).1, expiry o p hp⟩, rfl⟩)
  obtain ⟨c, r, v⟩ := item hp hz
  have A : ∀ o' p' z' Vv', w.pos o' = some p' → Opens f G R (w.out o') (w.chi o'.1) z' Vv' →
      nullifier f G z' p' (w.chi o'.1) = nullifier f G z p (w.chi o.1) → o' = o := fun o' p' z' Vv' hp' hz' e => by
    obtain ⟨c', r', v'⟩ := item hp' hz'
    by_contra n
    refine h7 ⟨_, _, _, _, _, _, r', r, x2 _, x2 _, .inr fun t => n ?_, by rw [v, v', e]⟩
    exact w.pos_inj _ _ p (Option.some.inj t ▸ hp') hp
  refine ⟨A, fun i e => ?_⟩
  cases d : w.dummy i with
  | true =>
    refine absurd ⟨_, _, _, _, (w.base i, none), _, ⟨x1 i.1, ?_⟩, r, x2 _, x2 _, .inr (by simp), ?_⟩ h7
    · exact hC _ (mem_union_right _ (mem_image.mpr ⟨_, (listed i).2, rfl⟩))
    · rw [v, ← e, w.dummy_nf i d, x3]; rfl
  | false =>
    obtain ⟨o', p', a, b, t⟩ := w.real i d
    obtain rfl := A o' p' _ _ a b (t ▸ e)
    exact ⟨rfl, b, h.same b hz⟩

/-- A note is harmed. It can be opened, and either another record that can be opened has its nullifier, or an input
shows its nullifier and is a dummy, does not open it, or has other keys. -/
def Ledger.Harmed (w : Ledger f G R nT) : Prop :=
  ∃ o p z Vv, w.pos o = some p ∧ Opens f G R (w.out o) (w.chi o.1) z Vv ∧
    ((∃ o' p' z' Vv', o' ≠ o ∧ w.pos o' = some p' ∧ Opens f G R (w.out o') (w.chi o'.1) z' Vv' ∧
        nullifier f G z' p' (w.chi o'.1) = nullifier f G z p (w.chi o.1)) ∨
      ∃ i, w.nf i = nullifier f G z p (w.chi o.1) ∧ (w.dummy i = true ∨
        ¬ Opens f G R (w.out o) (w.chi o.1) (w.z i) (w.Vv i) ∨ G.nk (w.z i).1 ≠ G.nk z.1 ∨ (w.z i).2.1 ≠ z.2.1))

omit [DecidableEq Y] in
/-- No note is harmed exactly if the conclusion of no_burn holds for every record that can be opened. -/
theorem Ledger.not_harmed (w : Ledger f G R nT) : ¬ w.Harmed ↔
    ∀ o p z Vv, w.pos o = some p → Opens f G R (w.out o) (w.chi o.1) z Vv →
      (∀ o' p' z' Vv', w.pos o' = some p' → Opens f G R (w.out o') (w.chi o'.1) z' Vv' →
        nullifier f G z' p' (w.chi o'.1) = nullifier f G z p (w.chi o.1) → o' = o) ∧
      ∀ i, w.nf i = nullifier f G z p (w.chi o.1) → w.dummy i = false ∧
        Opens f G R (w.out o) (w.chi o.1) (w.z i) (w.Vv i) ∧ G.nk (w.z i).1 = G.nk z.1 ∧ (w.z i).2.1 = z.2.1 := by
  simp only [Ledger.Harmed, not_exists, not_and, not_or, not_not, Bool.not_eq_true]
  refine forall₄_congr fun o p z Vv => imp_congr_right fun _ => imp_congr_right fun _ => and_congr_left' ?_
  exact forall₄_congr fun o' p' z' Vv' => ⟨fun h a b c => by_contra fun n => h n a b c, fun h n a b c => n (h a b c)⟩

/-- The rest of what slot j fixed before its challenge: the answer u gives eta', the constants of the inputs are
listed, and the new positions lie in the window. -/
def Ledger.Listed {Par : Type*} (w : Ledger f G R nT) (eta' : X → N) (s : Before Par S Ak Kx J1 J2 K V E N)
    (j : Fin nT) (u : X) : Prop :=
  w.eta' j = eta' u ∧ ∀ b, w.base (j, b) ∈ s.bases ∧ ∀ p, w.pos (j, b) = some p → p ∈ s.window

variable {Cr Par : Type*} [Fintype Y] [Fintype X] [DecidableEq J1] [DecidableEq J2]
  [Fintype S] [Fintype Ak] [Fintype Kx] [Fintype V] [Fintype E] [Fintype N]
/-- **Theorem 3 for classical queries, given extraction**, for any list of parameter sets. Under the set p a batch has
at most n p slots and a challenge is valid with density ρ p. Windows have at most P positions, m bounds every n p,
and κ bounds every ρ p times 2 n p. The page's C is 2m(P + 1), and C-bar is κ(P + 1). -/
theorem no_burn_rom (f : FixedCode Ak J2 K V E N) (qc : Cr → Y) (hc : qc.Injective) (q3 : D → Y) (h3 : q3.Injective)
    (Gc : Cr → Prog S (S × Ak × Kx) (J1 → K) K V E N) (Rx : X → J1 ⊕ J2 → V) (hR : Reg (fun _ => True) Rx 1)
    (ok : Par → X → Prop) (chi : X → E) (eta' : X → N) (ρ : Par → ℝ) (hρ : ∀ p, 0 ≤ ρ p)
    (r1 : ∀ p, Reg (ok p) chi (ρ p)) (r2 : ∀ p, Reg (ok p) (fun x => (f.eta (chi x), eta' x)) (ρ p))
    (C : List (Y × X) → D → Before Par S Ak Kx J1 J2 K V E N) (hC : Stable q3 C) (n : Par → ℕ) (m P : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ) (hm : ∀ p, n p ≤ m) (hn : ∀ p, ρ p * (2 * n p : ℕ) ≤ κ)
    (c1 : ∀ l d, (C l d).outs.card ≤ 2 * n (C l d).par ∧ (C l d).window.card ≤ P ∧
      (C l d).bases.card ≤ 2 * n (C l d).par)
    (Q : ℕ) (t : DT Y X) (hQ : t.depthLE Q) (Win Fail : List (Y × X) → Prop) (ep : ℝ) (hF : PrLe t Fail ep)
    (hW : ∀ l, Win l → ¬ Fail l → ∃ c x nT, lg l (qc c) = some x ∧ ∃ w : Ledger f (Gc c) (Rx x) nT, w.Harmed ∧
      ∀ j, ∃ d u, w.Asked q3 ok chi C l j d u ∧ w.Listed eta' (C l d) j u) :
    PrLe t Win (ep + (Q * (Fintype.card S * (Fintype.card S + 1) / 2 * Fintype.card Ak / Fintype.card V)
        + Q * (κ * (2 * Fintype.card (S × Ak × Kx) / Fintype.card E)))
      + (Q ^ 2 * (κ * (P + 1)) ^ 2 + Q * (2 * m * (P + 1) : ℕ) * (κ * (P + 1))) / (2 * Fintype.card N)) := by
  have a := good_rom f qc hc q3 h3 Gc Rx hR ok chi ρ hρ r1 C hC κ hκ
    (fun l d => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (c1 l d).1) (hρ _)).trans (hn _)) Q t hQ
  have k := fun l d => items_card f (C l d).G (C l d).R _ _ _ _ P (c1 l d).1 (c1 l d).2.1 (c1 l d).2.2
  have b := nullifier_bound q3 h3
    (fun l d => items f (C l d).G (C l d).R (C l d).outs (C l d).window (C l d).bases)
    (fun p l d e => by simp only [hC p l d e]) (fun l d => (C l d).par) (fun p l d e => by simp only [hC p l d e])
    ok _ ρ hρ r2 (2 * m * (P + 1)) (κ * (P + 1)) (by positivity)
    (fun l d => (k l d).trans (by have := hm (C l d).par; gcongr))
    (fun l d => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k l d)) (hρ _)).trans (by
      have := mul_le_mul_of_nonneg_right (hn (C l d).par) (show (0 : ℝ) ≤ P + 1 by positivity)
      push_cast at this ⊢; linarith)) Q t hQ
  rw [prLe_iff] at *
  refine ((hF.or a).or b).mono (fun O h => ?_) le_rfl
  by_contra z
  simp only [not_or] at z
  obtain ⟨c, x, nT, e, w, bad, hw⟩ := hW _ h z.1.1
  choose bat u A L using hw
  have g : w.Good := by_contra fun g => z.1.2 ⟨c, x, nT, e, w, g, fun j => ⟨_, _, A j⟩⟩
  exact w.not_harmed.mpr (fun _ _ _ _ => no_burn w g q3 (fun l d => ok (C l d).par) _ _ (fun d => (C _ d).outs) (fun d => (C _ d).window)
    (fun d => (C _ d).bases) _ bat (fun j => by rw [(A j).2.2.2.1, (A j).2.2.2.2.1])
    (fun j => ⟨u j, (A j).1, (A j).2.1, by rw [(A j).2.2.1, (L j).1]⟩)
    (fun o => ⟨(A o.1).2.2.2.2.2 o.2, ((L o.1).2 o.2).1⟩) (fun o => ((L o.1).2 o.2).2) z.2) bad
end GrayBox
#print axioms GrayBox.items_card
#print axioms GrayBox.no_burn
#print axioms GrayBox.Ledger.not_harmed
#print axioms GrayBox.no_burn_rom
