import Vrf.Transparency.Proof.Bytes.Game
import Vrf.Vole.Gadget.Main
/-! # One call wins the game rarely -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Rounds Function
open Fintype (card)
variable {cap : ℕ} {T T' : Tb cap}

theorem exact_G : G.Exact := (Crt.exact_sets (11, 121) (by decide)).1
theorem card_chal : card G.Chal = 2 ^ 121 := (@Nat.card_eq_fintype_card _ (_)).symm.trans (Crt.exact_sets (11, 121) (by decide)).2.2.1
theorem card_E : card G.E = 312 := Nat.card_eq_fintype_card.symm.trans (Crt.exact_sets (11, 121) (by decide)).2.1
theorem spot_lt (p : {p : G.Pos // G.lead p.1}) : p.1.1.val < 11 ∧ p.1.2.val < 11 := ⟨p.1.1.2, p.1.2.2.trans_eq (by rw [gn])⟩
theorem spotNo_lt (p) : spotNo p < 121 := by have := spot_lt p; unfold spotNo; omega
theorem spotNo_inj : Injective spotNo := by
  rintro ⟨⟨i, t⟩, _⟩ ⟨⟨i', t'⟩, _⟩ e
  have := spot_lt ⟨⟨i, t⟩, trivial⟩; have := spot_lt ⟨⟨i', t'⟩, trivial⟩
  simp only [spotNo] at *
  obtain rfl : i = i' := Fin.ext (by omega)
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl
theorem chance_one {l : List Pt} {z} (m : z ∈ l) (h : T z = none) (E : Fin (2 ^ cap) → Prop) :
    chance (reveal (law cap) l T) (fun T' => E (fill T' z)) = frac E :=
  (chance_cell (e := fun _ : Unit => z) (fun _ _ _ => rfl) (fun _ => m) (fun _ => h) (fun g => E (g ())) 0).trans
    (frac_equiv (Equiv.funUnique Unit _) E)
theorem frac_both {α β : Type} [Fintype α] [Fintype β] (a : α) (E : β → Prop) :
    frac (fun y : α × β => y.1 = a ∧ E y.2) = 1 / card α * frac E := by
  have (b : β) : frac (fun x : α => x = a ∧ E b) = 1 / card α * if E b then 1 else 0 := by
    by_cases h : E b <;> simp [h, frac_eq_zero, frac_point]
  rw [frac_prod', funext this, ← Finset.mul_expect]; rfl
/-- The grinding bits and the challenge of the last call. -/
theorem frac_last (hc : 137 ≤ cap) (E : G.Chal → Prop) :
    frac (fun v : Fin (2 ^ cap) => field v 128 9 = 0 ∧ E (bits spotNo v)) = 1 / 2 ^ 9 * frac E := by
  have := ((Even.equiv (Equiv.sumArrowEquivProdArrow (Fin 9) _ F2)).comp (even_bits (pos := Sum.elim (128 + ·.val) spotNo) (n := cap)
    (Injective.sumElim (fun _ _ e => Fin.ext (Nat.add_left_cancel e)) spotNo_inj fun a b e => by have := spotNo_lt b; omega)
    (by rintro (a | b); exacts [by have := a.2; simp; omega, by have := spotNo_lt b; simp; omega])) fun y => y.1 = 0 ∧ E y.2)
  rw [frac_both] at this
  refine (frac_congr fun v => and_congr_left fun _ => ⟨fun e => funext fun i => ?_, fun e => eq_of_bit fun i => ?_⟩).trans
    (this.trans (by simp; norm_num))
  · exact (bit_field i.2).symm.trans (by rw [e]; simp [bit])
  · by_cases c : i < 9
    · exact (bit_field c).trans ((congrFun e ⟨i, c⟩).trans (by simp [bit]))
    · rw [bit_of_lt (field_lt ..) (not_lt.1 c)]; simp [bit]
theorem frac_portion {α : Type} (i j : Fintype α) (E : α → Prop) : @frac α i E = @portion α j E :=
  (frac_inst i j E).trans (portion_eq E).symm
theorem line_frac {S : Shape} {R : Rel S.K S.Wit S.Pad} {s m P} {n : ℝ} (i : Fintype (Fin S.ln × R.Col → S.K)) (h : P.ncard ≤ n) :
    frac (fun M : Fin S.ln × R.Col → S.K => R.LuckyLine s m P (curry M)) ≤ n ^ 3 / 6 / card S.K ^ S.ln :=
  (frac_equiv (Equiv.curry ..) (R.LuckyLine s m P)).le.trans ((portion_eq _).symm.le.trans (line_le h))
theorem last_frac {S : Shape} {A φ a a0 n} (i : Fintype S.Chal) (h : Nat.card S.Chal = n) :
    frac (LuckyLast (S := S) A φ a a0) ≤ max 2 (S.dm + 1) / n := by
  have := last_le A φ a a0
  rw [← @Nat.card_eq_fintype_card _ (_), h] at this; exact (frac_portion _ _ _).le.trans this
theorem Hd.few (y : Hd cap) : ((y.P T).ncard : ℝ) ≤ 2 ^ 121 := by
  have : (y.P T).ncard ≤ 2 ^ 121 := (points_few ..).trans_eq (Crt.exact_sets (11, 121) (by decide)).2.2.1
  exact_mod_cast this
theorem val_hash (x : Item cap) (g : Full cap) (σ c e l) : val g (x.F.fresh.hash σ c e l) =
    bits maskNo ((g (.label σ (prodNo e) (numb x.F.at' l))).val % 2 ^ masks x.z) := rfl
theorem pick_some {σ i j c y} (h : pickLeaf T σ i j c = some y) : T (.leaf σ (leafNode i (index j)) y.1) = some y.2 ∧ word 256 y.2 = c := by
  unfold pickLeaf at h; split_ifs at h with k; cases h; exact k.choose_spec
theorem points_congr {y : Hd cap} (a : ∀ i j (s : Word 128) t, word 256 t.val = y.f.1 i j →
      (T' (.leaf y.σ (leafNode i (index j)) s) = some t ↔ T (.leaf y.σ (leafNode i (index j)) s) = some t))
    (b : ∀ z ∈ labelPts y.σ y.x.F.ℓ, T' z = T z) : y.P T' = y.P T := by
  have p : ∀ i j, pickLeaf T' y.σ i j (y.f.1 i j) = pickLeaf T y.σ i j (y.f.1 i j) := fun i j => by
    have : (fun u : Word 128 × Fin (2 ^ cap) => T' (.leaf y.σ (leafNode i (index j)) u.1) = some u.2 ∧ word 256 u.2 = y.f.1 i j) =
      fun u => T (.leaf y.σ (leafNode i (index j)) u.1) = some u.2 ∧ word 256 u.2 = y.f.1 i j :=
        funext fun u => propext (and_congr_left (a i j _ _))
    simp only [pickLeaf, this]
  have s : y.seeds T' = y.seeds T := by unfold Hd.seeds; simp only [p]
  have t : y.tapes T' = y.tapes T := by unfold Hd.tapes; simp only [p]
  have l (k l) : fill T' (.label y.σ (prodNo k) (numb y.x.F.at' l)) = fill T (.label y.σ (prodNo k) (numb y.x.F.at' l)) := by
    rw [fill, b _ (List.mem_flatMap.2 ⟨k, by simp, List.mem_map.2 ⟨_, List.mem_range.2 (numb_lt (at_inj _) l fun k => (y.x.F.wit k).2), rfl⟩⟩)]; rfl
  unfold Hd.P; rw [s, t]
  refine (congrArg _ (funext₂ fun i j => by rw [p])).trans (points_hash _ _ _ _ _ _ _ fun k _ => ?_)
  exact (val_hash _ _ _ y.f.1 ..).trans ((congrArg (fun v : Fin (2 ^ cap) => bits maskNo (v.val % _)) (l ..)).trans (val_hash _ _ _ y.f.1 ..).symm)

namespace Kit
variable {κ : Kit cap}
def Side : Pt → Prop | .label .. | .alpha _ | .beta _ | .seed _ => True | _ => False
def trigger : Pt → Pt | .line h .. | .second h .. => .line h 0 0 | .weight h _ | .third h _ => .weight h 0 | z => z
theorem side {st : Stmt} {σ ℓ z} (m : z ∈ st.points ++ labelPts σ ℓ) : Side z := by
  simp only [Stmt.points, labelPts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with ⟨_, -, rfl | rfl | rfl⟩ | ⟨_, -, _, -, rfl⟩ <;> trivial
theorem of_lines {h z} (k : 0 < κ.big) (m : z ∈ κ.lines h) : ∃ r i, z = .line h r i ∧ r < 4 ∧ i < κ.big := by
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨0, 0, rfl, by omega, k⟩
  · obtain ⟨p, a, rfl⟩ := List.mem_map.1 m
    exact ⟨_, _, rfl, (List.mem_product.1 (List.mem_filter.1 a).1).imp List.mem_range.1 List.mem_range.1⟩
theorem of_chis {h z} (k : 0 < κ.big) (m : z ∈ κ.chis h) : ∃ i, z = .weight h i ∧ i < κ.big := by
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨0, rfl, k⟩
  · obtain ⟨p, a, rfl⟩ := List.mem_map.1 m
    exact ⟨_, rfl, by simpa using (List.mem_filter.1 a).1⟩
theorem self (z) : z ∈ κ.cell z := by
  cases z <;> simp only [cell, List.mem_append, List.mem_singleton, or_true] <;> split
  exacts [mem_lines ‹_ ∧ _›.1 ‹_ ∧ _›.2, .head _, mem_chis ‹_›, .head _]
/-- The other points of a cell. -/
theorem mem_cell (k : 0 < κ.big) {x z} (m : x ∈ κ.cell z) : x = z ∨ (isFirst z ∧ Side x) ∨
    (∃ h r i, x = .line h r i ∧ r < 4 ∧ i < κ.big ∧ κ.lines h ⊆ κ.cell z) ∨
    ∃ h i, x = .weight h i ∧ i < κ.big ∧ κ.chis h ⊆ κ.cell z := by
  cases z <;> simp only [cell] at m ⊢ <;> try exact .inl (List.mem_singleton.1 m)
  · exact (List.mem_append.1 m).elim (fun m => .inr (.inl ⟨trivial, side m⟩)) fun m => .inl (List.mem_singleton.1 m)
  · split at m
    · obtain ⟨r, i, rfl, c, d⟩ := of_lines k m
      rw [if_pos ‹_›]; exact .inr (.inr (.inl ⟨_, r, i, rfl, c, d, List.Subset.refl _⟩))
    · exact .inl (List.mem_singleton.1 m)
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨r, i, rfl, c, d⟩ := of_lines k m
      exact .inr (.inr (.inl ⟨_, r, i, rfl, c, d, List.subset_append_left ..⟩))
    · exact .inl (List.mem_singleton.1 m)
  · split at m
    · obtain ⟨i, rfl, c⟩ := of_chis k m
      rw [if_pos ‹_›]; exact .inr (.inr (.inr ⟨_, i, rfl, c, List.Subset.refl _⟩))
    · exact .inl (List.mem_singleton.1 m)
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨i, rfl, c⟩ := of_chis k m
      exact .inr (.inr (.inr ⟨_, i, rfl, c, List.subset_append_left ..⟩))
    · exact .inl (List.mem_singleton.1 m)
theorem closed (k : 0 < κ.big) (z) : ∀ x ∈ κ.cell z, κ.cell x ⊆ κ.cell z := fun x m => by
  rcases mem_cell k m with rfl | ⟨-, s⟩ | ⟨h, r, i, rfl, a, b, c⟩ | ⟨h, i, rfl, a, b⟩
  · exact List.Subset.refl _
  · cases x <;> first | exact s.elim | simpa [cell] using m
  · rwa [cell, if_pos ⟨a, b⟩]
  · rwa [cell, if_pos a]
theorem small (z) : ((κ.cell z).filter fun x => ¬ (links cap).Loose x).length ≤ 2 := by
  have a (h) : ((κ.lines h).filter fun x => ¬ (links cap).Loose x).length ≤ 1 := by
    rw [lines, List.filter_cons, List.filter_eq_nil_iff.2 fun x m => ?_]
    · split <;> simp
    obtain ⟨p, a, rfl⟩ := List.mem_map.1 m
    have : ¬ (p.1 = 0 ∧ p.2 = 0) := fun e => of_decide_eq_true (List.mem_filter.1 a).2 (Prod.ext e.1 e.2)
    simp [Links.Loose, links, names, head, this]
  have b (h) : ((κ.chis h).filter fun x => ¬ (links cap).Loose x).length ≤ 1 := by
    rw [chis, List.filter_cons, List.filter_eq_nil_iff.2 fun x m => ?_]
    · split <;> simp
    obtain ⟨p, a, rfl⟩ := List.mem_map.1 m
    have : ¬ p = 0 := of_decide_eq_true (List.mem_filter.1 a).2
    simp [Links.Loose, links, names, head, this]
  have one (x : Pt) : ([x].filter fun x => ¬ (links cap).Loose x).length ≤ 1 := List.length_filter_le ..
  cases z <;> simp only [cell] <;> try exact (one _).trans one_le_two
  · rw [List.filter_append, List.filter_eq_nil_iff.2 fun x m => ?_]
    · exact (one _).trans one_le_two
    have := side m
    cases x <;> first | exact this.elim | simp [Links.Loose, links, names, head]
  · split; exacts [(a _).trans one_le_two, (one _).trans one_le_two]
  · rw [List.filter_append, List.length_append]; exact add_le_add (a _) (one _)
  · split; exacts [(b _).trans one_le_two, (one _).trans one_le_two]
  · rw [List.filter_append, List.length_append]; exact add_le_add (b _) (one _)
theorem spread (hc : 384 ≤ cap) (z : Pt) (d) : chance (law cap z) (head z · = some d) ≤ 1 / 2 ^ 256 := by
  rw [law, chance_frac]
  have a (n) : frac (fun v : Fin (2 ^ cap) => v.val % 2 ^ 256 = n) ≤ 1 / 2 ^ 256 := by
    simpa only [field_zero] using frac_field (a := 0) (n := 256) (cap := cap) (by omega) n
  let n : ℕ := d.elim id (·.2.2)
  cases z <;> first
    | (refine (frac_mono fun v e => ?_).trans (a n); cases e <;> rfl)
    | (refine (frac_mono fun v e => ?_).trans (frac_field (a := 128) (n := 256) hc n); cases e; rfl)
theorem leaf_cell (k : 0 < κ.big) {σ p s z} (m : .leaf σ p s ∈ κ.cell z) : z = .leaf σ p s := by
  rcases mem_cell k m with e | ⟨-, s⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e, -⟩
  exacts [e.symm, s.elim, (nomatch e), nomatch e]
theorem first_cell (k : 0 < κ.big) (z x x' : Pt) (m : x ∈ κ.cell z) (m' : x' ∈ κ.cell z) (a : isFirst x) (a' : isFirst x') : x = x' := by
  have key {x} (m : x ∈ κ.cell z) (a : isFirst x) : x = z := by
    rcases mem_cell k m with e | ⟨-, s⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
    exacts [e, by cases x <;> first | exact a.elim | exact s.elim, a.elim, a.elim]
  rw [key m a, key m' a']
theorem Few.back (g : Grows T T') (c : κ.Few T') : κ.Few T :=
  le_trans (Set.encard_le_encard fun _ h => And.intro h.1 (g.ne_none h.2)) c
theorem still (k : 0 < κ.big) (hc : 384 ≤ cap) {z} (rd : κ.Ready T) (hz : T z = none) :
    chance (reveal (law cap) (κ.cell z) T) (fun T' => κ.Few T' ∧ ¬ Still T T') ≤ κ.N / 2 ^ 256 := by
  have key : ∀ T' ∈ (reveal (law cap) (κ.cell z) T).support, ¬ Still T T' → ∃ (y : Hd cap) (st : Stmt) (i : Fin 11) (j : Idx (G.n i)) (s : ℕ),
      z = .leaf y.σ (leafNode i (index j)) s ∧ T (y.pt st) ≠ none ∧ word 256 (fill T' z) = y.f.1 i j := fun T' m ns => by
    obtain ⟨g, -, out⟩ := mem_reveal m
    by_contra c
    refine ns fun y st hy => points_congr (fun i j s t e => ⟨fun a => ?_, g _ _⟩) fun x hx => old g (rd _ hy x ?_)
    · by_cases o : .leaf y.σ (leafNode i (index j)) s ∈ κ.cell z
      · cases leaf_cell k o
        exact (c ⟨y, st, i, j, s, rfl, hy, by rw [fill_eq2 a, e]⟩).elim
      · rwa [← out _ o]
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  have h0 : (0 : ℝ) ≤ κ.N / 2 ^ 256 := by positivity
  by_cases cp : κ.Few T
  swap
  · rw [chance_none]; · exact h0
    exact fun T' m a => cp (a.1.back (mem_reveal m).1)
  let n : ℕ := match z with | .leaf _ p _ => 2048 * ((p - 22528) % 11) + (p - 22528) / 11 | _ => 0
  let B : Set (Word 256) := (fun z : Pt => match z with | .first _ _ _ c .. => word 256 (c.getD n 0) | _ => 0) '' {z | isFirst z ∧ T z ≠ none}
  refine le_trans (chance_mono (E' := fun T' => word 256 (field (fill T' z) 0 256) ∈ B) ?_) ?_
  · intro T' m a
    obtain ⟨y, st, i, j, s, rfl, hy, e⟩ := key T' m a.2
    refine ⟨y.pt st, ⟨trivial, hy⟩, ?_⟩
    have : n = 2048 * i.val + index j := by have := i.2; simp only [n, leafNode]; omega
    simp only [Hd.pt, this, List.getD_eq_getElem?_getD, comList_get, Option.getD_some, ← e, field_zero]; rfl
  rw [chance_one (self z) hz fun v => word 256 (field v 0 256) ∈ B, even_field (by omega) (· ∈ B)]
  refine (frac_le_ncard (n := κ.N) ?_).trans_eq (by simp only [Fintype.card_fin]; norm_num)
  have : B.encard ≤ κ.N := (Set.encard_image_le ..).trans cp
  rw [← (Set.finite_of_encard_le_coe this).cast_ncard_eq] at this
  exact_mod_cast this

variable (k : κ.Fine) (hc : 384 ≤ cap) (n : ¬ (links cap).Clash T)
include k hc n
theorem at_rare (rd : κ.Ready T) {z l} (sub : κ.cell z ⊆ l) (hz : T z = none) :
    chance (reveal (law cap) l T) (fun T' => κ.At T (fill T') z) ≤ 3 / 2 ^ 128 := by
  by_cases e : ∃ g, κ.At T g z
  swap
  · rw [chance_none fun v _ h => e ⟨_, h⟩]; positivity
  obtain ⟨g, e⟩ := e
  have cK : (card K : ℝ) = 2 ^ 128 := by exact_mod_cast Gf.card
  cases e with
  | @line y h a =>
    have gd := a.good k
    let E (M : Fin 4 × Rel.Col (S := y.x.S) y.x.L.rel → K) := Rel.LuckyLine (S := y.x.S) y.x.L.rel y.x.s () (y.P T) (curry M)
    have m (p : Fin 4 × Rel.Col (S := y.x.S) y.x.L.rel) := mem_lines (κ := κ) (h := h) p.1.2 (gd.col_lt p.2)
    refine le_trans (chance_mono ?_) ((chance_cell (e := fun p : Fin 4 × _ => Pt.line h p.1 (y.x.F.column p.2)) ?_
      (fun p => sub (by simpa [cell, k.pos] using m p)) (fun p => by_contra fun o => rd _ o _ ?_ hz)
      (fun g => E fun p => Gf.ofWord (field (g p) 0 128)) 0).le.trans ?_)
    · intro T' _ b
      cases b with | line a' b => cases a.unique k n a'; exact b
    · intro p p' e
      simp only [Pt.line.injEq] at e
      exact Prod.ext (Fin.ext e.2.1) (gd.col e.2.2)
    · rw [cell, if_pos ⟨p.1.2, gd.col_lt _⟩]; exact .head _
    rw [(even_K (a := 0) (by omega)).pi E]
    refine (line_frac (S := y.x.S) (R := y.x.L.rel) (s := y.x.s) (m := ()) _ (y.few (T := T))).trans ?_
    rw [show (card y.x.S.K : ℝ) = 2 ^ 128 from cK, show y.x.S.ln = 4 from rfl]; norm_num
  | @inner r y h c l' a p f =>
    refine le_trans (chance_mono ?_) ((chance_one (sub (self _)) hz fun v => Rel.Doom.LuckyAsk (S := y.x.S) y.x.L.doom y.x.s () (y.A T)
      ((c, a) :: l') (Gf.ofWord (field v 0 128))).le.trans ?_)
    · intro T' _ b
      generalize e : Pt.inner h (sent y.x.z r a) = z at b
      cases b with
      | inner p' f' b =>
        obtain ⟨rfl, e₂⟩ := Pt.inner.inj e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := p.unique k n p'
        cases sent_inj f f' e₂; exact b
      | _ => cases e
    have := ask_le (S := y.x.S) (R := y.x.L.rel) (s := y.x.s) (m := ()) y.x.L.doom (y.A T) ((c, a) :: l')
    rw [← frac_portion (inferInstanceAs (Fintype K))] at this
    refine (even_K (a := 0) (by omega) _).le.trans (this.trans ?_)
    rw [cK]; norm_num
  | @chi y h c l' p b =>
    have gd := p.start.1.good k
    let d (j : {j : y.x.L.Req // j ≠ .format}) := y.x.L.rel.high y.x.s () ((c, (0 : Fin 2 → K)) :: l') j.1 (slope (y.A T))
    have z0 : y.x.L.rel.high y.x.s () ((c, (0 : Fin 2 → K)) :: l') .format (slope (y.A T)) = 0 := if_pos ⟨fun _ _ => rfl, p.shaped.2⟩
    obtain ⟨j, hj⟩ := b.1
    refine le_trans (chance_mono ?_) ((chance_cell (e := fun j : {j : y.x.L.Req // j ≠ .format} => Pt.weight h (y.x.F.con j.1)) ?_
      (fun p => sub (by simpa [cell, k.pos] using mem_chis (gd.con_lt _))) (fun p => by_contra fun o => rd _ o _ ?_ hz)
      (fun g => ∑ j, Gf.ofWord (field (g j) 0 128) * d j + 0 = 0) 0).le.trans ?_)
    · intro T' _ b
      cases b with | chi p' b =>
      obtain ⟨-, rfl, rfl, rfl⟩ := p.unique k n p'
      have : ∑ j, y.x.weights (fill T') h j * y.x.L.rel.high y.x.s () ((c, (0 : Fin 2 → K)) :: l') j (slope (y.A T)) = 0 := b.2
      rw [← Finset.sum_erase (a := Lists.Req.format) _ (by rw [z0, mul_zero]),
        Finset.sum_subtype (p := (· ≠ .format)) _ (by simp)] at this
      rw [add_zero]; exact this
    · intro p p' e
      exact Subtype.ext (gd.con _ _ p.2 p'.2 (Pt.weight.inj e).2)
    · rw [cell, if_pos (gd.con_lt _)]; exact .head _
    rw [(even_K (a := 0) (by omega)).pi fun χ => ∑ j, χ j * d j + 0 = 0]
    refine (frac_dot (d := d) (k := ⟨j, fun e => hj (e ▸ z0)⟩) hj 0).trans ?_
    rw [cK]; norm_num
  | @last y h c l' a a0 v i p d =>
    let E := LuckyLast (y.A T) (Rel.batch (S := y.x.S) y.x.L.rel y.x.s () ((c, (0 : Fin 2 → K)) :: l') (y.x.weights (fill T) h)) a a0
    refine le_trans (chance_mono ?_) ((chance_one (sub (self _)) hz fun v => field v 128 9 = 0 ∧ E (bits spotNo v)).le.trans ?_)
    · intro T' _ b
      generalize e : Pt.last (v.val % 2 ^ 256) i = z at b
      cases b with
      | last p' d' b b' =>
        obtain ⟨e₀, rfl⟩ := Pt.last.inj e
        obtain ⟨rfl, e'⟩ := Pt.third.inj (same_pt n d d' rfl (congrArg (some ∘ Sum.inl) e₀.symm))
        obtain ⟨-, rfl, rfl, rfl⟩ := p.unique k n p'
        obtain ⟨e₁, e₂⟩ := List.cons.inj e'
        cases Gf.word_injective e₁; cases words_inj e₂
        cases d.symm.trans d'; exact ⟨b, b'⟩
      | _ => cases e
    rw [frac_last (by omega) E]
    refine (mul_le_mul_of_nonneg_left (last_frac (S := y.x.S) _ (Crt.exact_sets (11, 121) (by decide)).2.2.1) (by positivity)).trans ?_
    rw [show y.x.S.dm = 8 from rfl]; norm_num
omit hc n in
theorem one_at {z x x' g g'} (m : x ∈ κ.cell z) (m' : x' ∈ κ.cell z) (a : κ.At T g x) (a' : κ.At T g' x') : x = x' := by
  suffices ∀ {x g}, x ∈ κ.cell z → κ.At T g x → x = trigger z by rw [this m a, this m' a']
  clear m m' a a'
  intro x g m a
  have l {h} (m : x ∈ κ.lines h) : x = .line h 0 0 := by obtain ⟨_, _, rfl, -⟩ := of_lines k.pos m; cases a; rfl
  have w {h} (m : x ∈ κ.chis h) : x = .weight h 0 := by obtain ⟨_, rfl, -⟩ := of_chis k.pos m; cases a; rfl
  cases z <;> simp only [cell] at m <;> first | exact List.mem_singleton.1 m | skip
  · rcases List.mem_append.1 m with m | m
    · have := side m; cases a <;> exact this.elim
    · exact List.mem_singleton.1 m
  · split at m
    exacts [l m, by cases List.mem_singleton.1 m; cases a; rfl]
  · exact (List.mem_append.1 m).elim l fun m => by cases List.mem_singleton.1 m; cases a
  · split at m
    exacts [w m, by cases List.mem_singleton.1 m; cases a; rfl]
  · exact (List.mem_append.1 m).elim w fun m => by cases List.mem_singleton.1 m; cases a
omit n in
theorem ok : κ.game.Ok (law cap) (3 / 2 ^ 128 + κ.N / 2 ^ 256) (1 / 2 ^ 256) 1 2 where
  spread := spread hc
  few z := by
    show (names z).card ≤ 1
    cases z <;> simp only [names] <;> first | (split <;> simp) | simp | (rename_i st _ _ _ _ _; cases st <;> simp [Stmt.names])
  self := self
  closed := closed k.pos
  small := small
  start := by rintro ⟨-, _, a, -⟩; exact a rfl
  rare T z rd c nw hz := by
    refine le_trans (chance_mono (E' := fun T' => (∃ x ∈ κ.cell z, T x = none ∧ κ.At T (fill T') x) ∨ κ.Few T' ∧ ¬ Still T T') ?_)
      ((chance_or _ _ _).trans (add_le_add ?_ (still k.pos hc rd hz)))
    · rintro T' m ⟨⟨cp, x, a, b⟩, -, q⟩
      refine or_iff_not_imp_right.2 fun s => ?_
      replace s : Still T T' := not_not.1 fun o => s ⟨cp, o⟩
      obtain ⟨g, -, out⟩ := mem_reveal m
      by_cases o : T x = none
      · have i : x ∈ κ.cell z := by_contra fun i => a ((out x i).trans o)
        exact ⟨x, i, o, b.back k rd s (q.subset fun d hd => by simp only [Finset.mem_biUnion, List.mem_toFinset]; exact ⟨x, i, hd⟩)⟩
      · exact (nw ⟨cp.back g, x, o, (b.back k rd s (q.names o)).congr k fun u hu => fill_old g (rd _ o u hu)⟩).elim
    by_cases e : ∃ x ∈ κ.cell z, T x = none ∧ ∃ g, κ.At T g x
    · obtain ⟨x, m, o, g, a⟩ := e
      refine le_trans (chance_mono ?_) (at_rare k hc c rd (closed k.pos z x m) o)
      rintro T' - ⟨x', m', -, a'⟩
      exact one_at k m' m a' a ▸ a'
    · rw [chance_none]; · positivity
      exact fun T' _ ⟨x, m, o, a⟩ => e ⟨x, m, o, _, a⟩
end Kit
end Vrf.Transparency.Bytes
