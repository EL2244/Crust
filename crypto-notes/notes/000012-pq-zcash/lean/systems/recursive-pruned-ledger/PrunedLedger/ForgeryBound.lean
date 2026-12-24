import PrunedLedger.ForgeryGame
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! The forgery bound -/
namespace PrunedLedger.M.ForgeryGame
open Finset Function
open scoped BigOperators
variable {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {U n : Nat} {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {enc : X ⊕ Y → List Nat} {a : Fin U} {o : Fin U → Fin n} {d d' : Dev X Y} {i : Nat} {b : Bool} {t t' : X → Key}
local notation "W" => win H S G enc a o
local notation "ON" => dv H enc a o
theorem add_get {l : List X} {x p} (h : l[i]? = some p) : (add l x)[i]? = some p := by
  unfold add; split; exact h; rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
theorem mem_add {l : List X} {x y} : y ∈ add l x ↔ y ∈ l ∨ y = x := by
  unfold add; split <;> simp; rintro rfl; assumption
theorem add_none {l : List X} {x} (h : l[i]? = none) : ((add l x)[i]? = some x ∧ x ∉ l) ∨ (add l x)[i]? = none := by
  unfold add; split; exact .inr h
  rw [List.getElem?_eq_none_iff] at h
  rcases h.eq_or_lt with rfl | h
  · simp [*]
  · right; simp; omega
theorem win_euf {k} (h : ∀ x, (t x).sec b = k ∧ (t x).sec (!b) = (t' x).sec (!b) ∧ (t x).vr = (t' x).vr) (A : Adv U X Y) :
    ∀ nm lg, W d i b t A nm lg = euf H S G b k (embed H S G enc a o d i b (pub H S b k) t' A nm) lg := by
  induction A with
  | stop => intros; rfl
  | out a' x b' η m s => intro nm lg; simp only [win, embed, (h x).1]; split <;> simp [euf, *]; tauto
  | use a' x p k ih =>
    intro nm lg; rw [win]; unfold embed; split
    swap; exact ih ..
    obtain ⟨h1, h2, h3⟩ := h x
    rcases p with _ | ⟨b', η, m⟩ | b' <;> cases b <;> (try cases b') <;> simp_all [Op.run, Op.log, euf]
  | aux a' y k ih => exact fun _ _ => ih ..
  | «try» a' y s k ih => exact fun _ _ => ih ..
  | corrupt a' k ih => intro nm lg; simp only [win, embed]; split <;> simp [euf, *]
def Ag (p : X) (d d' : Dev X Y) : Prop := d.aux = d'.aux ∧ ∀ x ≠ p, d.key x = d'.key x
theorem Ag.aux {p} (g : Ag p d d') (a') : (ON d a').aux = (ON d' a').aux := by unfold dv; split; exacts [g.1, rfl]
theorem Ag.key {p} (g : Ag p d d') {a' x} (h : a' = a → x ≠ p) : (ON d a').key x = (ON d' a').key x := by
  unfold dv; split; exacts [g.2 x (h ‹_›), rfl]
theorem post {p} (g : Ag p d d') (e : t p = t' p) (A : Adv U X Y) :
    ∀ nm lg, nm[i]? = some p → W d i b t A nm lg = W d' i b t' A nm lg := by
  induction A with
  | stop => intros; rfl
  | out a' x b' η m s => intro nm lg h; by_cases q : p = x <;> simp [win, h, q]; simp [← q, e]
  | use a' x op k ih =>
    intro nm lg h; simp only [win, add_get h]; split <;> rename_i q
    · cases q.2; rw [e, ih _ _ _ (add_get h)]
    · rw [g.key fun u v => q ⟨u, v ▸ rfl⟩]; exact ih _ _ _ (by split; exacts [add_get h, h])
  | aux a' y k ih => intro nm lg h; simp only [win, g.aux, ih _ _ _ h]
  | «try» a' y s k ih => intro nm lg h; simp only [win, g.aux, ih _ _ _ h]
  | corrupt a' k ih => intro nm lg h; simp only [win, ih _ _ _ h]
variable (H S G enc a o) in
/-- the i-th label -/
def pt (d : Dev X Y) (i : Nat) : Adv U X Y → List X → Option X
  | .use a' x p k, nm => if a' = a ∧ (add nm x)[i]? = some x then some x
      else pt d i (k (p.run H S G ((dv H enc a o d a').key x))) (if a' = a then add nm x else nm)
  | .aux a' y k, nm => pt d i (k ((dv H enc a o d a').aux y)) nm
  | .try a' y s k, nm => pt d i (k (s = (dv H enc a o d a').aux y)) nm
  | .corrupt a' k, nm => pt d i (k (o a')) nm
  | _, _ => none
theorem pre (A : Adv U X Y) : ∀ nm lg, nm[i]? = none → match pt H S G enc a o d i A nm with
    | none => W d i b t A nm lg = false
    | some p => p ∉ nm ∧ (Ag p d d' → pt H S G enc a o d' i A nm = some p ∧
        (t p = t' p → W d i b t A nm lg = W d' i b t' A nm lg)) := by
  induction A with
  | stop => intros; rfl
  | out a' x b' η m s => intro nm lg h; simp [pt, win, h]
  | use a' x op k ih =>
    intro nm lg h
    by_cases q : a' = a ∧ (add nm x)[i]? = some x <;> simp only [win, pt, q, if_true, if_false, and_self]
    · exact ⟨((add_none h).resolve_right (by simp [q.2])).2, fun g => ⟨trivial, fun e => by rw [e, post g e _ _ _ q.2]⟩⟩
    · have := ih (op.run H S G ((ON d a').key x)) (if a' = a then add nm x else nm) lg (by
        split; exacts [(add_none h).resolve_left fun u => q ⟨‹_›, u.1⟩, h])
      split at this
      · exact this
      · refine ⟨fun m => this.1 (by split; exacts [mem_add.2 (.inl m), m]), fun g => ?_⟩
        rw [← g.key fun u v => this.1 (by rw [if_pos u]; exact mem_add.2 (.inr v.symm))]; exact this.2 g
  | aux a' y k ih =>
    intro nm lg h; have := ih ((ON d a').aux y) nm lg h; simp only [win, pt]; split at this
    exacts [this, ⟨this.1, fun g => g.aux a' ▸ this.2 g⟩]
  | «try» a' y s k ih =>
    intro nm lg h; have := ih (s = (ON d a').aux y) nm lg h; simp only [win, pt]; split at this
    exacts [this, ⟨this.1, fun g => g.aux a' ▸ this.2 g⟩]
  | corrupt a' k ih =>
    intro nm lg h; have := ih (o a') nm lg h; simp only [win, pt]; split at this
    · simp [this]
    · exact ⟨this.1, fun g => ⟨(this.2 g).1, fun e => by rw [(this.2 g).2 e]⟩⟩
theorem tries_fix {e : Y × Nat} (k : d.key = d'.key) (g : ∀ y ≠ e.1, d.aux y = d'.aux y) (A : Adv U X Y) : ∀ l (j : Nat),
    (tries H S G enc a o d A l)[j]? = some e → e.1 ∉ l ∧ (tries H S G enc a o d' A l)[j]? = some e := by
  have ax : ∀ {a' y}, (a' = a → y ≠ e.1) → (ON d a').aux y = (ON d' a').aux y := fun h => by
    unfold dv; split; exacts [g _ (h ‹_›), rfl]
  induction A with
  | stop => nofun
  | out => nofun
  | use a' x op k' ih =>
    intro l j h; simp only [tries] at h ⊢
    rw [← show (ON d a').key = (ON d' a').key by unfold dv; split; exacts [k, rfl]]; exact ih _ _ _ h
  | aux a' y k' ih =>
    intro l j h; simp only [tries] at h ⊢
    have := ih _ _ _ h
    rw [← ax fun u v => this.1 (by simp [u, v])]
    exact ⟨fun m => this.1 (by split <;> simp [m]), this.2⟩
  | «try» a' y s k' ih =>
    intro l j h; simp only [tries] at h ⊢
    split at h <;> rename_i q <;> simp only [q, if_true, if_false, not_false_eq_true, and_self]
    · cases j with
      | zero => cases h; exact ⟨q.2, rfl⟩
      | succ j => exact ih _ _ _ h
    · have := ih _ _ _ h
      rw [← ax fun u v => q ⟨u, by rw [v]; exact this.1⟩]; exact this
  | corrupt a' k' ih => intro l j h; simp only [tries] at h ⊢; split at h; cases h; rw [if_neg ‹_›]; exact ih _ _ _ h
theorem tries_len {L} (A : Adv U X Y) : ∀ nm q l, A.Lim L nm q → (tries H S G enc a o d A l).length ≤ q := by
  induction A with
  | stop => simp [tries]
  | out => simp [tries]
  | use _ _ _ _ ih => exact fun _ _ _ h => ih _ _ _ _ (h.2 _)
  | aux _ _ _ ih => exact fun _ _ _ h => ih _ _ _ _ (h _)
  | «try» a' y s k ih =>
    intro nm q l h; have w := fun r => ih r _ _ l (h.2 r); have := h.1; simp only [tries]; split
    · have := w false; simp; omega
    · exact le_trans (w _) (Nat.sub_le q 1)
  | corrupt _ _ ih => intro nm q l h; simp only [tries]; split; simp; exact ih _ _ _ _ (h _)
theorem on_real (a') : ON (real H enc (o a)) a' = real H enc (o a') := by unfold dv; split <;> simp [*]
theorem split {L} (A : Adv U X Y) : ∀ u g c nm q, A.Lim L nm q → (∀ e ∈ u, e.2.1 ∈ nm e.1) → (∀ a, (nm a).length ≤ L) →
    forges H S G enc o A u g c → ∃ a ∉ c,
    (∃ i < L, ∃ b, (∀ x, (nm a)[i]? = some x → (a, x, .strip b) ∉ u) ∧ ∀ lg, (∀ m ∈ lg, ∃ e ∈ u, e.1 = a ∧
      (nm a)[i]? = some e.2.1 ∧ m ∈ e.2.2.log b) →
      win H S G enc a o (real H enc (o a)) i b (real H enc (o a)).key A (nm a) lg) ∨
    ∀ l, (∀ y, y ∈ l ↔ (a, y) ∈ g) → ∃ e ∈ tries H S G enc a o (real H enc (o a)) A l, e.2 = (real H enc (o a)).aux e.1 := by
  induction A with
  | stop => nofun
  | out a x b η m s =>
    intro u g c nm q _ hu hl f
    obtain ⟨f1, f2, f3, f4, f5⟩ := of_decide_eq_true f
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hu _ f2)
    refine ⟨a, f1, .inl ⟨i, (List.getElem?_eq_some_iff.1 hi).1.trans_le (hl a), b, fun y e => ?_, fun lg h =>
      decide_eq_true ⟨rfl, rfl, hi, fun w => ?_, f5⟩⟩⟩
    · cases hi.symm.trans e; exact f3
    · obtain ⟨e, p, q, r, s⟩ := h m w; exact f4 e p q (Option.some.inj (r.symm.trans hi)) s
  | use a' x op k ih =>
    intro u g c nm q lim hu hl f
    have up : ∀ a, update nm a' (add (nm a') x) a = if a' = a then add (nm a) x else nm a := fun a => by
      split; subst a; simp; rw [update_of_ne (Ne.symm ‹_›)]
    obtain ⟨a, ac, h⟩ := ih _ _ _ _ _ _ (lim.2 _) (List.forall_mem_cons.2 ⟨by simp [mem_add], fun e m => by
      rw [up]; split; exacts [mem_add.2 (.inl (hu e m)), hu e m]⟩)
      (fun a => by rw [up]; split; subst a; exacts [lim.1, hl a]) f
    refine ⟨a, ac, h.imp (fun ⟨i, li, b, h1, h2⟩ => ?_) fun h l hg => by simpa only [tries, on_real] using h l hg⟩
    rw [up] at h1 h2
    have gt : ∀ y, (nm a)[i]? = some y → (if a' = a then add (nm a) x else nm a)[i]? = some y := fun y e => by
      split; exacts [add_get e, e]
    refine ⟨i, li, b, fun y e m => h1 y (gt y e) (.tail _ m), fun lg hlg => ?_⟩
    have hl' := fun m w => (hlg m w).imp fun e r => And.intro (List.mem_cons_of_mem (a', x, op) r.1)
      (And.intro r.2.1 (And.intro (gt _ r.2.2.1) r.2.2.2))
    simp only [win, on_real]; split <;> rename_i q
    swap; exact h2 lg hl'
    obtain ⟨rfl, q⟩ := q
    rw [if_pos rfl] at h1 h2 hl'
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true fun e => h1 x q (e ▸ .head _), h2 _ fun m w =>
      (List.mem_append.1 w).elim (fun w => ⟨_, .head _, rfl, q, w⟩) (hl' m)⟩
  | aux a' y k ih =>
    intro u g c nm q lim hu hl f
    obtain ⟨a, ac, h⟩ := ih _ _ _ _ _ _ (lim _) hu hl f
    refine ⟨a, ac, ?_⟩
    simp only [win, tries, on_real]
    exact h.imp_right fun h l hg => h _ fun z => by split <;> simp [*, eq_comm]
  | «try» a' y s k ih =>
    intro u g c nm q lim hu hl f
    by_cases w : a' ∉ c ∧ (a', y) ∉ g ∧ s = (real H enc (o a')).aux y
    · exact ⟨a', w.1, .inr fun l hg => ⟨(y, s), by simp [tries, hg, w.2.1], w.2.2⟩⟩
    simp only [forges, w, decide_false, Bool.false_or] at f
    obtain ⟨a, ac, h⟩ := ih _ _ _ _ _ _ (lim.2 _) hu hl f
    refine ⟨a, ac, ?_⟩
    simp only [win, tries, on_real]
    refine h.imp_right fun h l hg => ?_
    split <;> rename_i q
    swap; exact h l hg
    obtain ⟨rfl, q⟩ := q
    rw [decide_eq_false fun e => w ⟨ac, mt (hg y).2 q, e⟩] at h
    exact (h l hg).imp fun e r => ⟨.tail _ r.1, r.2⟩
  | corrupt a' k ih =>
    intro u g c nm q lim hu hl f
    obtain ⟨a, ac, h⟩ := ih _ _ _ _ _ _ (lim _) hu hl f
    simp only [List.mem_cons, not_or] at ac
    exact ⟨a, ac.2, by simpa only [win, tries, Ne.symm ac.1, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
      if_false] using h⟩
theorem upd (v) (A : Adv U X Y) : (∀ nm lg, win H S G enc a (update o a v) d i b t A nm lg = W d i b t A nm lg) ∧
    ∀ l, tries H S G enc a (update o a v) d A l = tries H S G enc a o d A l := by
  have e : dv H enc a (update o a v) d = ON d := funext fun a' => by
    unfold dv; split; rfl; rw [update_of_ne ‹_›]
  induction A with
  | corrupt a' k ih => by_cases q : a' = a <;> simp [win, tries, q, ih]
  | _ => simp [win, tries, *]

theorem swap {ι} [Fintype ι] [DecidableEq ι] [NeZero n] (p : (ι → Fin n) → Option ι)
    (hp : ∀ F x v, p F = some x → p (update F x v) = some x) (g : (ι → Fin n) → ℚ) :
    𝔼 F, g F = 𝔼 F, 𝔼 v : Fin n, g (match p F with | some x => update F x v | none => F) := by
  let e : (ι → Fin n) × Fin n → (ι → Fin n) × Fin n := fun z =>
    match p z.1 with | some x => (update z.1 x z.2, z.1 x) | none => z
  have inv : Involutive e := fun z => by
    cases q : p z.1 with
    | none => simp [e, q]
    | some x => simp [e, q, hp _ _ _ q]
  rw [← expect_product', univ_product_univ, Fintype.expect_equiv inv.toPerm _ (fun z => g z.1) fun z => by
    simp only [Involutive.coe_toPerm, e]; split <;> rfl, ← univ_product_univ, expect_product]
  exact expect_congr rfl fun _ _ => (expect_const univ_nonempty _).symm
theorem ind_nn (b) : 0 ≤ ind b := by cases b <;> simp [ind]
variable [Fintype X] [Fintype Y] [NeZero n] {A : Adv U X Y} {ε1 ε1' ε2 : ℚ}
local notation "GO" => goal H S G enc a
theorem hops (γ) : 𝔼 o : Fin U → Fin n, ind (GO o (real H enc (o a)) A γ) = adv1 H S G n enc a A γ + adv2 H S G n enc a A γ +
    𝔼 o : Fin U → Fin n, 𝔼 s : Fin n, 𝔼 F : X ⊕ Y → Fin n, ind (GO o (half H enc (side γ) s fun z => F z) A γ) := by
  rw [swap (fun _ => some a) (fun _ _ _ h => h), adv1, adv2, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_congr rfl fun o _ => ?_
  have e1 : ∀ v d, GO (update o a v) d A γ = GO o d A γ := fun v d => by
    rcases γ with _ | ⟨i, b⟩; exacts [congrArg (List.any · _) ((upd (i := 0) (b := true) (t := d.key) v A).2 _), (upd v A).1 _ _]
  have e2 : (𝔼 s1 : Fin n, 𝔼 s2 : Fin n, ind (GO o (kids H enc fun j => if j = 1 then s1 else s2) A γ)) =
      𝔼 s : Fin n, 𝔼 k : Fin n, ind (GO o (half H enc (side γ) s (under H enc (side γ) k)) A γ) := by
    cases side γ; rw [expect_comm]
    all_goals rfl
  simp only [e1, update_self, e2, expect_sub_distrib, real]; ring
theorem resample (s) (t : Nat → X → Key) (ht : ∀ (F : X ⊕ Y → Fin n) x, (half H enc b s fun z => F z).key x = t (F (.inl x)) x) :
    𝔼 F : X ⊕ Y → Fin n, ind (GO o (half H enc b s fun z => F z) A (some (i, b))) =
    𝔼 F : X ⊕ Y → Fin n, 𝔼 v : Fin n, ind (W (half H enc b s fun z => F z) i b (t v) A [] []) := by
  have ag : ∀ (F : X ⊕ Y → Fin n) p v, Ag p (half H enc b s fun z => F z) (half H enc b s fun z => update F (.inl p) v z) :=
    fun F p v => ⟨by cases b <;> simp [half, dev], fun x h => by rw [ht, ht, update_of_ne (by simpa)]⟩
  rw [swap (fun F => (pt H S G enc a o (half H enc b s fun z => F z) i A []).map .inl) fun F x v h => by
    obtain ⟨p, q, rfl⟩ := Option.map_eq_some_iff.1 h
    have := pre (H := H) (S := S) (G := G) (enc := enc) (a := a) (o := o) (i := i) (b := b) (t := t 0) (t' := t 0)
      (d := half H enc b s fun z => F z) (d' := half H enc b s fun z => update F (.inl p) v z) A [] [] rfl
    rw [q] at this; rw [(this.2 (ag F p v)).1]; rfl]
  refine expect_congr rfl fun F _ => expect_congr rfl fun v _ => congrArg ind ?_
  have := fun d' t t' => pre (H := H) (S := S) (G := G) (enc := enc) (a := a) (o := o) (i := i) (b := b) (t := t) (t' := t')
    (d := half H enc b s fun z => F z) (d' := d') A [] [] rfl
  cases q : pt H S G enc a o (half H enc b s fun z => F z) i A [] <;> simp only [q] at this
  · exact (this ⟨t 0, fun _ => 0⟩ _ (t 0)).trans (this ⟨t 0, fun _ => 0⟩ _ (t 0)).symm
  · exact (((this _ _ _).2 (ag F _ v)).2 (by rw [ht]; simp)).symm
theorem last_r : (𝔼 o : Fin U → Fin n, 𝔼 s : Fin n, 𝔼 F : X ⊕ Y → Fin n,
    ind (GO o (half H enc false s fun z => F z) A (some (i, false)))) =
    adv3 H S G n enc a A i + advEuf H S G n enc a A i false := by
  simp only [adv3, advEuf, ← expect_add_distrib]
  refine expect_congr rfl fun o _ => expect_congr rfl fun s _ => ?_
  rw [resample s (fun v x => key (H .key [v, 5]) (under H enc true s (.inl x)) (H .key [v, 4])) fun _ _ => rfl]
  refine expect_congr rfl fun F _ => ?_
  rw [← sub_eq_iff_eq_add]; congr 1
  exact expect_congr rfl fun vr _ => expect_congr rfl fun k _ => congrArg ind (win_euf (by exact fun _ => ⟨rfl, rfl, rfl⟩) ..).symm
theorem last_a : (𝔼 o : Fin U → Fin n, 𝔼 s : Fin n, 𝔼 F : X ⊕ Y → Fin n,
    ind (GO o (half H enc true s fun z => F z) A (some (i, true)))) = advEuf H S G n enc a A i true := by
  refine expect_congr rfl fun o _ => expect_congr rfl fun s _ => ?_
  rw [resample s (fun v x => key (H .key [under H enc false s (.inl x), 5]) v (H .key [under H enc false s (.inl x), 4]))
    fun _ _ => rfl]
  refine expect_congr rfl fun F _ => .symm ((expect_congr rfl fun vr _ => ?_).trans (expect_const univ_nonempty _))
  exact expect_congr rfl fun k _ => congrArg ind (win_euf (by exact fun _ => ⟨rfl, rfl, rfl⟩) ..).symm
theorem last_tag {L q} (lim : A.Lim L (fun _ => []) q) (s) :
    𝔼 F : X ⊕ Y → Fin n, ind (GO o (half H enc false s fun z => F z) A none) ≤ q / n := by
  let tr := fun F : X ⊕ Y → Fin n => tries H S G enc a o (half H enc false s fun z => F z) A []
  have fx : ∀ F (j : Nat) e v, (tr F)[j]? = some e → (tr (update F (.inr e.1) v))[j]? = some e := fun F j e v h =>
    (tries_fix (by simp [half, dev]) (fun y h => by simp [half, dev, h]) A _ _ h).2
  calc _ ≤ ∑ j ∈ range q, 𝔼 F : X ⊕ Y → Fin n, ind ((tr F)[j]?.any fun e => e.2 = (F (.inr e.1) : Nat)) := by
        rw [← expect_sum_comm]
        refine expect_le_expect fun F _ => ?_
        cases h : GO o (half H enc false s fun z => F z) A none
        · exact sum_nonneg fun _ _ => ind_nn _
        obtain ⟨e, m, h⟩ := List.any_eq_true.1 h
        obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
        refine le_trans ?_ (single_le_sum (fun _ _ => ind_nn _) (mem_range.2
          ((List.getElem?_eq_some_iff.1 m).1.trans_le (tries_len A _ _ _ lim))))
        rw [show (tr F)[j]? = _ from m]; exact (congrArg ind h).ge
    _ ≤ ∑ _j ∈ range q, (1 / n : ℚ) := sum_le_sum fun j _ => by
        rw [swap (fun F => (tr F)[j]?.map fun e => .inr e.1) fun F x v h => by
          obtain ⟨e, q, rfl⟩ := Option.map_eq_some_iff.1 h; rw [fx F j e v q]; rfl]
        refine expect_le univ_nonempty fun F _ => ?_
        cases h : (tr F)[j]? with
        | none => simp [h, ind]
        | some e =>
          simp only [Option.map_some, fx F j e _ h, Option.any_some, update_self, ind, decide_eq_true_eq,
            expect_eq_sum_div_card, card_univ, Fintype.card_fin, sum_boole]
          refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun u hu v hv => Fin.ext ?_)) (by positivity)
          exact (mem_filter.1 hu).2.symm.trans (mem_filter.1 hv).2
    _ = _ := by simp [div_eq_mul_inv]
theorem bound {L q} (lim : A.Lim L (fun _ => []) q) (h1 : ∀ a i, advEuf H S G n enc a A i false ≤ ε1)
    (h1' : ∀ a i, advEuf H S G n enc a A i true ≤ ε1') (h2 : ∀ a, (∀ γ, adv1 H S G n enc a A γ ≤ ε2 ∧
      adv2 H S G n enc a A γ ≤ ε2) ∧ ∀ i, adv3 H S G n enc a A i ≤ ε2) :
    𝔼 sd : Fin U → Fin n, ind (forges H S G enc sd A [] [] []) ≤ U * (L * (ε1 + ε1' + 5 * ε2) + (2 * ε2 + q / n)) := by
  let g := fun a γ (o : Fin U → Fin n) => ind (goal H S G enc a o (real H enc (o a)) A γ)
  calc _ ≤ 𝔼 o, ∑ a, (∑ i ∈ range L, (g a (some (i, false)) o + g a (some (i, true)) o) + g a none o) := by
        refine expect_le_expect fun o _ => ?_
        have n1 : ∀ a, ∀ i ∈ range L, 0 ≤ g a (some (i, false)) o + g a (some (i, true)) o :=
          fun _ _ _ => add_nonneg (ind_nn _) (ind_nn _)
        have n2 := fun a (_ : a ∈ univ) => add_nonneg (sum_nonneg (n1 a)) (show 0 ≤ g a none o from ind_nn _)
        cases h : forges H S G enc o A [] [] []
        · exact sum_nonneg n2
        obtain ⟨a, -, h⟩ := split A _ _ _ _ _ lim (by simp) (fun _ => Nat.zero_le _) h
        refine le_trans ?_ (single_le_sum n2 (mem_univ a))
        rcases h with ⟨i, li, b, -, h⟩ | h
        · refine le_add_of_le_of_nonneg (le_trans ?_ (single_le_sum (n1 a) (mem_range.2 li))) (ind_nn _)
          have := (congrArg ind (h [] nofun)).ge
          cases b; exacts [le_add_of_le_of_nonneg this (ind_nn _), le_add_of_nonneg_of_le (ind_nn _) this]
        · obtain ⟨e, m, h⟩ := h [] (by simp)
          exact le_add_of_nonneg_of_le (sum_nonneg (n1 a)) (congrArg ind (List.any_eq_true.2 ⟨e, m, decide_eq_true h⟩)).ge
    _ ≤ ∑ _a : Fin U, (∑ _i ∈ range L, (ε1 + ε1' + 5 * ε2) + (2 * ε2 + q / n)) := by
        rw [expect_sum_comm]
        refine sum_le_sum fun a _ => ?_
        rw [expect_add_distrib, expect_sum_comm]
        refine add_le_add (sum_le_sum fun i _ => ?_) ?_
        · rw [expect_add_distrib, hops, hops]
          have := last_r (H := H) (S := S) (G := G) (n := n) (enc := enc) (a := a) (A := A) (i := i)
          have := last_a (H := H) (S := S) (G := G) (n := n) (enc := enc) (a := a) (A := A) (i := i)
          have := (h2 a).1 (some (i, false)); have := (h2 a).1 (some (i, true)); have := (h2 a).2 i
          have := h1 a i; have := h1' a i
          simp only [side, Option.any_some]; linarith
        · rw [hops]
          have := (h2 a).1 none
          exact add_le_add (by linarith) (expect_le univ_nonempty fun o _ => expect_le univ_nonempty fun s _ => last_tag lim _)
    _ = _ := by simp; ring
end PrunedLedger.M.ForgeryGame
