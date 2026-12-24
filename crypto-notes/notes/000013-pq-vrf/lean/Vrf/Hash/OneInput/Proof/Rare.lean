import Vrf.Hash.OneInput.Proof.Shown
/-! Given all that the ideal game shows, a point holds an unexposed value or a marked digest with chance at most δ. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function
open scoped ENNReal
variable {Msg X : Type} {s : Shape Msg} {e : s.Pt ↪ X} {n : ℕ} {salt : Fin n → Half}
  {l : History s e n} {w : Draw s X n} {k : Cell s n} {m : Msg}

def setVal (w : Draw s X n) (a : Cell s n × Part s) (y : Node) : Draw s X n := (w.1, w.2.1, update w.2.2.1 a y, w.2.2.2)
def Flat : Part s → Prop | .digest .. => False | _ => True
theorem set_ne {a : Cell s n × Part s} {y p} (h : (k, p) ≠ a) : (setVal w a y).val k p = w.val k p := update_of_ne h ..
theorem set_choice {a : Cell s n × Part s} (h : Flat a.2) (y) : (setVal w a y).choice = w.choice := by
  funext k m; exact congrArg (chooseI s · m) (funext fun t => set_ne fun u => by subst u; exact h)
theorem set_agree {a : Cell s n × Part s} (h : Flat a.2) (u : ¬ Known l w a.1 a.2) (y) : Agree l (setVal w a y) w := by
  refine ⟨rfl, fun _ _ => rfl, fun k p b => ?_, fun _ _ _ _ => rfl⟩
  have v : (setVal w a y).val k p = w.val k p := set_ne fun c => by subst c; exact u b
  cases p <;> try exact v
  rename_i m t
  have : (setVal w a y).Marked k l m t ↔ w.Marked k l m t := by simp only [Draw.Marked, v, set_choice h]
  simp only [look, Draw.seen, v, this]; rfl
/-- The first 16 bytes. -/
abbrev pad (a : Half) : Node := Fin.append a (0 : Half)
theorem cut_pad (y : Node) (a : Half) : cut 16 (y + pad a) = cut 16 y + a := funext fun i => congrArg (y _ + ·) (Fin.append_left a 0 i)
theorem pad_add (a b : Half) : pad a + pad b = pad (a + b) := funext fun i => by
  refine Fin.addCases (m := 16) (n := 16) (fun i => ?_) (fun i => ?_) i <;>
    simp only [pad, Pi.add_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, add_zero]
theorem pad_zero : pad 0 = 0 := funext fun i => by refine Fin.addCases (m := 16) (n := 16) (fun i => ?_) (fun i => ?_) i <;>
    simp only [pad, Pi.add_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, add_zero]
/-- A digest and its shift, redrawn so that the shown value stays. The part is z if the digest starts with z. -/
def markLens (z : Half) : Lens (Node × {a : Half // a ≠ 0}) Half where
  get u := if cut 16 u.1 = z then z else z + u.2.1
  put u x := if h : cut 16 u.1 = z then (if h' : x = z then u else (u.1 + pad u.2.1, ⟨x - z, sub_ne_zero.2 h'⟩))
    else if h' : x = z then (u.1 + pad (z - cut 16 u.1), ⟨cut 16 u.1 - z, sub_ne_zero.2 h⟩) else (u.1, ⟨x - z, sub_ne_zero.2 h'⟩)
  get_put u x := by have := u.2.2; split <;> split <;> simp_all [cut_pad]
  back u x := by
    have := u.2.2
    by_cases h : cut 16 u.1 = z <;> by_cases h' : x = z <;> simp [h, h', this, cut_pad, add_assoc, pad_add, pad_zero]
theorem mark_shown (z : Half) (u : Node × {a : Half // a ≠ 0}) (x) : let u' := (markLens z).put u x
    (if cut 16 u'.1 = z then u'.1 + pad u'.2.1 else u'.1) = (if cut 16 u.1 = z then u.1 + pad u.2.1 else u.1) ∧ (cut 16 u'.1 = z → x = z) := by
  have := u.2.2
  by_cases h : cut 16 u.1 = z <;> by_cases h' : x = z <;> simp [markLens, h, h', this, cut_pad, add_assoc, pad_add, pad_zero]

variable [Fintype X] [Fintype Msg] {χ : PMF (Fin n → Half)} {corrupt : Bool} {L : (system s e χ corrupt).Log} (ω₀ : Full s X n)
local notation "F" => fun ω => view e χ corrupt L ω = view e χ corrupt L ω₀
local notation "l" => (System.acts L : History s e n)
omit [Fintype X] [Fintype Msg] in
theorem keep_view {ω ω' : Full s X n} (f : view e χ corrupt L ω = view e χ corrupt L ω₀) (a : Agree l ω'.1 ω.1)
    (b : ∀ a, ¬ System.Fresh L a → ω'.2 a = ω.2 a) : view e χ corrupt L ω' = view e χ corrupt L ω₀ := (view_iff.2 ⟨a, b⟩).trans f
theorem rare_val {μ} (κ : (Cell s n → Msg → Option (ℕ × s.Digits)) → Cell s n × Part s) (flat : ∀ c, Flat (κ c).2)
    (T : Cell s n × Part s → Node → Prop) (hT : ∀ a, a ∈ Set.range κ → mean (unif Node) (fun y => ind (T a y)) ≤ μ) :
    Seldom F (fun ω => ¬ Known l ω.1 (κ ω.1.choice).1 (κ ω.1.choice).2 ∧ T (κ ω.1.choice) (ω.1.2.2.1 (κ ω.1.choice))) μ := by
  let G : Lens (Full s X n) Node := ⟨fun ω => ω.1.2.2.1 (κ ω.1.choice), fun ω y => (setVal ω.1 (κ ω.1.choice) y, ω.2),
    fun ω y => by simp only [set_choice (flat _)]; exact update_self .., fun ω y => by
      simp only [set_choice (flat _)]; simp [setVal]⟩
  refine .within (G.rare_of (fun ω y h => ?_) (fun ω => T (κ ω.1.choice)) (fun ω y _ h => ?_) fun ω _ => hT _ ⟨_, rfl⟩)
  · have a := set_agree (flat _) h.2 y
    exact ⟨keep_view ω₀ h.1 a fun _ _ => rfl, by simp only [G, set_choice (flat _)]; exact fun b => h.2 (a.known.1 b)⟩
  · have := G.get_put ω y
    simp only [G, set_choice (flat _)] at h this; rwa [this] at h
theorem rare_at (k : Cell s n) (p : Part s) (flat : Flat p) (y : Node) :
    Seldom F (fun ω => ¬ Known l ω.1 k p ∧ ω.1.val k p = y) (.ofReal (1 / 2 ^ 256)) :=
  rare_val ω₀ (fun _ => (k, p)) (fun _ => flat) (fun _ v => v = y) fun _ _ => ((mean_point y).trans inv_node).le
theorem rare_seed (u : Fin n) (y : Node) : Seldom F (fun ω => ¬ Corrupt l u ∧ ω.1.2.1 u = y) (.ofReal (1 / 2 ^ 256)) := by
  let G : Lens (Full s X n) Node := ⟨fun ω => ω.1.2.1 u, fun ω y => ((ω.1.1, update ω.1.2.1 u y, ω.1.2.2), ω.2), by simp, by simp⟩
  refine .within (G.rare_of (fun ω y h => ⟨keep_view ω₀ h.1 ⟨rfl, fun u' a => update_of_ne (fun b : u' = u => h.2 (b ▸ a)) _ _, fun k p _ => ?_,
    fun _ _ _ _ => rfl⟩ fun _ _ => rfl, h.2⟩) (fun _ v => v = y) (fun ω y _ h => by simpa [G] using h)
    fun _ _ => ((mean_point y).trans inv_node).le)
  cases p <;> rfl
theorem rare_out (a : Entry s n) (y : Node) : Seldom F (fun ω => System.Fresh L a ∧ ω.2 a = y) (.ofReal (1 / 2 ^ 256)) := by
  let G : Lens (Full s X n) Node := ⟨fun ω => ω.2 a, fun ω y => (ω.1, update ω.2 a y), by simp, by simp⟩
  exact .within (G.rare_of (fun ω y h => ⟨keep_view ω₀ h.1 ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    fun b c => update_of_ne (fun d : b = a => c (d ▸ h.2)) _ _, h.2⟩) (fun _ v => v = y) (fun ω y _ h => by simpa [G] using h)
    fun _ _ => ((mean_point y).trans inv_node).le)
theorem rare_rand (ok : s.Ok) (t : Fin s.tries) (k : Cell s n) (r) :
    Seldom F (fun ω => ¬ Known l ω.1 k .rand ∧ ω.1.r k = r) (.ofReal (1 / 2 ^ 128)) := by
  refine rare_val ω₀ (fun _ => (k, .rand)) (fun _ => trivial) (fun _ v => cut s.n v s.short = r) fun _ _ => ?_
  have : 16 ≤ s.n := ok.kind.elim And.left fun d => by have := t.2; have := d.1; omega
  rw [mean_cut s.short fun z => ind (z = r), mean_point, ← inv_half, card_str, card_str]
  exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) this)
theorem rare_mark (ok : s.Ok) (r₀ : Right l ω₀.1) (k : Cell s n) (m) (t : Fin s.tries) :
    Seldom F (fun ω => ω.1.Marked k l m t) (.ofReal (1 / 2 ^ 128)) := by
  by_cases h : ¬ Void l k ∧ ∃ m₀ ≠ m, Proved l k m₀
  swap; · exact .never fun ω _ ⟨a, m₀, b, c, _⟩ => h ⟨a, m₀, b, c⟩
  obtain ⟨v, m₀, ne, p⟩ := h
  by_cases a : Asked l k m
  · exact .never fun ω f => unmarked ok ((view_iff.1 f).1.right r₀) (List.Subset.refl _) v a t
  obtain ⟨z₀, hz⟩ := r₀.some p
  have inj : Injective s.read := ok.kind.elim (·.2.1) fun d => by have := t.2; have := d.1; omega
  by_cases d : ∃ z, s.read z = z₀.2
  swap
  · refine .never fun ω f ⟨_, m₁, _, p₁, z, c, g⟩ => d ⟨_, g.trans ?_⟩
    rw [p₁.one p v, (view_iff.1 f).1.choice (.inl p.asked), hz] at c; cases c; rfl
  obtain ⟨z, d⟩ := d
  have mk (u : Draw s X n) (c : u.choice k m₀ = some z₀) : u.Marked k l m t ↔ cut 16 (u.val k (.digest m t)) = z :=
    ⟨fun ⟨_, m₁, _, p₁, z, c', g⟩ => inj (by rw [p₁.one p v, c] at c'; cases c'; rw [g, d]), fun g => ⟨v, m₀, ne, p, z₀, c, by rw [g, d]⟩⟩
  let part (ω : Full s X n) := (ω.1.val k (.digest m t), ω.1.2.2.2 (k, m, t))
  let put (ω : Full s X n) (u : Node × {a : Half // a ≠ 0}) : Full s X n :=
    ((ω.1.1, ω.1.2.1, (setVal ω.1 (k, .digest m t) u.1).2.2.1, update ω.1.2.2.2 (k, m, t) u.2), ω.2)
  have pp (ω u) : part (put ω u) = u := by simp [part, put, Draw.val, setVal]
  let G : Lens (Full s X n) Half := ⟨fun ω => (markLens z).get (part ω), fun ω x => put ω ((markLens z).put (part ω) x),
    fun ω x => by rw [pp, Lens.get_put], fun ω x => by rw [pp, Lens.back]; simp [part, put, Draw.val, setVal]⟩
  have val (ω u k' p') (h : (k', p') ≠ (k, .digest m t)) : (put ω u).1.val k' p' = ω.1.val k' p' := set_ne (w := ω.1) h
  have ch (ω u k' m') (h : Asked l k' m') : (put ω u).1.choice k' m' = ω.1.choice k' m' :=
    congrArg (chooseI s · m') (funext fun t' => val _ _ _ _ fun c => by cases c; exact a h)
  have c₀ (ω) (f : view e χ corrupt L ω = view e χ corrupt L ω₀) : ω.1.choice k m₀ = some z₀ :=
    ((view_iff.1 f).1.choice (.inl p.asked)).trans hz
  refine G.rare_of (fun ω x f => keep_view ω₀ f ⟨rfl, fun _ _ => rfl, fun k' p' b => ?_, fun k' m' t' b => ?_⟩ fun _ _ => rfl)
    (fun _ x => x = z) (fun ω x f h => ?_) fun _ _ => ((mean_point z).trans inv_half).le
  · by_cases c : (k', p') = (k, .digest m t)
    · cases c
      have := (mark_shown z (part ω) x).1
      rw [← pp ω ((markLens z).put (part ω) x)] at this
      simpa only [look, if_neg a, Draw.seen, mk ω.1 (c₀ ω f), mk (G.put ω x).1 ((ch _ _ _ _ p.asked).trans (c₀ ω f))] using this
    · have u : (G.put ω x).1.val k' p' = ω.1.val k' p' := val _ _ _ _ c
      cases p' <;> try exact u
      rename_i m' t'
      have : (G.put ω x).1.Marked k' l m' t' ↔ ω.1.Marked k' l m' t' := and_congr_right fun _ => exists_congr fun m₁ =>
        and_congr_right fun _ => and_congr_right fun b => by rw [u, show (G.put ω x).1.choice k' m₁ = _ from ch _ _ _ _ b.asked]
      simp only [look, Draw.seen, u, this]
      rw [show (G.put ω x).1.2.2.2 (k', m', t') = ω.1.2.2.2 (k', m', t') from update_of_ne (fun g => by cases g; exact c rfl) _ _]
  · exact update_of_ne (fun g : (k', m', t') = (k, m, t) => by cases g; exact v b) _ _
  · refine (mark_shown z (part ω) x).2 ?_
    rw [← pp ω ((markLens z).put (part ω) x)]
    exact (mk _ ((ch _ _ _ _ p.asked).trans (c₀ ω f))).1 h
omit [Fintype X] [Fintype Msg] in
theorem differ {l₀ : History s e n} {ω : Full s X n} {x} (h : whole e salt ω x ≠ ideal e salt l₀ ω x) :
    (∃ a, ¬ Opens l₀ a ∧ e (tipOf e salt ω.1 a) = x) ∨ ∃ a : Cell s n × Part s, e (ω.1.point e salt a.1 a.2) = x ∧
      (¬ ω.1.Shown a.1 l₀ a.2 ∨ ∃ m t, a.2 = .digest m t ∧ ω.1.Marked a.1 l₀ m t) := by
  by_contra c
  simp only [not_or, not_exists, not_and] at c
  refine h (pickOr_congr (fun a => ⟨fun b => ⟨by_contra fun o => c.1 a o b, b⟩, And.right⟩) (fun _ _ => rfl)
    (pickOr_congr (fun a => ⟨fun b => ⟨not_not.1 (c.2 a b).1, b⟩, And.right⟩) (fun ⟨k, p⟩ b => ?_) rfl))
  cases p <;> try rfl
  exact (seen_unmarked ((c.2 _ b).2 _ _ rfl)).symm
/-- The share of a marked digest. -/
def mark (s : Shape Msg) : ℝ := if s.tries = 0 then 0 else 1 / 2 ^ 128
theorem rare_tip (ok : s.Ok) (ct : s.counter) (r₀ : Right l ω₀.1) (a : Entry s n) (p : s.Pt) :
    Seldom F (fun ω => ¬ Opens l a ∧ tipOf e salt ω.1 a = p) (.ofReal (mark s) + .ofReal (1 / 2 ^ 256)) := by
  by_cases g : ∃ pk c t r y m, p = .output pk c t r y m
  swap; · exact .never fun ω _ h => g ⟨_, _, _, _, _, _, h.2.symm⟩
  obtain ⟨pk, c, t, r, y, m, rfl⟩ := g
  let dg (ch : Cell s n → Msg → Option (ℕ × s.Digits)) := ((ch a.cell a.2.2).getD (s.tries, 0)).2
  let hid (ch : Cell s n → Msg → Option (ℕ × s.Digits)) (i) := ¬ (Void l a.cell ∨ ∃ m, Proved l a.cell m ∧ ∃ z ∈ ch a.cell m, z.2 i ≤ dg ch i)
  let ι (ch) : Fin s.v := if h : ∃ i, hid ch i then h.choose else ⟨0, ok.some⟩
  have one : Seldom F (fun ω => ∃ t' : Fin s.tries, ix t' = t ∧ ω.1.Marked a.cell l a.2.2 t') (.ofReal (mark s)) :=
    .one (fun t' => (rare_mark ω₀ ok r₀ _ _ t').mono (fun _ _ => And.right) (by rw [mark, if_neg (by have := t'.2; omega)]))
      fun _ _ _ _ _ _ u v => ok.counter (u.1.trans v.1.symm)
  have two := rare_val (L := L) ω₀ (fun ch => (a.cell, .chain (ι ch) (dg ch (ι ch)))) (fun _ => trivial)
    (fun b v => ∃ i j, b.2 = .chain i j ∧ v = y i) (μ := .ofReal (1 / 2 ^ 256)) (by
      rintro _ ⟨ch, rfl⟩
      exact (mean_mono _ fun v _ => ind_mono fun ⟨_, _, b, c⟩ => by cases b; exact c).trans ((mean_point _).trans inv_node).le)
  refine (one.or two).mono (fun ω f ⟨o, h⟩ => ?_) le_rfl
  simp only [Draw.tip, ct, if_true, Point.output.injEq] at h
  have r := (view_iff.1 f).1.right r₀
  rw [Opens, not_or] at o
  by_cases u : ∃ i, hid ω.1.choice i
  · exact .inr ⟨by simp only [ι, dif_pos u]; exact u.choose_spec, _, _, rfl, congrFun h.2.2.2.2.1 _⟩
  left
  replace u (i) := (not_not.1 (not_exists.1 u i)).resolve_left o.2
  obtain ⟨m₀, p₀, z₀, hz, -⟩ := u ⟨0, ok.some⟩
  have le (i) : z₀.2 i ≤ dg ω.1.choice i := by
    obtain ⟨m₁, p₁, z, c, d⟩ := u i
    rw [p₁.one p₀ o.2, Option.mem_def, hz] at c; cases c; exact d
  have ne : m₀ ≠ a.2.2 := fun c => o.1 (c ▸ p₀)
  have v₀ : ∑ i, (z₀.2 i : ℕ) = s.sum := choose_valid ok hz
  cases hc : ω.1.choice a.cell a.2.2 with
  | none =>
    have := digits_eq le (by simp [dg, hc])
    have := ok.positive
    simp_all [dg]
  | some z =>
    simp only [dg, hc, Option.getD_some] at le h
    have := digits_eq le ((choose_valid ok hc).trans v₀.symm).le
    rcases choose_some hc with ⟨t', b, -⟩ | ⟨-, b⟩
    · exact ⟨t', by rw [← h.2.2.1, b], o.2, m₀, ne, p₀, z₀, hz, by rw [this, b]⟩
    · rcases ok.kind with d | d
      · simp [d.2.2] at b
      · rcases choose_some hz with ⟨t', -⟩ | ⟨-, b'⟩
        · have := t'.2; have := d.1; omega
        · exact absurd (d.2.1 (by rw [b, b', this])) ne
set_option maxHeartbeats 800000 in
theorem rare_hit (ok : s.Ok) (ct : s.counter) (hs : Injective salt) (r₀ : Right l ω₀.1) (x : X) :
    Seldom F (fun ω => whole e salt ω x ≠ ideal e salt l ω x) (.ofReal (δ s n)) := by
  have m0 : 0 ≤ mark s := by unfold mark; split <;> positivity
  have b₁ : .ofReal (mark s) + .ofReal (1 / 2 ^ 256) ≤ ENNReal.ofReal (δ s n) := by
    rw [← ENNReal.ofReal_add m0 (by positivity)]; exact ENNReal.ofReal_le_ofReal (le_max_left ..)
  have b₂ : ENNReal.ofReal (1 / 2 ^ 256) ≤ .ofReal (δ s n) := le_add_self.trans b₁
  have b₃ (ι : Type) [Fintype ι] (h : Fintype.card ι ≤ n * 2 ^ s.h) :
      (Finset.univ : Finset ι).card * ENNReal.ofReal (1 / 2 ^ 256) ≤ .ofReal (δ s n) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_max_of_le_right ?_)
    rw [mul_one_div]; gcongr; exact_mod_cast h
  by_cases g : ∃ p, e p = x
  swap; · exact .never fun ω _ h => (differ h).elim (fun ⟨_, _, a⟩ => g ⟨_, a⟩) fun ⟨_, a, _⟩ => g ⟨_, a⟩
  obtain ⟨p, rfl⟩ := g
  have plain {E : Full s X n → Prop} {μ} (h : Seldom F E μ) (b : μ ≤ .ofReal (δ s n)) (np : ∀ pk c t r y m, p ≠ .output pk c t r y m)
      (i : ∀ ω k q, ω.1.point e salt k q = p → (¬ ω.1.Shown k l q ∨ ∃ m t, q = .digest m t ∧ ω.1.Marked k l m t) → E ω) :
      Seldom F (fun ω => whole e salt ω (e p) ≠ ideal e salt l ω (e p)) (.ofReal (δ s n)) :=
    h.mono (fun ω _ u => (differ u).elim (fun ⟨_, _, a⟩ => absurd (e.injective a).symm (np _ _ _ _ _ _))
      fun ⟨a, c, d⟩ => i ω a.1 a.2 (e.injective c) d) b
  have seeds (y) := Seldom.union (Finset.univ : Finset (Cell s n)) fun k _ => rare_at (L := L) ω₀ k .seed trivial y
  cases p with
  | output pk c t r y m =>
    refine (Seldom.one (fun a => rare_tip (salt := salt) ω₀ ok ct r₀ a (.output pk c t r y m)) fun _ _ _ _ _ _ u v =>
      tip_inj ok hs (u.2.trans v.2.symm)).mono (fun ω _ u => ?_) b₁
    exact (differ u).elim (fun ⟨a, b, c⟩ => ⟨a, b, e.injective c⟩) fun ⟨_, c, _⟩ => absurd (e.injective c) point_ne_output
  | parent => exact plain (.never (E := fun _ => False) fun _ _ => id) le_rfl (by intros; nofun) fun _ _ _ a _ => point_ne_parent a
  | slot y c =>
    refine plain (Seldom.union Finset.univ fun u _ => rare_seed ω₀ u y) (b₃ _ (by simp [Nat.le_mul_of_pos_right])) (by intros; nofun) ?_
    rintro ω k (_ | _ | ⟨i, j⟩ | _ | _) a b <;> (try cases j using Fin.cases) <;> cases a
    exact ⟨k.1, Finset.mem_univ _, b.resolve_right (by simp), rfl⟩
  | rand y =>
    refine plain (seeds y) (b₃ _ (by simp)) (by intros; nofun) ?_
    rintro ω k (_ | _ | ⟨i, j⟩ | _ | _) a b <;> (try cases j using Fin.cases) <;> cases a
    exact ⟨k, Finset.mem_univ _, b.resolve_right (by simp), rfl⟩
  | start y i =>
    refine plain (seeds y) (b₃ _ (by simp)) (by intros; nofun) ?_
    rintro ω k (_ | _ | ⟨i, j⟩ | _ | _) a b <;> (try cases j using Fin.cases) <;> cases a
    exact ⟨k, Finset.mem_univ _, fun c => b.resolve_right (by simp) (.inl c), rfl⟩
  | step t c j y =>
    refine plain (Seldom.one (E := fun (a : Cell s n × Fin s.v × Fin s.top) ω => (salt a.1.1 = t ∧ ix (32 * a.1.2 + a.2.1) = c ∧ .ofNat _ a.2.2 = j) ∧
      ¬ Known l ω.1 a.1 (.chain a.2.1 a.2.2.castSucc) ∧ ω.1.val a.1 (.chain a.2.1 a.2.2.castSucc) = y)
      (fun a => (rare_at ω₀ a.1 (.chain a.2.1 a.2.2.castSucc) trivial y).mono (fun _ _ => And.right) le_rfl) fun _ _ _ _ _ _ u v => ?_) b₂ (by intros; nofun) ?_
    · obtain ⟨a, b, c⟩ := step_inj ok hs (u.1.1.trans v.1.1.symm) (u.1.2.1.trans v.1.2.1.symm) (u.1.2.2.trans v.1.2.2.symm)
      exact Prod.ext a (Prod.ext b c)
    · rintro ω k (_ | _ | ⟨i, j⟩ | _ | _) a b <;> (try cases j using Fin.cases) <;> cases a
      refine ⟨(k, i, _), ⟨rfl, rfl, rfl⟩, fun c => b.resolve_right (by simp) (.inr ⟨Fin.succ_ne_zero _, ?_⟩), rfl⟩
      exact c.imp_right fun ⟨m, x, z, u, v⟩ => ⟨m, x, z, u, Fin.le_castSucc_iff.1 v⟩
  | leaf t c r y =>
    refine plain (Seldom.one (E := fun (k : Cell s n) ω => (salt k.1 = t ∧ ix k.2 = c) ∧
      ¬ Known l ω.1 k (.chain ⟨0, ok.some⟩ (.last _)) ∧ ω.1.val k (.chain ⟨0, ok.some⟩ (.last _)) = y ⟨0, ok.some⟩)
      (fun a => (rare_at ω₀ a (.chain ⟨0, ok.some⟩ (.last _)) trivial (y ⟨0, ok.some⟩)).mono (fun _ _ => And.right) le_rfl) fun _ _ _ _ _ _ u v =>
        cell_salt ok hs (u.1.1.trans v.1.1.symm) (u.1.2.trans v.1.2.symm)) b₂ (by intros; nofun) ?_
    rintro ω k (_ | _ | ⟨i, j⟩ | _ | _) a b <;> (try cases j using Fin.cases) <;> cases a
    exact ⟨k, ⟨rfl, rfl⟩, fun c => b.resolve_right (by simp) (c.imp_right fun ⟨m, x, _⟩ => ⟨m, x⟩), rfl⟩
  | digest pk c r m t =>
    refine plain (Seldom.one (E := fun (a : Cell s n × Fin s.tries) ω => (salt a.1.1 = pk.salt ∧ ix a.1.2 = c ∧ ix a.2 = t) ∧
      (¬ Known l ω.1 a.1 .rand ∧ ω.1.r a.1 = r ∨ ω.1.Marked a.1 l m a.2)) (μ := .ofReal (δ s n)) (fun a => ?_) fun _ _ _ _ _ _ u v =>
        Prod.ext (cell_salt ok hs (u.1.1.trans v.1.1.symm) (u.1.2.1.trans v.1.2.1.symm)) (ok.counter (u.1.2.2.trans v.1.2.2.symm)))
      le_rfl (by intros; nofun) ?_
    · have b : ENNReal.ofReal (1 / 2 ^ 128) ≤ .ofReal (δ s n) :=
        le_trans (by rw [mark, if_neg (by have := a.2.2; omega)]; exact le_self_add) b₁
      by_cases c : Void l a.1 ∨ ∃ m, Proved l a.1 m
      · exact (rare_mark ω₀ ok r₀ a.1 m a.2).mono (fun _ _ u => u.2.resolve_left fun v => v.1 c) b
      · exact (rare_rand ω₀ ok a.2 a.1 r).mono (fun _ _ u => u.2.resolve_right fun ⟨_, m₀, _, v, _⟩ => c (.inr ⟨m₀, v⟩)) b
    · rintro ω k (_ | _ | ⟨i, j⟩ | _ | ⟨m', t'⟩) a b <;> (try cases j using Fin.cases) <;> cases a
      exact ⟨(k, t'), ⟨(pk_salt _).symm, rfl, rfl⟩, b.imp (⟨·, rfl⟩) fun ⟨_, _, u, v⟩ => by cases u; exact v⟩
end Vrf.Hash.OneInput
