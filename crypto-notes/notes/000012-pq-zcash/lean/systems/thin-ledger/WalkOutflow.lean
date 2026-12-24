import SandwichKernel
set_option linter.deprecated false

namespace LedgerKernel
variable {S X : Type}
/-- outflow is at most the lower weight of the maximal walk -/
theorem out_le_walk {s0 : S} {v : View S X} {out s l} (i : Inv s0 v out) (p : Path v.nx s0 s l) (e : v.nx s = none) :
    out ≤ sm v.lo l := by
  obtain ⟨t, m, q, _, b⟩ := i
  rcases q.cmp p with ⟨r, _, rfl⟩ | ⟨r, q', rfl⟩
  · rw [sm_app]; omega
  · cases q' with
    | nil => simpa using b
    | cons e2 _ => rw [e] at e2; cases e2
/-- two walks from one start with undefined ends have the same end -/
theorem end_unique {nx : S → Option (S × X)} {a s t l m} (p : Path nx a s l) (q : Path nx a t m)
    (e : nx s = none) (f : nx t = none) : s = t := by
  rcases p.cmp q with ⟨r, w, _⟩ | ⟨r, w, _⟩
  · cases w with
    | nil => rfl
    | cons e2 _ => rw [e] at e2; cases e2
  · cases w with
    | nil => rfl
    | cons e2 _ => rw [f] at e2; cases e2

/-! Histories, with each step labelled by its kind, its path and the amount spent. -/
inductive Lab (X : Type) | idle | extend (l : List X) (o : Nat) | raise (l : List X) (x : X) (o : Nat)
def Lab.spent : Lab X → Nat | .idle => 0 | .extend _ o => o | .raise _ _ o => o
inductive Move (s0 : S) (v w : View S X) : Lab X → Prop
  | idle : Grow v w → Move s0 v w .idle
  | extend {s s' x l o} : Grow v w → Path v.nx s0 s l → v.nx s = none → w.nx s = some (s', x) → o ≤ w.lo x →
      sm w.up l + w.up x ≤ w.cr → Move s0 v w (.extend l o)
  | raise {s x l o} : Grow v w → Path v.nx s0 s l → x ∈ l → v.lo x + o ≤ w.lo x → sm w.up l ≤ w.cr → Move s0 v w (.raise l x o)
inductive History (s0 : S) : View S X → List (Lab X) → View S X → Prop
  | nil (v) : History s0 v [] v
  | cons {v u w a as} : Move s0 v u a → History s0 u as w → History s0 v (a :: as) w
theorem Move.grow {s0 : S} {v w : View S X} {a} (m : Move s0 v w a) : Grow v w := by cases m <;> assumption
theorem History.grow {s0 : S} {v w : View S X} {as} (h : History s0 v as w) : Grow v w := by
  induction h with
  | nil => exact ⟨fun _ _ e => e, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Nat.le_refl _⟩
  | cons m _ ih => have g := m.grow; exact ⟨fun s y e => ih.nx s y (g.nx s y e), fun x => Nat.le_trans (g.lo x) (ih.lo x),
      fun x => Nat.le_trans (ih.up x) (g.up x), Nat.le_trans g.cr ih.cr⟩
theorem History.inv {s0 : S} {v w : View S X} {as} (h : History s0 v as w) : ∀ out, Inv s0 v out → Inv s0 w (out + sm Lab.spent as) := by
  induction h with
  | nil => exact fun _ i => i
  | @cons v u w a as m _ ih =>
    intro out i
    have : Inv s0 u (out + a.spent) := by
      cases m with
      | idle g => exact inv_env g i
      | extend g p e e' ho hc => exact inv_ext g i p e e' ho hc
      | raise g p hx ho hc => obtain ⟨a, b, rfl⟩ := List.append_of_mem hx; exact inv_raise g i p ho hc
    simpa [sm, Nat.add_assoc] using ih _ this
/-- Theorem 1 -/
theorem kernel {s0 : S} {v w : View S X} {as} (h : History s0 v as w) (hw : ∀ x, w.lo x ≤ w.up x) :
    sm Lab.spent as ≤ w.cr ∧ ∀ s l, Path w.nx s0 s l → w.nx s = none → sm Lab.spent as ≤ sm w.lo l := by
  have i := h.inv 0 ⟨s0, [], .nil _, Nat.zero_le _, Nat.zero_le _⟩
  rw [Nat.zero_add] at i
  exact ⟨inv_solv hw i, fun _ _ p e => out_le_walk i p e⟩
theorem Path.end_eq {nx : S → Option (S × X)} {a b c l} (p : Path nx a b l) (q : Path nx a c l) : b = c := by
  induction p with
  | nil => cases q; rfl
  | cons e _ ih => cases q with | cons e' q => rw [e] at e'; cases e'; exact ih q
theorem History.split {s0 : S} {v w : View S X} {as bs} (h : History s0 v (as ++ bs) w) : ∃ u, History s0 v as u ∧ History s0 u bs w := by
  induction as generalizing v with
  | nil => exact ⟨v, .nil _, h⟩
  | cons a as ih => cases h with | cons m h => obtain ⟨u, p, q⟩ := ih h; exact ⟨u, .cons m p, q⟩
/-- Proposition 2, first part: after a view v, two Extend steps cannot both use paths of v -/
theorem one_extend {s0 : S} {v w : View S X} {as bs cs l m o o' s t} (p : Path v.nx s0 s l) (q : Path v.nx s0 t m) :
    ¬ History s0 v (as ++ .extend l o :: (bs ++ .extend m o' :: cs)) w := by
  intro h
  obtain ⟨u, h1, h2⟩ := h.split
  cases h2 with | cons m1 h3 =>
  obtain ⟨u', h4, h5⟩ := h3.split
  cases h5 with | cons m2 _ =>
  cases m1 with | extend g1 p1 e1 f1 =>
  cases m2 with | extend _ p2 e2 =>
  have a := (p.mono h1.grow.nx).end_eq p1
  have b := (((q.mono h1.grow.nx).mono g1.nx).mono h4.grow.nx).end_eq p2
  subst a b
  have none_back : ∀ {x y : View S X}, Grow x y → y.nx t = none → x.nx t = none := fun {x y} g e => by
    cases h : x.nx t with
    | none => rfl
    | some z => rw [g.nx _ _ h] at e; cases e
  have := end_unique p1 (q.mono h1.grow.nx) e1 (none_back g1 (none_back h4.grow e2))
  subst this
  rw [h4.grow.nx _ _ f1] at e2; cases e2
open Classical in
/-- the amount that a step spends by raising the link x -/
noncomputable def Lab.raised (x : X) : Lab X → Nat | .raise _ y o => if y = x then o else 0 | _ => 0
/-- Proposition 2, second part -/
theorem raises_le {s0 : S} {v w : View S X} {as} (h : History s0 v as w) (hw : ∀ x, w.lo x ≤ w.up x) (x : X) :
    v.lo x + sm (Lab.raised x) as ≤ v.up x := by
  have : v.lo x + sm (Lab.raised x) as ≤ w.lo x := by
    clear hw
    induction h with
    | nil => simp [sm]
    | cons m _ ih =>
      have := m.grow.lo x
      cases m <;> simp only [sm, Lab.raised]
      · omega
      · omega
      · split
        · next e => subst e; omega
        · omega
  have := hw x; have := h.grow.up x; omega

theorem tot_split (a) (P : List (Nat × Nat)) : tot P = val a P + tot (P.filter (·.1 ≠ a)) := by
  induction P with
  | nil => rfl
  | cons y P ih => by_cases e : y.1 = a <;> simp [tot, val, sm, e] at * <;> omega
theorem val_filter (a b) (P : List (Nat × Nat)) : val b (P.filter (·.1 ≠ a)) = if b = a then 0 else val b P := by
  induction P with
  | nil => simp [val, sm]
  | cons y P ih => by_cases e : y.1 = a <;> by_cases f : b = a <;> simp_all [val, sm] <;> omega
/-- the balances of distinct accounts add up to at most the total balance -/
theorem sum_balances (as : List Nat) (hn : as.Nodup) : ∀ P Q : List (Nat × Nat), (∀ a, val a P ≤ val a Q) →
    sm (fun a => val a Q - val a P) as ≤ tot Q - tot P := by
  induction as with
  | nil => intros; exact Nat.zero_le _
  | cons a as ih =>
    intro P Q h
    have h' : ∀ b, val b (P.filter (·.1 ≠ a)) ≤ val b (Q.filter (·.1 ≠ a)) := fun b => by
      rw [val_filter, val_filter]; split
      · exact Nat.le_refl _
      · exact h b
    have i := ih (List.nodup_cons.1 hn).2 _ _ h'
    have e : ∀ l : List Nat, a ∉ l → sm (fun b => val b (Q.filter (·.1 ≠ a)) - val b (P.filter (·.1 ≠ a))) l = sm (fun b => val b Q - val b P) l := by
      intro l; induction l with
      | nil => intro; rfl
      | cons b l ih => intro m; simp only [List.mem_cons, not_or] at m; simp only [sm]; rw [ih m.2, val_filter, val_filter, if_neg (Ne.symm m.1), if_neg (Ne.symm m.1)]
    rw [e _ (List.nodup_cons.1 hn).1] at i
    have := tot_le h'; have := tot_split a P; have := tot_split a Q; have := h a
    simp only [sm]; omega
end LedgerKernel
namespace ThinSettlement
open LedgerKernel
variable {K R : Type}
/-- opened balance: any C below the credits, less the lower weight of the maximal walk, is below credits less outflow -/
theorem opened {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) (a : Nat) {z l C}
    (q : Path (nx p a t.L) (g0 p a) z l) (e : nx p a t.L z = none) (c : C ≤ cr a t.log) :
    C - sm (lo p a t.L) l ≤ cr a t.log - val a t.outs := by
  have := out_le_walk (v := vw p a t.L t.log) ((reach i h).1.2.2 a).1 q e
  simp only [vw] at this; omega
theorem cr_sub {a} {u v : List (Nat × Nat × Nat)} (h : u.Sublist v) : cr a u ≤ cr a v := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [cr, val, List.map, sm] at *; omega
  | cons_cons _ _ ih => simp only [cr, val, List.map, sm] at *; omega
theorem sm_le_mem {α} {f g : α → Nat} (l : List α) (h : ∀ x ∈ l, f x ≤ g x) : sm f l ≤ sm g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => have := h x (by simp); have := ih fun y m => h y (by simp [m]); simp only [sm]; omega
/-- Theorem 2(c): distinct accounts open some of their credits and their walks; the balances shown fit in the pool -/
theorem no_sup {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) (as : List Nat) (hn : as.Nodup)
    (shown : Nat → List (Nat × Nat × Nat)) (walk : Nat → List Lk)
    (hs : ∀ a ∈ as, (shown a).Sublist t.log ∧ ∃ z, Path (nx p a t.L) (g0 p a) z (walk a) ∧ nx p a t.L z = none) :
    t.withdrawn + sm (fun a => cr a (shown a) - sm (lo p a t.L) (walk a)) as ≤ t.fund := by
  have a1 := sm_le_mem (f := fun a => cr a (shown a) - sm (lo p a t.L) (walk a)) (g := fun a => cr a t.log - val a t.outs) as
    fun a m => let ⟨u, _, q, e⟩ := hs a m; opened i h a q e (cr_sub u)
  have a2 := sum_balances as hn t.outs (List.map (fun y : Nat × Nat × Nat => y.2) t.log) (solvent i h)
  have a3 := (pool i h).2
  simp only [cr, tc] at *; omega
theorem Le.refl (L : Led K R) : Le L L := ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ => rfl⟩
theorem Le.trans {L M N : Led K R} (a : Le L M) (b : Le M N) : Le L N :=
  ⟨Nat.le_trans a.1 b.1, fun e k r h => b.2.1 e k r (a.2.1 e k r h),
    fun e k h => (b.2.2 e k (Nat.lt_of_lt_of_le h a.1)).trans (a.2.2 e k h)⟩
/-- τ comes after σ: entries grow, and notes and saved facts are only added -/
def Later (σ τ : Snap K R) : Prop := Le σ.L τ.L ∧ (∃ new, τ.log = new ++ σ.log) ∧ ∀ a w c, σ.facts a w c → τ.facts a w c
theorem step_later {p : Par K R} {s t} (m : Step p s t) : Later s.toSnap t.toSnap ∧ ∀ σ ∈ t.past, σ ∈ s.past ∨ σ = s.toSnap := by
  cases m with
  | grow h => exact ⟨⟨h, ⟨[], rfl⟩, fun _ _ _ h => h⟩, fun _ => .inl⟩
  | anchor => exact ⟨⟨.refl _, ⟨[], rfl⟩, fun _ _ _ h => h⟩, fun _ h => (List.mem_cons.1 h).symm⟩
  | save => exact ⟨⟨.refl _, ⟨[], rfl⟩, fun _ _ _ => .inl⟩, fun _ => .inl⟩
  | pay m => cases m <;> exact ⟨⟨by assumption, ⟨_, rfl⟩, fun _ _ _ h => h⟩, fun _ => .inl⟩
  | fund => exact ⟨⟨.refl _, ⟨_, rfl⟩, fun _ _ _ h => h⟩, fun _ => .inl⟩
/-- Lemma 4(a): at every step the view of an account grows, and so do the bounds on each child -/
theorem step_grows {p : Par K R} {s t} (m : Step p s t) (a) : Grow (vw p a s.L s.log) (vw p a t.L t.log) ∧
    ∀ y c, ch p a s.L y 0 c ≤ ch p a t.L y 0 c ∧ ch p a t.L y y.x c ≤ ch p a s.L y y.x c := by
  obtain ⟨h, ⟨new, e⟩, -⟩ := (step_later m).1
  exact ⟨⟨nx_mono h, lo_mono h, up_anti h, by simp only [vw]; rw [e, cr_app]; omega⟩, fun _ _ => ⟨chL_mono h, chU_anti h⟩⟩
theorem der_later {p : Par K R} {σ τ a w c} (h : Later σ τ) (d : Der p σ a w c) : Der p τ a w c := by
  induction d with
  | init => exact .init _ _
  | load f => exact .load (h.2.2 _ _ _ f)
  | keep _ e ih => exact .keep ih (nx_mono h.1 _ _ e)
  | new _ e ih => exact .new ih (nx_mono h.1 _ _ e)
  | settle _ k e ih => exact .settle ih k (st_mono h.1 _ _ _ _ e)
  | claim _ m q ih => obtain ⟨new, e⟩ := h.2.1; exact .claim ih (e ▸ List.mem_append_right _ m) q
  | mix _ _ i j => exact .mix i j
  | cat1 _ _ e i j => exact .cat1 i j e
  | cat2 _ _ e i j => exact .cat2 i j e
  | add _ _ e i j => exact .add i j e
/-- A fact derived at an anchor can be derived now, so a spend may rest on any anchor. -/
theorem anchor_der {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) {σ a w c} (m : σ ∈ t.past) (d : Der p σ a w c) :
    Der p t.toSnap a w c := by
  induction h with
  | refl => rw [i.2.2.2.2.2.2] at m; cases m
  | tail _ q ih => exact der_later (step_later q).1 (((step_later q).2 σ m).elim ih fun e => e ▸ d)
/-- Lemma 6, last part: a main spend is made at the end of a maximal path, whose upper weight its fact covers -/
theorem at_end {p : Par K R} {s t} (i : Init s) (h : Star (Step p) s t) {a e n D hold c}
    (d : Der p t.toSnap a ⟨g0 p a, ⟨e, n⟩, D, hold⟩ c) (now : ¬ e < t.L.now) (free : t.L.R e (p.key a e n) = none) :
    ∃ l, Path (nx p a t.L) (g0 p a) ⟨e, n⟩ l ∧ nx p a t.L ⟨e, n⟩ = none ∧ sm (up p a t.L) l ≤ D :=
  let ⟨l, q, b, _⟩ := (der_true ((reach i h).1.1 a) d).1
  ⟨l, q, by simp [nx, free, now], b⟩
#print axioms at_end
#print axioms step_grows
#print axioms anchor_der
#print axioms LedgerKernel.kernel
#print axioms LedgerKernel.one_extend
#print axioms LedgerKernel.raises_le
#print axioms no_sup
#print axioms LedgerKernel.end_unique
end ThinSettlement
