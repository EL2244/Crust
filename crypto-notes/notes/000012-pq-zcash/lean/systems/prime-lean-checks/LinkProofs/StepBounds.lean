import LinkTest.OuterLevels
import LinkTest.PortTest
/-! The counts on which the mechanical check recurses are enough. -/
namespace PrimeDesign.CircuitLink.StepBounds

/-- n groups of eight hold 8 n items. -/
theorem eights_count {α} : ∀ n m (l : List α), l.length ≤ 8 * n → l.length ≤ 8 * m → eights n l = eights m l
  | 0, 0, _, _, _ | 0, _ + 1, [], _, _ | _ + 1, 0, [], _, _ | _ + 1, _ + 1, [], _, _ => rfl
  | n + 1, m + 1, a :: l, x, y => by
    rw [eights, eights, eights_count n m _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)] <;> nofun

theorem pass_le (one x) : (pass one x).2.length ≤ x.2.length := by
  suffices ∀ (f : Sb × List KR → KR → Sb × List KR) (l : List KR) s, (∀ s r, (f s r).2.length ≤ s.2.length + 1) → (l.foldl f s).2.length ≤ s.2.length + l.length by
    unfold pass; refine Nat.le_trans (this _ _ _ fun (m, l) r => ?_) (by simp)
    dsimp only; split <;> simp
  intro f l; induction l with
  | nil => exact fun _ _ => Nat.le_refl _
  | cons r l ih => intro s h; have := ih (f s r) h; have := h s r; simp only [List.foldl_cons, List.length_cons]; omega
/-- Each pass but the last removes a row, so as many passes as rows are enough. -/
theorem passes_count (one) : ∀ n m (x : Sb × List KR), x.2.length ≤ n → x.2.length ≤ m → passes one n x = passes one m x
  | 0, 0, _, _, _ | 0, _ + 1, (_, []), _, _ | _ + 1, 0, (_, []), _, _ => rfl
  | n + 1, m + 1, x, a, b => by
    have := pass_le one x
    simp only [passes]; split; rfl
    exact passes_count one n m _ (by omega) (by omega)

/-- The columns fall, from below k. -/
def Below : Nat → Form → Prop
  | _, [] => True
  | k, x :: r => x.1 < k ∧ Below x.1 r
/-- A column is replaced by lower columns only. -/
def Lower (m : Sb) : Prop := ∀ i f, m.getD i none = some f → Below i f
theorem Below.mono {k j} : ∀ {f}, Below k f → k ≤ j → Below j f
  | [], _, _ => trivial
  | _ :: _, h, l => ⟨Nat.lt_of_lt_of_le h.1 l, h.2⟩
theorem Below.lt : ∀ {k f}, Below k f → ∀ x ∈ f, x.1 < k
  | _, _ :: _, h, _, .head _ => h.1
  | _, _ :: _, h, x, .tail _ m => Nat.lt_trans (h.2.lt x m) h.1
theorem Below.ins {x : Nat × K} : ∀ {k f}, x.1 < k → Below k f → Below k (ins x f)
  | _, [], l, _ => by unfold CircuitLink.ins; split; trivial; exact ⟨l, trivial⟩
  | _, u :: r, l, h => by
    unfold CircuitLink.ins; split
    · split; exact h.2.mono (Nat.le_of_lt h.1); exact h
    · split
      · split; exact h; exact ⟨l, ‹_›, h.2⟩
      · exact ⟨h.1, .ins (by omega) h.2⟩
theorem Below.add {k g} (h : Below k g) : ∀ {f : Form}, (∀ x ∈ f, x.1 < k) → Below k (add f g)
  | [], _ => h
  | x :: _, l => .ins (l x (.head _)) (h.add fun y m => l y (.tail _ m))
theorem Below.scl {c k f} (h : Below k f) : Below k (scl c f) := by
  unfold CircuitLink.scl; split; exact h
  induction f generalizing k with
  | nil => trivial
  | cons x r ih => exact ⟨h.1, ih h.2⟩
theorem sorted (f : Form) : Below (((add f []).headD (0, 0)).1 + 1) (add f []) := by
  have ⟨k, h⟩ : ∃ k, ∀ x ∈ f, x.1 < k := by
    induction f with
    | nil => exact ⟨0, nofun⟩
    | cons x r ih => obtain ⟨k, h⟩ := ih; exact ⟨k + x.1 + 1, List.forall_mem_cons.2 ⟨by omega, fun y m => by have := h y m; omega⟩⟩
  have := Below.add (g := []) trivial h
  generalize add f [] = g at this
  cases g with
  | nil => trivial
  | cons x r => exact ⟨Nat.lt_succ_self _, this.2⟩
variable {m : Sb} (t : Lower m)
include t
theorem Lower.nrm : ∀ n {k f}, Below k f → Below k (nrm m n f)
  | 0, _, _, h => by simpa only [CircuitLink.nrm] using h
  | _ + 1, _, [], _ => trivial
  | n + 1, _, x :: r, h => by
    simp only [CircuitLink.nrm]; split
    · next e => exact (Lower.nrm n (h.2.add (t _ _ e).scl.lt)).mono (Nat.le_of_lt h.1)
    · exact ⟨h.1, Lower.nrm n h.2⟩
/-- Each step lowers the first column, so k steps are enough for columns below k. -/
theorem nrm_steps : ∀ n j {k f}, Below k f → k ≤ n → k ≤ j → nrm m n f = nrm m j f
  | n, j, _, [], _, _, _ => by cases n <;> cases j <;> rfl
  | 0, _, _, _ :: _, h, _, _ | _, 0, _, _ :: _, h, _, _ => by have := h.1; omega
  | n + 1, j + 1, _, x :: r, h, a, b => by
    have := h.1
    simp only [nrm]; split
    · next e => exact nrm_steps n j (h.2.add (t _ _ e).scl.lt) (by omega) (by omega)
    · rw [nrm_steps n j h.2 (by omega) (by omega)]
/-- The normal form is the same at any larger count. -/
theorem nrm_count (f) {n} (l : ((add f []).headD (0, 0)).1 < n) : nrm m n (add f []) = N m f := nrm_steps t _ _ (sorted f) l (Nat.le_refl _)
theorem Lower.put {k f} (h : Below k f) : Lower (put m f) := by
  cases f with
  | nil => exact t
  | cons x r =>
    have : ∀ v, Lower (m.setIfInBounds x.1 (some (CircuitLink.scl v r))) := fun v i g e => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at e
      split at e
      · next u => split at e <;> cases e; exact u ▸ h.2.scl
      · exact t i g (by rwa [Array.getD_eq_getD_getElem?])
    exact iteInduction (motive := Lower) (fun _ => this _) fun _ => t
omit t
/-- The tables inside a pass are those of passes over fewer rows. -/
theorem Lower.pass {one} {x : Sb × List KR} (h : Lower x.1) : Lower (pass one x).1 := List.foldlRecOn (motive := fun x : Sb × List KR => Lower x.1) _ _ h fun (m, l) hb r _ => by
  dsimp only; split; exact Lower.put hb (Lower.nrm hb _ (sorted _)); exact hb
theorem Lower.passes {one} : ∀ n {x : Sb × List KR}, Lower x.1 → Lower (passes one n x).1
  | 0, _, h => h
  | n + 1, _, h => by simp only [CircuitLink.passes]; split; exact h.pass; exact Lower.passes n h.pass
theorem lower_none (n) : Lower (.replicate n none) := fun i g h => by rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h; split at h <;> cases h
/-- The check makes its contexts by base, ctx and under. All have the premise of nrm_count. -/
theorem lower_contexts : (∀ o z f, Lower (base o z f).m) ∧ (∀ z f l, Lower (Entry.ctx z f l).m) ∧ ∀ (X : Ctx) hs, Lower X.m → Lower (X.under hs).m :=
  ⟨fun _ _ _ => .passes _ (lower_none _), fun _ _ _ => .passes _ (lower_none _), fun _ _ h => .passes _ h⟩
/-- Any larger count of passes gives the same substitution and rows. -/
theorem under_count (X : Ctx) (hs) {n} (l : hs.length + X.kq.size ≤ n) : let p := passes X.one n (X.m, hs.map (KR.mk []) ++ X.kq.toList)
    (X.under hs).m = p.1 ∧ (X.under hs).kq = p.2.toArray := by
  intro p; rw [show p = _ from passes_count _ _ _ _ (by simpa using l) (Nat.le_refl _)]; exact ⟨rfl, rfl⟩

theorem grow {α} {f : List α → List α} (h : ∀ l, f l = l ∨ (f l).length = l.length + 1) (a) (n : Nat) :
    ∀ d : Nat, (n + d).repeat f a = n.repeat f a ∨ a.length + n ≤ (n.repeat f a).length ∧ a.length + n ≤ ((n + d).repeat f a).length := by
  have s : ∀ n : Nat, f (n.repeat f a) = n.repeat f a ∨ a.length + n ≤ (n.repeat f a).length := fun n => by
    induction n with
    | zero => exact .inr (Nat.le_refl _)
    | succ n ih =>
      rw [Nat.repeat]
      rcases h (n.repeat f a) with e | e
      · exact .inl (congrArg f e)
      · exact ih.imp (congrArg f) (by omega)
  intro d; induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.repeat]
    rcases s n with e | e
    · rcases ih with i | i
      · exact .inl (i ▸ e)
      · exact .inr ⟨i.1, by rcases h ((n + d).repeat f a) with x | x <;> rw [x] <;> omega⟩
    · have : a.length + n ≤ ((n + d).repeat f a).length := ih.elim (· ▸ e) (·.2)
      exact .inr ⟨e, by rcases h ((n + d).repeat f a) with x | x <;> rw [x] <;> omega⟩
/-- chains, with k steps along each chain in place of 700 -/
def chainsAt (k : Nat) (f : File) : List (List Form) :=
  let nx := f.rows.filterMap fun r => match r.ps with | [p] => if p.1 = r.c ∧ r.c = ⟨p.2.a, [], []⟩ then some (p.2.a, add p.2.b [(f.one, 1)]) else none | _ => none
  let t : Std.HashMap UInt64 Form := .ofList (nx.map fun p => (hsh p.1, p.2)); let s := index nx (hsh ·.2)
  (nx.filter fun p => p.2 ≠ [(f.one, 1)] ∧ !s.contains (hsh p.1)).map fun p => (k.repeat (fun l : List Form => match t[hsh (l.headD [])]? with | some v => v :: l | none => l) [p.1]).reverse
/-- The chains of a length up to 700 are the same at any larger count. The check asks for chains by their length, which is at most 512. -/
theorem chains_count (f) {n k} (l : n ≤ 700) (c : 700 ≤ k) : (chainsAt k f).filter (·.length = n) = (chains f).filter (·.length = n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
  have : ∀ {α} {F : List Form → List Form} (_ : ∀ l, F l = l ∨ (F l).length = l.length + 1) (a : α → Form) (u : List α),
      (u.map fun p => ((700 + d).repeat F [a p]).reverse).filter (·.length = n) = (u.map fun p => ((700).repeat F [a p]).reverse).filter (·.length = n) := fun h a u => by
    induction u with
    | nil => rfl
    | cons p u ih =>
      simp only [List.map_cons, List.filter_cons, ih, List.length_reverse]
      rcases grow h [a p] 700 d with e | e
      · rw [e]
      · rw [List.length_singleton] at e; rw [if_neg (by simp; omega), if_neg (by simp; omega)]
  exact this (fun l => by split; exact .inr rfl; exact .inl rfl) _ _

variable (X : Ctx) (lim : Nat)
theorem layer_lengths : ∀ n f l s k k', 2 * n ≤ l.length →
    (∀ r t, r.1.length = n + (l.length - 2 * n) / 2 → r.1.length + r.2.length = l.length → k r t = k' r t) → layer X lim f n l s k = layer X lim f n l s k'
  | 0, _, l, s, _, _, _, h => by rw [layer]; exact h _ s (by simp; omega) (by simp; omega); nofun
  | n + 1, f, a :: b :: l, s, k, k', c, h => by
    simp only [List.length_cons] at c h
    rw [layer]
    exact congrArg (gate X _ s) (funext fun _ => funext fun t => layer_lengths n _ l t _ _ (by omega) fun r u x y => h _ u (by simp; omega) (by simp; omega))
theorem waks_levels : ∀ j n m a b, a.length = b.length → a.length ≤ 2 ^ (j + 1) → j ≤ n → j ≤ m → waks X lim n a b = waks X lim m a b
  | _, _, _, [], [], _, _, _, _ | _, _, _, [_], [_], _, _, _, _ | _, _, _, [_, _], [_, _], _, _, _, _ => by rw [waks, waks]
  | 0, _, _, _ :: _ :: _ :: _, _, _, h, _, _ => by simp at h
  | j + 1, n + 1, m + 1, u :: v :: w :: l, b, e, h, x, y => by
    rw [waks, waks]; any_goals (simp; done)
    generalize u :: v :: w :: l = a at *
    funext s k; rw [Nat.pow_succ] at h
    refine layer_lengths X lim _ _ _ _ _ _ (by omega) fun p t p1 p2 => layer_lengths X lim _ _ _ _ _ _ (by omega) fun q u q1 q2 => ?_
    dsimp only
    rw [waks_levels j n m p.1 q.1 (by omega) (by omega) (by omega) (by omega), waks_levels j n m p.2 q.2 (by omega) (by omega) (by omega) (by omega)]
/-- Each level halves the lists, so 20 levels are enough for two lists of one length up to 2^21. -/
theorem waks_count {a b} (e : a.length = b.length) (h : a.length ≤ 2 ^ 21) {n} (l : 20 ≤ n) : waks X lim n a b = waks X lim 20 a b :=
  waks_levels X lim 20 n 20 a b e h l (Nat.le_refl _)
/-- waksK, with n levels inside in place of 20 -/
def waksAt (n : Nat) : Nat → List (Dv × Nat) → List (Dv × Nat) → G Unit
  | 0, a, b => waks X lim n a b
  | k + 1, a, b => do
    let l := if k = 0 then 0 else lim
    let s ← layer X l false (a.length / 2) a; let t ← layer X l false (a.length / 2) b; waksAt n k s.1 t.1; waksAt n k s.2 t.2
theorem outer_count {n} (l : 20 ≤ n) : ∀ k a b, a.length = b.length → a.length ≤ 2 ^ 21 → waksAt X lim n k a b = waksK X lim k a b
  | 0, _, _, e, h => waks_count X lim e h l
  | k + 1, a, b, e, h => by
    rw [waksAt, waksK]; funext s c
    refine layer_lengths X _ _ _ _ _ _ _ (by omega) fun p t p1 p2 => layer_lengths X _ _ _ _ _ _ _ (by omega) fun q u q1 q2 => ?_
    dsimp only
    rw [outer_count l k p.1 q.1 (by omega) (by omega), outer_count l k p.2 q.2 (by omega) (by omega)]
/-- Both kinds of network pad their lists to one length w. For w up to 2^21 they are the same at any larger count. -/
theorem networks_count {n} (l : 20 ≤ n) (a b : List Dv) :
    (let w := max a.length b.length; w ≤ 2 ^ 21 →
      waks X 9 n (a.map (·, 1) ++ .replicate (w - a.length) (d0, 0)) (b.map (·, 1) ++ .replicate (w - b.length) (d0, 0)) = netG X a b) ∧
    ∀ v, let w := (max a.length b.length + 2 ^ (v + 1) - 1) / 2 ^ (v + 1) * 2 ^ (v + 1); w ≤ 2 ^ 21 →
      waksAt X 7 n v ((a ++ List.replicate (w - a.length) d0).map (·, 1)) ((b ++ List.replicate (w - b.length) d0).map (·, 1)) = netK X v a b := by
  refine ⟨fun h => waks_count X 9 (by simp; omega) (by simp; omega) l, fun v => ?_⟩
  intro w h
  have := Nat.two_pow_pos (v + 1)
  have : max a.length b.length + 2 ^ (v + 1) - 1 < w + 2 ^ (v + 1) := Nat.lt_div_mul_add this
  exact outer_count X 7 l v _ _ (by simp; omega) (by simp; omega)
#print axioms eights_count
#print axioms passes_count
#print axioms nrm_count
#print axioms lower_contexts
#print axioms under_count
#print axioms chains_count
#print axioms networks_count
end PrimeDesign.CircuitLink.StepBounds
