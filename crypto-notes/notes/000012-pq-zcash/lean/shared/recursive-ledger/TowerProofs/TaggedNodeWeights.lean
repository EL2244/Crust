import TowerProofs.ColouredCount
import TowerProofs.PlainOracleStep
/-! Tagged node formats at weight 5/6. The bad event reads the whole log; a step call is charged one value for each new input. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par} (B : Log In (Cell π)) (z : In)
/-- from a name down a chain of logged calls with P, through their cv, to a name -/
inductive Dn (P : In → Prop) : D → D → Prop
  | here {d} : Dn P d d
  | go {e d v} : B e → P e.1 → (e.2.1 0).lo = d → Dn P e.1.cv v → Dn P d v
/-- no entry of z's class has the digest v -/
def Un (v : D) : Prop := ∀ e, B e → (sig π).cls e.1 = (sig π).cls z → (e.2.1 0).lo ≠ v
/-- z can fill a gap at v in the chain of class c under the name d; the chain below z starts with x -/
def Lk (c : Cl) (x : Option In) (d v : D) : Prop := (sig π).cls z = .inl c ∧ (∃ s, (links π).Den B s z ∧ s.head? = x) ∧ Dn B ((sig π).cls · = (sig π).cls z) d v
/-- z can fill a gap at v on the path to position i -/
def Nw (k : ℕ → ℕ → D → Prop) (i : ℕ) (v : D) : ℕ → D → Prop
  | 0, d => ∃ x, k 0 i x.cv ∧ Lk B z .col (some x) d v
  | h + 1, d => (srt π z.ct = .node ∧ k (h + 1) (i / 2 ^ (h + 1)) z.cv ∧ d = v) ∨ ∃ e, B e ∧ srt π e.1.ct = .node ∧ (e.2.1 0).lo = d ∧ Nw k i v h (if i.testBit h then e.1.m1 else e.1.m0)
def Op : (ℕ ⊕ ℕ) × (ℕ → ℕ → D → Prop) → ℕ → D → D → Prop
  | (.inl dp, k), i, r, v => Nw B z k i v (dp + 1) r
  | (.inr t, _), _, r, v => ∃ x, Lk B z (.dig t) x r v
/-- the key under which z stands: its own, or that of its column's first block -/
def Ky (d : D) : Prop := (srt π z.ct = .node ∧ d = z.cv) ∨ (sig π).cls z = .inl .col ∧ ∃ s x, (links π).Den B s z ∧ s.head? = some x ∧ d = x.cv
variable {B z}
theorem Dn.uniq (hc : ¬ (sig π).Col B) {P d v v'} (p : ∀ u, P u → (sig π).cls u = (sig π).cls z) (a : Dn B P d v) (b : Dn B P d v') (x : Un B z v) (y : Un B z v') : v = v' := by
  induction a with
  | here => cases b with
    | here => rfl
    | go m q e => exact (x _ m (p _ q) e).elim
  | go m q e _ ih => cases b with
    | here => exact (y _ m (p _ q) e).elim
    | go m' q' e' b => cases Sig.uniq hc m m' ((p _ q).trans (p _ q').symm) (e.trans e'.symm); exact ih b x
theorem den_ne {s u} (h : (links π).Den B s u) : s ≠ [] := by induction h <;> simp [*]
theorem den_one {w u} (h : (links π).Den B [w] u) : w = u ∧ (links π).role u = .start := by
  generalize e : [w] = s at h
  cases h with
  | start r => exact ⟨List.singleton_injective e, r⟩
  | more _ _ _ d => have := congrArg List.length e; have := List.length_pos_iff.mpr (den_ne d); simp only [List.length_append, List.length_singleton] at *; omega
  | join _ _ _ _ _ d d' => have := congrArg List.length e; have := List.length_pos_iff.mpr (den_ne d); have := List.length_pos_iff.mpr (den_ne d'); simp only [List.length_append, List.length_singleton] at *; omega
theorem lin {u c} (h : (sig π).cls u = .inl c) (l : c = .col ∨ ∃ r, c = .dig r) : (links π).lk u = .inl c ∧ (∀ d, (links π).role u = .more d → d = u.cv) ∧ ∀ a b, (links π).role u ≠ .join a b := by
  simp only [links] at h ⊢
  generalize srt π u.ct = s at h ⊢
  rcases l with rfl | ⟨r, rfl⟩ <;> rcases s with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ | _ | _ <;> simp [Srt.cl] at h ⊢
  exact ⟨h, by split <;> simp, by split <;> simp⟩
section ins
variable {B' : Log In (Cell π)} {c : Cell π} (I : ∀ e, B' e → e = (z, c) ∨ B e)
include I
theorem look_new {k e s} (m : B' e) (t : (sig π).cls e.1 = .inl k) (h : (links π).Den B s e.1 ∨ Lk B z k s.head? e.1.cv (c.1 0).lo) : (B e ∧ (links π).Den B s e.1) ∨ Lk B z k s.head? (e.2.1 0).lo (c.1 0).lo := by
  rcases I e m with rfl | m
  · exact .inr ⟨t, h.elim (fun d => ⟨s, d, rfl⟩) (·.2.1), .here⟩
  · exact h.imp (⟨m, ·⟩) fun x => ⟨x.1, x.2.1, .go m (t.trans x.1.symm) rfl x.2.2⟩
theorem den_new {k s u} (l : k = .col ∨ ∃ r, k = .dig r) (h : (links π).Den B' s u) (t : (sig π).cls u = .inl k) : (links π).Den B s u ∨ Lk B z k s.head? u.cv (c.1 0).lo := by
  induction h with
  | start r => exact .inl (.start r)
  | more r q m d ih =>
    have a := lin t l; have q' := q.trans a.1
    rw [List.head?_append_of_ne_nil _ (den_ne d), ← a.2.1 _ r]
    exact (look_new I m q' (ih q')).imp_left fun x => .more r q x.1 x.2
  | join r => exact ((lin t l).2.2 _ _ r).elim
theorem nw_of {k i w} : ∀ h d, (down π k i h d).Reads B' w → (down π k i h d).Reads B w ∨ Nw B z k i (c.1 0).lo h d
  | 0, d, r0 => by
    obtain ⟨s, u, y, e, m, t, rfl, r⟩ := r0.inv
    replace r : RP.Reads B' (if Hd (k 0 i) s then .ret ((halves s).flatMap D.l) else .fail) w := r
    split at r <;> cases r
    refine (look_new I m t (den_new I (.inl rfl) e t)).imp (fun x => .look' x.2 x.1 t rfl ?_) fun x => ?_
    · show RP.Reads B (if _ then _ else _) _; rw [if_pos ‹_›]; exact .ret
    · obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil (den_ne e); exact ⟨a, ‹Hd _ _› a rfl, x⟩
  | h + 1, d, r0 => by
    obtain ⟨s, u, y, e, m, t, rfl, r⟩ := r0.inv
    replace r : RP.Reads B' (match (s : List In) with | [z] => if srt π z.ct = .node ∧ k (h + 1) (i / 2 ^ (h + 1)) z.cv then down π k i h (if i.testBit h then z.m1 else z.m0) else .fail | _ => .fail) w := r
    split at r; swap; cases r
    obtain ⟨rfl, o⟩ := den_one e
    split at r; swap; cases r
    next a =>
    rcases I _ m with x | m
    · cases x; exact .inr (.inl ⟨a.1, a.2, rfl⟩)
    · refine (nw_of h _ r).imp (fun x => .look' (Links.Den.start o) m t rfl ?_) fun x => .inr ⟨_, m, a.1, rfl, x⟩
      show RP.Reads B (if _ then _ else _) _; rwa [if_pos a]
theorem op_of {t i r w} (h : (rdT π t i r).Reads B' w) : (rdT π t i r).Reads B w ∨ Op B z t i r (c.1 0).lo := by
  obtain ⟨_ | _, k⟩ := t
  · exact nw_of I _ _ h
  · obtain ⟨s, u, y, e, m, t, rfl, r⟩ := h.inv
    cases r
    exact (look_new I m t (den_new I (.inr ⟨_, rfl⟩) e t)).imp (fun x => .look' x.2 x.1 t rfl .ret) fun x => ⟨_, x⟩
end ins
theorem Nw.key {k i v} : ∀ {h d}, Nw B z k i v h d → ∃ g ≤ h, ∃ x, Ky B z x ∧ k g (i / 2 ^ g) x
  | 0, _, ⟨x, a, b, ⟨s, c, e⟩, _⟩ => ⟨0, le_rfl, _, .inr ⟨b, s, x, c, e, rfl⟩, by simpa using a⟩
  | _ + 1, _, .inl a => ⟨_, le_rfl, _, .inl ⟨a.1, rfl⟩, a.2.1⟩
  | _ + 1, _, .inr ⟨_, _, _, _, a⟩ => a.key.imp fun _ x => ⟨x.1.trans (Nat.le_succ _), x.2⟩
theorem Ky.cls {d} (h : Ky B z d) : (sig π).cls z = .inl .fin ∨ (sig π).cls z = .inl .col := h.imp (fun a => cls_of a.1 rfl) (·.1)
theorem Op.cls {t i r v} (h : Op B z t i r v) : ∃ c ≠ Cl.tr, (sig π).cls z = .inl c := by
  obtain ⟨_ | _, k⟩ := t
  · obtain ⟨_, -, _, a, -⟩ := Nw.key h; exact a.cls.elim (⟨.fin, nofun, ·⟩) (⟨.col, nofun, ·⟩)
  · exact ⟨.dig _, nofun, h.choose_spec.1⟩
variable (hc : ¬ (sig π).Col B)
include hc
theorem Ky.uniq {d d'} (a : Ky B z d) (b : Ky B z d') : d = d' := by
  obtain ⟨a, rfl⟩ | ⟨a, s, x, p, q, rfl⟩ := a <;> obtain ⟨b, rfl⟩ | ⟨b, s', x', p', q', rfl⟩ := b
  · rfl
  · cases (cls_of a rfl).symm.trans b
  · cases (cls_of b rfl).symm.trans a
  · cases (links π).mode.uniq hc p p'; cases q.symm.trans q'; rfl
theorem Nw.uniq {k : ℕ → ℕ → D → Prop} (j : ∀ h a h' a' d, k h a d → k h' a' d → h = h' ∧ a = a') {i i' v v'} (x : Un B z v) (y : Un B z v') : ∀ {h d}, Nw B z k i v h d → Nw B z k i' v' h d → v = v'
  | 0, _, ⟨_, _, a⟩, ⟨_, _, b⟩ => a.2.2.uniq hc (fun _ => id) b.2.2 x y
  | _ + 1, _, .inl a, .inl b => a.2.2.symm.trans b.2.2
  | _ + 1, _, .inl a, .inr ⟨_, m, s, e, _⟩ => (x _ m ((cls_of s rfl).trans (cls_of a.1 rfl).symm) (e.trans a.2.2)).elim
  | _ + 1, _, .inr ⟨_, m, s, e, _⟩, .inl a => (y _ m ((cls_of s rfl).trans (cls_of a.1 rfl).symm) (e.trans a.2.2)).elim
  | h + 1, _, .inr ⟨_, m, s, e, a⟩, .inr ⟨_, m', s', e', b⟩ => by
    cases Sig.uniq hc m m' ((cls_of s rfl).trans (cls_of s' rfl).symm) (e.trans e'.symm)
    obtain ⟨g, l, _, p, q⟩ := a.key; obtain ⟨_, -, _, p', q'⟩ := b.key
    cases p.uniq hc p'; obtain ⟨rfl, u⟩ := j _ _ _ _ _ q q'
    rw [show i'.testBit h = i.testBit h by rw [← Nat.sub_add_cancel l, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, u]] at b
    exact Nw.uniq j x y a b
omit hc
namespace NF
variable {n0 : ℕ} (N : NF π n0) (rd : In → ℕ)
/-- three conditions on N: a step call holds its round; a key names one tree, height and index; one table is a digest chain -/
structure Tagged : Prop where
  tg : ∀ f n z, N.tg f n z → isKB π z ∧ rd z = n
  tk : ∀ f l h i l' h' i' d, N.tk f l h i d → N.tk f l' h' i' d → l = l' ∧ h = h' ∧ i = i'
  one : ∀ f l l' r, N.tbl f l = .inr r → N.tbl f l' = .inr r → l = l'
noncomputable def hue (π : Par) (rd : In → ℕ) (z : In) : Option (Fin 2) := if srt π z.ct = .abs ∧ isKB π z then some (Fin.ofNat 2 (rd z)) else none
variable (B z)
/-- the value charged to the step e for the new input z: the gap in its chain above the next lower step, or in one of its tables -/
def Chg (e : In × Cell π) (v : D) : Prop := hue π rd e.1 ≠ hue π rd z ∧ Un B z v ∧ ((srt π z.ct = .abs ∧ Dn B (fun u => srt π u.ct = .abs ∧ ¬ isKB π u) e.1.cv v) ∨
  ∃ f tr l r i, N.fmt.Chain B f tr e.1 ∧ (roots tr)[l]? = some r ∧ Op B z (N.tb f l) i r v)
variable {B z N rd} (T : N.Tagged rd)
include T
theorem Chg.uniq (hc : ¬ (sig π).Col B) {e v v'} (a : N.Chg B z rd e v) (b : N.Chg B z rd e v') : v = v' := by
  obtain ⟨-, x, ⟨s, a⟩ | ⟨f, tr, l, r, i, a1, a2, a⟩⟩ := a <;> obtain ⟨-, y, ⟨s', b⟩ | ⟨f', tr', l', r', i', b1, b2, b⟩⟩ := b
  · exact a.uniq hc (fun _ p => (cls_of p.1 rfl).trans (cls_of s rfl).symm) b x y
  · obtain ⟨c, n, q⟩ := b.cls; cases (cls_of s rfl).symm.trans q; exact (n rfl).elim
  · obtain ⟨c, n, q⟩ := a.cls; cases (cls_of s' rfl).symm.trans q; exact (n rfl).elim
  · obtain ⟨rfl, rfl⟩ := N.fmt.chain_uniq hc a1 b1
    unfold tb at a b
    cases p : N.tbl f l <;> cases q : N.tbl f l' <;> rw [p] at a <;> rw [q] at b
    · obtain ⟨_, -, _, u, w⟩ := Nw.key a; obtain ⟨_, -, _, u', w'⟩ := Nw.key b
      cases u.uniq hc u'; cases (T.tk _ _ _ _ _ _ _ _ w w').1; cases p.symm.trans q; cases a2.symm.trans b2
      exact Nw.uniq hc (k := N.tk f l) (fun _ _ _ _ _ u w => (T.tk _ _ _ _ _ _ _ _ u w).2) x y a b
    · obtain ⟨_, -, _, u, -⟩ := Nw.key a; rcases u.cls with u | u <;> cases u.symm.trans b.choose_spec.1
    · obtain ⟨_, -, _, u, -⟩ := Nw.key b; rcases u.cls with u | u <;> cases u.symm.trans a.choose_spec.1
    · obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b
      cases a.1.symm.trans b.1; cases T.one _ _ _ _ p q; cases a2.symm.trans b2
      exact a.2.2.uniq hc (fun _ => id) b.2.2 x y
theorem tg_cnt {f u} : ∀ (L : List (In × Cell π)) n, N.Tg f n L u → (isKB π u ∧ rd u = n + L.countP (isKB π ·.1)) ∧ ∀ L1 e L2, L = L1 ++ e :: L2 → isKB π e.1 → rd e.1 = n + L1.countP (isKB π ·.1)
  | [], _, h => ⟨T.tg _ _ _ h, by simp⟩
  | e :: L, n, h => by
    rw [Tg] at h; split at h
    · next k =>
      have := tg_cnt L _ h.2
      refine ⟨by simpa [k, add_assoc, add_comm 1] using this.1, fun L1 e' L2 q k' => ?_⟩
      cases L1 <;> cases q; exacts [(T.tg _ _ _ h.1).2, by simpa [k, add_assoc, add_comm 1] using this.2 _ _ _ rfl k']
    · next k =>
      have := tg_cnt L _ h
      refine ⟨by simpa [k] using this.1, fun L1 e' L2 q k' => ?_⟩
      cases L1 <;> cases q; exacts [(k k').elim, by simpa [k] using this.2 _ _ _ rfl k']
omit T
theorem hue_ne {u} (a : srt π u.ct = .abs) (b : isKB π u) (h : srt π z.ct = .abs → isKB π z → rd z + 1 = rd u) : hue π rd u ≠ hue π rd z := by
  unfold hue; rw [if_pos ⟨a, b⟩]; split
  · next k => exact fun e => by have : rd u % 2 = rd z % 2 := congrArg Fin.val (Option.some.inj e); have := h k.1 k.2; omega
  · nofun
theorem tx_new {B' c fd L u} (I : ∀ e, B' e → e = (z, c) ∨ B e) (t : Tx π B' fd L u) (P : ∀ L1 e L2, L = L1 ++ e :: L2 → isKB π e.1 → rd e.1 = L1.countP (isKB π ·.1)) :
    Tx π B fd L u ∨ srt π z.ct = .abs ∧ ((Dn B (fun u => srt π u.ct = .abs ∧ ¬ isKB π u) u.cv (c.1 0).lo ∧ (isKB π z → rd z + 1 = L.countP (isKB π ·.1))) ∨
      ∃ e, B e ∧ hue π rd e.1 ≠ hue π rd z ∧ Dn B (fun u => srt π u.ct = .abs ∧ ¬ isKB π u) e.1.cv (c.1 0).lo) := by
  induction t with
  | start a b d => exact .inl (.start a b d)
  | @more u e L a b m d t ih =>
    have p := P L e [] rfl
    rcases I e m with rfl | m
    · exact .inr ⟨t.abs, .inl ⟨d ▸ .here, fun k => by simp [k, p k]⟩⟩
    · refine (ih fun L1 e' L2 q => P L1 e' (L2 ++ [e]) (by simp [q])).imp (.more a b m d) (And.imp_right fun x => x.elim (fun x => ?_) .inr)
      by_cases k : isKB π e.1
      · exact .inr ⟨e, m, hue_ne t.abs k fun _ y => (x.2 y).trans (p k).symm, x.1⟩
      · exact .inl ⟨.go m ⟨t.abs, k⟩ d x.1, fun y => by simp [k, x.2 y]⟩
variable {α : Type} (N) (p : N.X → IOP (List K) (Cell0 n0) (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop) (ε : ℝ)
/-- a collision in a class, a start value or zero hit, or a lucky coin for the chain and tables of the whole log -/
def RF (D : Finset (In × Cell π)) : Prop := (sig π).Col (· ∈ D) ∨ ∃ e ∈ D, N.Bad1 p Φ ε (· ∈ D) e
noncomputable def own1 (e : In × Cell π) : D := if srt π e.1.ct = .bun then e.1.m0 else (e.2.1 0).lo
variable {N p Φ ε}
theorem knowF (s : ∀ f, (p f).Safe ε (Φ f) []) {D} (lw : Law π (· ∈ D)) (n : ¬ N.RF p Φ ε D) : N.Know p Φ D := fun f a e =>
  (e.acc (fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩)) lw).imp fun _ k => ⟨k, (N.fmt.acc_split (fun c => n (.inl c)) k (N.ver_safe (s f))).resolve_right
    fun ⟨_, _, _, c, m, b⟩ => n (.inr ⟨_, m, .inl ⟨fun c => n (.inl c), _, _, c, b⟩⟩)⟩
include T in
theorem flipF {D c} (n : ¬ N.RF p Φ ε D) (f : ∀ e ∈ D, e.1 ≠ z) (h : N.RF p Φ ε (insert (z, c) D)) :
    (srt π z.ct).cl ≠ none ∧ (N.Bad1 p Φ ε (· ∈ D) (z, c) ∨ ∃ e ∈ D, (c.1 0).lo = own1 e ∨ N.Chg (· ∈ D) z rd e (c.1 0).lo) := by
  have hc : ¬ (sig π).Col (· ∈ D) := fun c => n (.inl c)
  have I : ∀ e, e ∈ insert (z, c) D → e = (z, c) ∨ e ∈ D := fun _ => mem_insert.mp
  have cl : ∀ {k}, (sig π).cls z = .inl k → (srt π z.ct).cl ≠ none := fun q y => by simp [y] at q
  by_cases U : Un (· ∈ D) z (c.1 0).lo; swap
  · simp only [Un, not_forall, not_not] at U
    obtain ⟨e, m, q, d⟩ := U
    have a : (srt π e.1.ct).cl ≠ none ∧ (srt π z.ct).cl ≠ none := by
      have := f e m; cases x : (srt π e.1.ct).cl <;> cases y : (srt π z.ct).cl <;> simp_all
    exact ⟨a.2, .inr ⟨e, m, .inl (d.symm.trans (if_neg fun b => a.1 (by rw [b]; rfl)).symm)⟩⟩
  obtain ⟨e, e', m, m', ne, q, d⟩ | ⟨e, m, ⟨hc', x, tr, ⟨L, t, rfl, g⟩, b⟩ | b⟩ := h
  · rcases I e m with rfl | m <;> rcases I e' m' with rfl | m'
    exacts [(ne rfl).elim, (U _ m' q.symm d.symm).elim, (U _ m q d).elim, (hc ⟨e, e', m, m', ne, q, d⟩).elim]
  · obtain ⟨⟨k, r⟩, P⟩ := tg_cnt T L 0 g
    simp only [zero_add] at r P
    obtain t' | ⟨a, y | ⟨u, mu, y⟩⟩ := tx_new I t P
    · have ch : N.fmt.Chain (· ∈ D) x _ e.1 := ⟨L, t', rfl, g⟩
      by_cases o : ∃ l r i, (roots (N.items x 0 [] L e.1))[l]? = some r ∧ Op (· ∈ D) z (N.tb x l) i r (c.1 0).lo
      · obtain ⟨l, r, i, o1, o2⟩ := o; obtain ⟨k', n', q⟩ := o2.cls
        have a : srt π z.ct ≠ .abs := fun a => by cases (cls_of a rfl).symm.trans q; exact n' rfl
        exact ⟨cl q, .inr ⟨e, (I e m).resolve_left fun y => a (by subst y; exact t.abs), .inr ⟨hue_ne t.abs k fun y => (a y).elim, U, .inr ⟨_, _, _, _, _, ch, o1, o2⟩⟩⟩⟩
      · have b : N.Bad1 p Φ ε (· ∈ D) e := .inl ⟨hc, x, _, ch, N.fmt.badAt_congr (fun l r y => funext fun i => Option.ext fun s => by
          rw [N.fmt.tab_iff hc', N.fmt.tab_iff hc, List.length_nil, zero_add]
          exact ⟨fun w => (op_of I w).resolve_right fun w => o ⟨l, r, i, y, w⟩, N.fmt.opens_mono fun _ => mem_insert_of_mem⟩) b⟩
        rcases I e m with rfl | m
        exacts [⟨cl (cls_of t.abs rfl), .inl b⟩, (n (.inr ⟨e, m, b⟩)).elim]
    · have w := hue_ne (z := z) t.abs k fun _ v => (y.2 v).trans r.symm
      exact ⟨cl (cls_of a rfl), .inr ⟨e, (I e m).resolve_left fun v => w (by rw [v]), .inr ⟨w, U, .inl ⟨a, y.1⟩⟩⟩⟩
    · exact ⟨cl (cls_of a rfl), .inr ⟨u, mu, .inr ⟨y.1, U, .inl ⟨a, y.2⟩⟩⟩⟩
  · rcases I e m with rfl | m
    exacts [⟨zero_cl b, .inl (.inr b)⟩, (n (.inr ⟨e, m, .inr b⟩)).elim]
theorem late_own {D : Finset (In × Cell π)} {y} (f : ∀ e ∈ D, e.1 ≠ z) (l : sq π z y = .inl z ∨ ∃ e ∈ D, sq π z y = .inl e.1 ∨ sq π z y = sq π e.1 e.2.1) : ∃ e ∈ D, (y 0).lo = own1 e := by
  rcases sq_cases π z y with a | ⟨s, u, a, su, m0⟩ <;> rw [a] at l <;> rcases l with l | ⟨e, m, l | l⟩
  · cases l
  · cases l
  · rcases sq_cases π e.1 e.2.1 with b | ⟨-, _, b, -⟩ <;> rw [b] at l <;> cases l
    exact (f e m rfl).elim
  · cases l; rw [s] at su; cases su
  · cases l; exact ⟨e, m, m0.symm.trans (if_pos su).symm⟩
  · rcases sq_cases π e.1 e.2.1 with b | ⟨se, _, b, -, n0⟩ <;> rw [b] at l <;> cases l
    exact ⟨e, m, (m0.symm.trans n0).trans (if_neg (by rw [se]; nofun)).symm⟩
include T
/-- any primitive with these cells, from any set-up log off the event -/
theorem fine {ρ' : ℝ} {Qy β : Type} {P : Pw (In ⊕ In) (Bn π) ρ' (2 ^ 131)} (t : P.Two In Qy) (t1 : t.emb = .inl) (t2 : t.sq = sq π) (ρ1 : 1 ≤ ρ') (e0 : 0 ≤ ε) (c0 : #π.C0 ≤ 2 ^ 40)
    (qry : ∀ q, (∃ z, ∀ ω, t.src ω q = z) ∨ ∀ D, #D < 2 ^ 131 → (#{ω ∈ P.con D | (∀ e ∈ D, e.1 ≠ t.emb (t.src ω q)) ∧ srt π (t.src ω q).ct ≠ .junk} : ℝ) ≤ ρ' * (ε + 1 / 2 ^ 215) * #(P.con D))
    {D0} (h0 : ¬ N.RF p Φ ε D0) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) (A : OP Qy (In × Cell π) β) (hQ : ∀ ω, (A.calls (t.ideal.ans ω)).length ≤ Q) :
    t.ideal.PrC D0 (fun ω => N.RF p Φ ε (t.ideal.log ω A D0)) ≤ ρ' ^ 2 * (Q * (ε + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  refine (t.hue (hue π rd) (u := ε + 1 / 2 ^ 215) (p := 1 / 2 ^ 256) ρ1 (by positivity) (by positivity) (srt π ·.ct ≠ .junk) (fun q => by convert qry q) (fun D z n f => ?_) (fun D z c j f h => by_contra fun n => (flipF T n f h).1 ?_) h0 (by omega) A hQ).trans
    (le_of_eq (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; ring))
  · convert hue_dens (by positivity) (wt π).hp (hue π rd) (D := D) (fun e => insert (own1 e) (univ.filter (N.Chg (· ∈ D) z rd e))) (fun e _ => ⟨(card_insert_le _ _).trans (Nat.succ_le_succ (card_le_one.mpr fun _ a _ b =>
      Chg.uniq T (fun c => n (.inl c)) (mf.mp a).2 (mf.mp b).2)), fun q => by rw [filter_false_of_mem fun _ _ a => a.1 q]; rfl⟩) (bad1_dens e0 c0 (· ∈ D) z) (E := fun c => N.RF p Φ ε (insert (z, c) D) ∨ t.Late D z c.1) fun c m =>
      (m.elim (fun m => (flipF T n f m).2) fun m => .inr ((late_own f (by rwa [Pw.Two.Late, t1, t2] at m)).imp fun _ x => ⟨x.1, .inl x.2⟩)).imp_right fun ⟨e, a, b⟩ => ⟨e, a, mem_insert.mpr (b.imp_right fun b => mf.mpr ⟨mem_univ _, b⟩)⟩
  · rcases j with j | ⟨z', y, j⟩
    · rw [not_not.mp j]; rfl
    · rw [t1, t2] at j
      rcases sq_cases π z' y with a | ⟨-, u, a, s, -⟩ <;> cases a.symm.trans j
      rw [s]; rfl
variable (s : ∀ f, (p f).Safe ε (Φ f) []) (he : 1 / 2 ^ 168 ≤ ε) (c0 : #π.C0 ≤ 2 ^ 40) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
include he c0 q0
theorem rfG (A : OP In (In × Cell π) β) (hQ : ∀ ω, (A.calls ((idealG π).ans ω)).length ≤ Q) : (idealG π).Pr (fun ω => N.RF p Φ ε ((idealG π).log ω A ∅)) ≤ b1 ε (5 / 6) Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have := fine T (p := p) (Φ := Φ) (twoG π) rfl rfl le_rfl e0 c0 (fun q => .inl ⟨_, fun _ => rfl⟩) (D0 := ∅) (by simp [RF, Sig.Col]) (Q := Q) (by rw [card_empty]; omega) A hQ
  rw [Ideal.PrC_empty, card_empty, Nat.cast_zero, zero_add] at this
  refine this.trans ?_
  have := rho1; unfold b1; gcongr <;> norm_num
theorem rfC (hJ : π.J + 1 ≤ 2 ^ 40) (A : OP (In ⊕ (D × D) × Out) (In × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).Pr (fun ω => N.RF p Φ ε ((ideal π hJ).log ω A ∅)) ≤ b1 ε (5 / 6) Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have := fine T (p := p) (Φ := Φ) (two π hJ) rfl rfl rho1 e0 c0 (fun q => ?_) (D0 := ∅) (by simp [RF, Sig.Col]) (Q := Q) (by rw [card_empty]; omega) A hQ
  · rw [Ideal.PrC_empty, card_empty, Nat.cast_zero, zero_add] at this
    refine this.trans ?_
    have := rho1; unfold b1; gcongr <;> norm_num
  rcases q with z | ⟨k, y⟩
  · exact .inl ⟨(own π z).1, fun _ => rfl⟩
  · refine .inr fun D hD => ?_
    have := (bun π).inv_set (ν := ε + 1 / 2 ^ 215) (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 (by positivity) (Wf ·.hi) (k := .inl k) rfl y
      (wf_density.trans (mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right (by positivity))) (by positivity))) (D.image fun e => (e.1, (post π e.1).symm e.2)) (card_image_le.trans_lt hD)
    have e : (pw π hJ).con D = (bun π).ideal.con (D.image fun e => (e.1, (post π e.1).symm e.2)) := by rw [Pw.map_con]; ext; rw [Pw.mem_con, Ideal.mem_con]
    rw [e]
    exact le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨(mf.mp m).1, forall_mem_image.mpr (mf.mp m).2.1, own_wf π (srt_wf π (mf.mp m).2.2)⟩)) this
include s
/-- knowG and knowC at weight 5/6 -/
theorem knowG' (A : OP In (In × Cell π) β) (hQ : ∀ ω, (A.calls ((idealG π).ans ω)).length ≤ Q) : (idealG π).Pr (fun ω => ¬ N.Know p Φ ((idealG π).log ω A ∅)) ≤ b1 ε (5 / 6) Q :=
  (Ideal.Pr_mono _ fun ω c => by_contra fun n => c (knowF s (lawG π (Ideal.log_gr _ ω _ _ nofun)) n)).trans (rfG T he c0 q0 A hQ)
theorem knowC' (hJ : π.J + 1 ≤ 2 ^ 40) (A : OP (In ⊕ (D × D) × Out) (In × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).Pr (fun ω => ¬ N.Know p Φ ((ideal π hJ).log ω A ∅)) ≤ b1 ε (5 / 6) Q :=
  (Ideal.Pr_mono _ fun ω c => by_contra fun n => c (knowF s (law π hJ (Ideal.log_gr _ ω _ _ nofun)) n)).trans (rfC T he c0 q0 hJ A hQ)
end NF
#print axioms NF.knowG'
#print axioms NF.knowC'
end TowerProofs.BlakeCipher
