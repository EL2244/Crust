import TowerProofs.KeccakIdealPermutation
/-! The leaf's layout: steps, cap of tops, 4-ary paths, columns. Binding, closed, and reached from single calls. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher
attribute [-instance] instDecidableEqD FinEnum.decEq
variable (π : Par)
inductive Tx (B : Log St (Cell π)) (fd : D) : List (St × Cell π) → St → Prop
  | start {z} : IsStep π z → jj π z = 0 → d4 z 0 = fd → Tx B fd [] z
  | more {z e L} : IsStep π z → jj π e.1 + 1 = jj π z → B e → (sig π).dg e = d4 z 0 → Tx B fd L e.1 → Tx B fd (L ++ [e]) z
noncomputable def links : Links (sig π) where
  role z := if kind π z = 2 ∧ jj π z ≠ 0 then .more (d4 z 0) else .start
  lk z := .inl (2, jj π z - 1, ii π z)
  more z d h := by split_ifs at h with a; cases h; simp [Sig.W, off, a.1, show jj π z - 1 + 1 = jj π z by omega]
  join z l r h := by split_ifs at h
/-- the data lanes of a column's calls -/
def words (s : List St) : List K := s.flatMap fun z => ((List.ofFn z).take (TL π)).drop (if jj π z = 0 then 0 else 4)
def cAt (nb i : ℕ) : ℕ → ℕ × ℕ × ℕ | 0 => (2, nb, i) | h + 1 => (3, h + 1, i / 4 ^ (h + 1))
/-- descend h levels towards position i, then read the column, whose last call has number nb -/
noncomputable def down (nb i : ℕ) : ℕ → D → RP (links π).mode (List K)
  | 0, d => .look (.inl (cAt nb i 0)) d fun s _ => .ret (words π s)
  | h + 1, d => .look (.inl (cAt nb i (h + 1))) d fun s _ => match (s : List St) with
    | [z] => if kind π z = 3 ∧ jj π z = h + 1 then down nb i h (d4 z (4 * (i / 4 ^ h % 4))) else .fail
    | _ => .fail
variable {π}
theorem cls_step {z} (h : IsStep π z) : (sig π).cls z = .inl (1, jj π z, 0) := (if_pos h.1).trans (by simp [cl, h.2])
theorem Tx.step {B fd L z} (h : Tx π B fd L z) : IsStep π z := by cases h <;> assumption
theorem Tx.all {B fd L z} (h : Tx π B fd L z) : ∀ e ∈ L, B e := by
  induction h with
  | start => simp
  | more _ _ m _ t ih => exact List.forall_mem_append.mpr ⟨ih, List.forall_mem_singleton.mpr m⟩
theorem Tx.mono {B B' : Log St (Cell π)} (s : ∀ e, B e → B' e) {fd L z} (h : Tx π B fd L z) : Tx π B' fd L z := by
  induction h with
  | start a b c => exact .start a b c
  | more a b m c _ ih => exact .more a b (s _ m) c ih
theorem Tx.uniq {B} (hc : ¬ (sig π).Col B) {fd fd' L L' z} (h : Tx π B fd L z) (h' : Tx π B fd' L' z) : fd = fd' ∧ L = L' := by
  induction h generalizing L' with
  | start _ b c => cases h' with
    | start _ _ c' => exact ⟨c.symm.trans c', rfl⟩
    | more _ n => omega
  | more _ n m c t ih => cases h' with
    | start _ b => omega
    | more _ n' m' c' t' =>
      cases Sig.uniq hc m m' ((cls_step t.step).trans (by rw [cls_step t'.step, Nat.succ.inj (n.trans n'.symm)])) (c.trans c'.symm)
      exact ⟨(ih t').1, by rw [(ih t').2]⟩
theorem Tx.cl {B P fd L z} (h : Tx π B fd L z) (w : ∀ c d, (sig π).W z c d → (sig π).Named B P c d) : Tx π ((sig π).Reach B P) fd L z := by
  induction h with
  | start a b c => exact .start a b c
  | @more z e L a b m c t ih =>
    have r : (sig π).Reach B P e := Sig.Named.reach (w _ _ (by rw [cls_step t.step, c]; simp [Sig.W, off, a.2, b])) m
    exact .more a b r c (ih fun _ _ x => .inr ⟨e, r, x⟩)
theorem down_gd (nb i) : ∀ h d K, K (.inl (cAt nb i h)) d → (down π nb i h d).Gd (fun _ _ => True) K
  | 0, _, _, k => ⟨k, fun _ _ => trivial⟩
  | h + 1, _, _, k => ⟨k, fun s _ => by
    show RP.Gd _ (match (s : List St) with | [z] => _ | _ => _) _
    split
    · split_ifs with a
      · exact down_gd nb i h _ _ (.inr ⟨_, .head _, by cases h <;> simp [Sig.W, off, cAt, a.1, a.2]⟩)
      · trivial
    · trivial⟩
/-- formats: cid, the number of steps that hold x and the tops, and for position i its index, the height of its top and the number of its column's last call
(in the formats used: ix f i = i, hh = dd / 2, nb fixed; a handle is a further position of height 0) -/
structure KFm (π : Par) where
  X : Type
  cid : X → D
  cid_inj : Function.Injective cid
  cid_mem : ∀ f, cid f ∈ π.C0
  ncap : X → ℕ
  (ix hh nb : X → ℕ → ℕ)
abbrev Cell0 (π : Par) := St × Bn π
namespace KFm
variable (N : KFm π)
/-- the top above position i: step and 32-byte place -/
def tq (f : N.X) (i : ℕ) : ℕ := (N.ix f i / 4 ^ N.hh f i + π.hd) / ns π
def tp (f : N.X) (i : ℕ) : ℕ := 4 * (1 + (N.ix f i / 4 ^ N.hh f i + π.hd) % ns π)
noncomputable def rd (f : N.X) (r : List St) (i : ℕ) : RP (links π).mode (List K) :=
  ((r[N.tq f i]?.filter (kind π · = 1)).map fun z => down π (N.nb f i) (N.ix f i) (N.hh f i) (d4 z (N.tp f i))).getD .fail
def seg (f : N.X) (zs : List St) (z : St) : List (Itm St (List St) (Cell π)) := .msg z :: if zs.length + 1 = N.ncap f then [.root (zs ++ [z])] else []
def items (f : N.X) : List St → List (St × Cell π) → St → List (Itm St (List St) (Cell π))
  | zs, [], z => N.seg f zs z
  | zs, e :: L, z => N.seg f zs e.1 ++ .coin e.2 :: items f (zs ++ [e.1]) L z
theorem items_roots {f r z} : ∀ L zs, r ∈ roots (N.items f zs L z) → r ⊆ zs ++ L.map (·.1) ++ [z]
  | [], zs, h => by unfold items seg at h; split_ifs at h <;> simp [roots] at h; simp [h]
  | e :: L, zs, h => by
    rw [items, roots_append] at h
    rcases List.mem_append.mp h with h | h
    · unfold seg at h; split_ifs at h <;> simp [roots] at h; simp [h]
    · simpa using items_roots L _ h
@[reducible] noncomputable def fmt : Fmt (sig π) N.X St (List K) where
  R := List St
  ptr _ _ r c d := ∃ z ∈ r, (sig π).W z c d
  Chain B f tr z := ∃ L, Tx π B (N.cid f) L z ∧ tr = N.items f [] L z
  Opens B f _ r i s := (N.rd f r i).Reads B s
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s r := r.mono s
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ w => .inl w, e⟩
  chain_ptr {B f tr z l r} := by
    rintro ⟨L, t, rfl⟩ m c d ⟨u, a, w⟩
    rcases List.mem_append.mp (N.items_roots _ _ (List.mem_of_getElem? m) a) with h | h
    · obtain ⟨e, me, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨e, (t.cl fun _ _ w => .inl w).all e me, w⟩
    · exact .inl (List.mem_singleton.mp h ▸ w)
  chain_uniq hc := by
    rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩
    obtain ⟨a, rfl⟩ := t.uniq hc t'
    cases N.cid_inj a; exact ⟨rfl, rfl⟩
  opens_cl {B f l r i s} h := by
    refine (h.cl (Φ := fun _ _ => True) ?_ fun _ _ w => .inl w).1
    unfold rd; cases e : r[N.tq f i]?.filter (kind π · = 1) with
    | none => trivial
    | some z =>
      obtain ⟨a, b⟩ := Option.filter_eq_some_iff.mp e
      exact down_gd _ _ _ _ _ ⟨z, List.mem_of_getElem? a, by unfold tp; cases N.hh f i <;> simp [Sig.W, off, cAt, of_decide_eq_true b]⟩
  opens_uniq hc r r' := r.uniq hc r'
theorem chain_w {B f tr z} (h : N.fmt.Chain B f tr z) : Wf π z ∧ (d4 z 0 ∈ π.C0 ∨ ∃ u, B u ∧ (sig π).dg u = d4 z 0) := by
  obtain ⟨L, t, -⟩ := h
  cases t with
  | start a _ c => exact ⟨a.1, .inl (c ▸ N.cid_mem f)⟩
  | more a _ m c => exact ⟨a.1, .inr ⟨_, m, c⟩⟩
end KFm
variable {α : Type}
def rdc (c : Cell π) : Cell0 π := (c.1 0, c.2)
def up : IOP St (Cell0 π) (List K) α → IOP St (Cell π) (List K) α
  | .ret a => .ret a
  | .rej => .rej
  | .send n k => .send n fun m => up (k m)
  | .commit n k => .commit n (up k)
  | .coin n k => .coin n fun c => up (k (rdc c))
  | .read l i k => .read l i fun s => up (k s)
theorem rdc_bal : IOP.Bal 1 (rdc (π := π)) :=
  (bal_restrict (V := St) (Sum.map (fun _ : Unit => (0 : Fin (π.J + 1))) id) (Function.Injective.sumMap (fun _ _ _ => rfl) Function.injective_id)).equiv
    (Equiv.sumArrowEquivProdArrow _ _ _).symm ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.refl _)))
theorem up_safe {ε Φ} {p : IOP St (Cell0 π) (List K) α} {T} (h : p.Safe ε Φ T) : (up p).Safe ε Φ T := by
  induction p generalizing T with
  | ret => exact h
  | rej => trivial
  | send n k ih => exact fun m => ih _ (h m)
  | commit n k ih => exact fun u => ih (h u)
  | coin n k ih => exact IOP.safe_coin rdc_bal {c | ¬ (k c).Safe ε Φ T} (by rw [one_mul]; exact h) fun y m => ih _ (by simpa using m)
  | read l i k ih => exact fun s e => ih _ (h s e)
variable (π) (B : Log St St)
/-- calls 0..j of column i -/
inductive Cn (i : ℕ) : ℕ → List St → D → Prop
  | first {z y} : Wf π z → cl π z = (2, 0, i) → B (z, y) → Cn i 0 [z] (dig π z y)
  | next {j s z y} : Cn i j s (d4 z 0) → Wf π z → cl π z = (2, j + 1, i) → B (z, y) → Cn i (j + 1) (s ++ [z]) (dig π z y)
inductive Path (nb i : ℕ) (w : List K) : ℕ → D → Prop
  | col {s d} : Cn π B i nb s d → w = words π s → Path nb i w 0 d
  | node {h z y} : Path nb i w h (d4 z (4 * (i / 4 ^ h % 4))) → Wf π z → cl π z = (3, h + 1, i / 4 ^ (h + 1)) → B (z, y) → Path nb i w (h + 1) (dig π z y)
def Agree (z y : St) (c : Cell0 π) : Prop := c.1 = y ∧ ∀ (j : Fin (π.J + 1)) y', B (seed π (dig π z y) j, y') → c.2 j = y'
variable {π} (N : KFm π)
/-- The leaf verifier on single calls: state (none after a message that is not hashed), steps so far, roots. Every step is send, (commit,) coin. -/
inductive Ex (f : N.X) : IOP St (Cell0 π) (List K) α → Option D → List St → List (List St) → α → Prop
  | ret {a st zs rts} : Ex f (.ret a) st zs rts a
  | step {n k n' n'' k' zs rts a z y} : IsStep π z → jj π z = zs.length → B (z, y) → k z = (if zs.length + 1 = N.ncap f then .commit n'' (.coin n' k') else .coin n' k') →
      (∀ c, Agree π B z y c → Ex f (k' c) (some (dig π z y)) (zs ++ [z]) (rts ++ if zs.length + 1 = N.ncap f then [zs ++ [z]] else []) a) → Ex f (.send n k) (some (d4 z 0)) zs rts a
  | free {n k st zs rts a} (m) : Ex f (k m) none zs rts a → Ex f (.send n k) st zs rts a
  | read {l i k st zs rts a r z w} : rts[l]? = some r → r[N.tq f i]? = some z → kind π z = 1 → Path π B (N.nb f i) (N.ix f i) w (N.hh f i) (d4 z (N.tp f i)) →
      Ex f (k w) st zs rts a → Ex f (.read l i k) st zs rts a
variable {B N} {C : Log St (Cell π)}
theorem ent {z y} (a : Wf π z) (m : prim π C (z, y)) : ∃ c, C (z, c) ∧ c.1 0 = y := prim_own π (own_plain π (by have := a.1.2; omega)) m
theorem Cn.den {i j s d} (h : Cn π (prim π C) i j s d) : ∃ e, C e ∧ (sig π).dg e = d ∧ (links π).Den C s e.1 ∧ (sig π).cls e.1 = .inl (2, j, i) := by
  induction h with
  | first a b m =>
    replace m := ent a m; obtain ⟨c, m, rfl⟩ := m
    exact ⟨_, m, rfl, .start (if_neg fun g => g.2 (congrArg (·.2.1) b)), (if_pos a).trans (congrArg _ b)⟩
  | next _ a b m ih =>
    replace m := ent a m; obtain ⟨c, m, rfl⟩ := m; obtain ⟨u, u1, u2, u3, u4⟩ := ih
    have b' := b; simp only [cl, Prod.mk.injEq] at b'; rw [if_neg (by omega)] at b'
    exact ⟨_, m, rfl, .more ((if_pos ⟨b'.1, b'.2.1.trans_ne (Nat.succ_ne_zero _)⟩).trans (congrArg _ u2.symm)) (u4.trans (by simp [links, b'])) u1 u3, (if_pos a).trans (congrArg _ b)⟩
theorem Path.reads {nb i w h d} (p : Path π (prim π C) nb i w h d) : (down π nb i h d).Reads C w := by
  induction p with
  | col c e => obtain ⟨u, u1, u2, u3, u4⟩ := c.den; exact RP.Reads.look' (μ := (links π).mode) u3 u1 u4 u2 (e ▸ .ret)
  | @node h z y _ a b m ih =>
    replace m := ent a m; obtain ⟨c, m, rfl⟩ := m
    have b1 : kind π z = 3 := congrArg (·.1) b
    refine RP.Reads.look' (μ := (links π).mode) (s := [z]) (z := z) (show (links π).Den C [z] z from .start (if_neg fun g => by omega)) m ((if_pos a).trans (congrArg _ b)) rfl ?_
    show RP.Reads C (if _ then _ else _) w
    rwa [if_pos ⟨b1, congrArg (·.2.1) b⟩]
theorem Ex.acc' (hJ : π.J + 1 ≤ 2 ^ 16) (lw : Law π C) {f} {p : IOP St (Cell0 π) (List K) α} {st zs rts a} (h : Ex (prim π C) N f p st zs rts a) : ∀ L pre, rts = roots pre →
    (∀ d, st = some d → (∀ z, IsStep π z → jj π z = zs.length → d4 z 0 = d → Tx π C (N.cid f) L z) ∧ ∀ L' z, N.items f [] (L ++ L') z = pre ++ N.items f zs L' z) →
    ∃ suf, N.fmt.Acc C f (up p) pre suf a := by
  induction h with
  | ret => exact fun _ _ _ _ => ⟨[], .ret⟩
  | free m _ ih => exact fun L pre t _ => have ⟨suf, c⟩ := ih L (pre ++ [.msg m]) (by simp [t, roots_append, roots]) nofun; ⟨.msg m :: suf, .send c⟩
  | read m q k o _ ih => exact fun L pre t i => have ⟨suf, c⟩ := ih L pre t i; ⟨suf, .read (t ▸ m) (by simpa [KFm.rd, q, k, Option.filter] using o.reads) c⟩
  | @step n k n' n'' k' zs rts a z y s j m e _ ih =>
    intro L pre t i
    obtain ⟨i1, i2⟩ := i _ rfl
    replace m := ent s.1 m; obtain ⟨c, m, rfl⟩ := m
    have ch : N.fmt.Chain C f (pre ++ N.seg f zs z) z := ⟨L, i1 z s j rfl, by simpa [KFm.items] using (i2 [] z).symm⟩
    obtain ⟨suf, x⟩ := ih (rdc c) ⟨rfl, fun q y' u => by
        obtain ⟨a1, a2, -, a4⟩ := seed_spec π (dig π z (c.1 0)) (j := q) (by omega)
        obtain ⟨c', m', e'⟩ := prim_own π (j := q) ((dif_pos ⟨a1, a2.trans_lt q.2⟩).trans (Prod.ext a4 (Fin.ext a2))) u
        exact (congrFun (lw _ _ m m' (if_pos s)) _).trans e'⟩ (L ++ [(z, c)]) (pre ++ N.seg f zs z ++ [.coin c])
      (by unfold KFm.seg; split <;> simp [t, roots_append, roots]) (by
        rintro _ ⟨⟩
        exact ⟨fun u su ju du => .more su (by simpa [j] using ju.symm) m du.symm (i1 z s j rfl), fun L' z' => by rw [List.append_assoc, i2]; simp [KFm.items]⟩)
    unfold KFm.seg at ch x
    split_ifs at e ch x
    · exact ⟨.msg z :: .root (zs ++ [z]) :: .coin c :: suf, .send (by rw [e]; exact .commit (.coin (by simpa using ch) m (by simpa using x)))⟩
    · exact ⟨.msg z :: .coin c :: suf, .send (by rw [e]; exact .coin ch m x)⟩
/-- a run on single calls is an accepted transcript -/
theorem Ex.acc (hJ : π.J + 1 ≤ 2 ^ 16) (lw : Law π C) {f} {p : IOP St (Cell0 π) (List K) α} {a} (h : Ex (prim π C) N f p (some (N.cid f)) [] [] a) : ∃ tr, N.fmt.Acc C f (up p) [] tr a :=
  h.acc' hJ lw [] [] rfl (by rintro _ ⟨⟩; exact ⟨fun z s j d => .start s j d, fun _ _ => rfl⟩)
end TowerProofs.FamilyFormats
