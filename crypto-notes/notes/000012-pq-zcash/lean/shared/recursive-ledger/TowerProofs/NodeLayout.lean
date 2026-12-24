import TowerProofs.Blake3KeyedHash
/-! The layout of the oracle G (transcripts, columns, paths, digest chains): binding, closed, and reached from single calls. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable (π : Par)
def isKB (z : In) : Prop := π.sqc z.ct.c ≠ none
/-- the transcript calls below z, oldest first, down to the value fd that starts the chain -/
inductive Tx (B : Log In (Cell π)) (fd : D) : List (In × Cell π) → In → Prop
  | start {z} : srt π z.ct = .abs → z.cv ∈ π.C0 → z.cv = fd → Tx B fd [] z
  | more {z e L} : srt π z.ct = .abs → z.cv ∉ π.C0 → B e → (e.2.1 0).lo = z.cv → Tx B fd L e.1 → Tx B fd (L ++ [e]) z
variable {π}
theorem cls_of {z s c} (h : srt π z.ct = s) (e : s.cl = some c) : (sig π).cls z = .inl c := by simp [h, e]
theorem Tx.abs {B fd L z} (h : Tx π B fd L z) : srt π z.ct = .abs := by cases h <;> assumption
theorem Tx.all {B fd L z} (h : Tx π B fd L z) : ∀ e ∈ L, B e ∧ srt π e.1.ct = .abs := by
  induction h with
  | start => simp
  | more _ _ m _ t ih => exact List.forall_mem_append.mpr ⟨ih, List.forall_mem_singleton.mpr ⟨m, t.abs⟩⟩
theorem Tx.mono {B B' : Log In (Cell π)} (s : ∀ e, B e → B' e) {fd L z} (h : Tx π B fd L z) : Tx π B' fd L z := by
  induction h with
  | start a b c => exact .start a b c
  | more a b m c _ ih => exact .more a b (s _ m) c ih
theorem Tx.uniq {B} (hc : ¬ (sig π).Col B) {fd fd' L L' z} (h : Tx π B fd L z) (h' : Tx π B fd' L' z) : fd = fd' ∧ L = L' := by
  induction h generalizing L' with
  | start _ b c => cases h' with
    | start _ _ c' => exact ⟨c.symm.trans c', rfl⟩
    | more _ n => exact (n b).elim
  | more _ n m c t ih => cases h' with
    | start _ b => exact (n b).elim
    | more _ _ m' c' t' =>
      cases Sig.uniq hc m m' ((cls_of t.abs rfl).trans (cls_of t'.abs rfl).symm) (c.trans c'.symm)
      exact ⟨(ih t').1, by rw [(ih t').2]⟩
theorem Tx.cl {B P fd L z} (h : Tx π B fd L z) (w : ∀ c d, (sig π).W z c d → (sig π).Named B P c d) : Tx π ((sig π).Reach B P) fd L z := by
  induction h with
  | start a b c => exact .start a b c
  | @more z e L a b m c t ih =>
    have r : (sig π).Reach B P e := Sig.Named.reach (w _ _ (by rw [cls_of t.abs rfl]; simp [Sig.W, a, names, c])) m
    exact .more a b r c (ih fun _ _ x => .inr ⟨e, r, x⟩)
def halves (s : List In) : List D := s.flatMap fun z => [z.m0, z.m1]
def Hd (k : D → Prop) (s : List In) : Prop := ∀ z ∈ s.head?, k z.cv
/-- descend h levels by the bits of i, then read the column; k height index = the keys (cv) allowed for a node, and for a column's first block -/
noncomputable def down (π : Par) (k : ℕ → ℕ → D → Prop) (i : ℕ) : ℕ → D → RP (links π).mode (List K)
  | 0, d => .look (.inl .col) d fun s _ => if Hd (k 0 i) s then .ret ((halves s).flatMap D.l) else .fail
  | h + 1, d => .look (.inl .fin) d fun s _ => match (s : List In) with
    | [z] => if srt π z.ct = .node ∧ k (h + 1) (i / 2 ^ (h + 1)) z.cv then down π k i h (if i.testBit h then z.m1 else z.m0) else .fail
    | _ => .fail
def top : ℕ ⊕ ℕ → Cl
  | .inl 0 => .col
  | .inl _ => .fin
  | .inr r => .dig r
theorem down_gd {t} (i) : ∀ h d K, K (.inl (top (.inl h))) d → (down π t i h d).Gd (fun _ _ => True) K
  | 0, _, _, k => ⟨k, fun _ _ => by show RP.Gd _ (if _ then _ else _) _; split <;> trivial⟩
  | h + 1, _, _, k => ⟨k, fun s _ => by
    show RP.Gd _ (match (s : List In) with | [z] => _ | _ => _) _
    split
    · split_ifs with a b b
      · exact down_gd i h _ _ (.inr ⟨_, .head _, by cases h <;> simp [Sig.W, a.1, names, top]⟩)
      · exact down_gd i h _ _ (.inr ⟨_, .head _, by cases h <;> simp [Sig.W, a.1, names, top]⟩)
      all_goals trivial
    · trivial⟩
/-- a table is a tree of depth dp + 1 over columns, or one string under the digest chain of a rank -/
noncomputable def rdT (π : Par) : (ℕ ⊕ ℕ) × (ℕ → ℕ → D → Prop) → ℕ → D → RP (links π).mode (List K)
  | (.inl dp, k), i, d => down π k i (dp + 1) d
  | (.inr r, _), _, d => .look (.inl (.dig r)) d fun s _ => .ret ((halves s).flatMap D.l)
/-- The table of node formats. ro f n = places (in 32-byte units) of the roots in segment n; kx f n = the squeeze keys of round n. -/
structure NF (π : Par) (n0 : ℕ) where
  X : Type
  fd : X → D
  fd_inj : Function.Injective fd
  fd_mem : ∀ f, fd f ∈ π.C0
  ro : X → ℕ → List ℕ
  tbl : X → ℕ → ℕ ⊕ ℕ
  kx : X → ℕ → Fin n0 → Fin (π.J + 1)
  kx_inj : ∀ f n, Function.Injective (kx f n)
  /-- tags: the keys of table l by height and index; the step calls of round n -/
  tk : X → ℕ → ℕ → ℕ → D → Prop
  tg : X → ℕ → In → Prop
namespace NF
variable {n0 : ℕ} (N : NF π n0)
abbrev tb (f : N.X) (l : ℕ) := (N.tbl f l, N.tk f l)
def Tg (f : N.X) : ℕ → List (In × Cell π) → In → Prop
  | n, [], z => N.tg f n z
  | n, e :: L, z => if isKB π e.1 then N.tg f n e.1 ∧ Tg f (n + 1) L z else Tg f n L z
def seg (f : N.X) (n : ℕ) (hs : List D) : List (Itm (List D) D (Cell π)) := .msg hs :: ((N.ro f n).filterMap (hs[·]?)).map .root
noncomputable def items (f : N.X) : ℕ → List D → List (In × Cell π) → In → List (Itm (List D) D (Cell π))
  | n, acc, [], z => N.seg f n (acc ++ [z.m0, z.m1])
  | n, acc, e :: L, z => if isKB π e.1 then N.seg f n (acc ++ [e.1.m0, e.1.m1]) ++ .coin e.2 :: items f (n + 1) [] L z else items f n (acc ++ [e.1.m0, e.1.m1]) L z
theorem roots_root (l : List D) : roots (l.map (Itm.root (Msg := List D) (Out := Cell π))) = l := by induction l <;> simp [roots, *]
theorem seg_roots {f n hs r} (h : r ∈ roots (N.seg f n hs)) : r ∈ hs := by
  rw [seg, roots, roots_root] at h
  obtain ⟨_, _, e⟩ := List.mem_filterMap.mp h; exact List.mem_of_getElem? e
theorem items_roots {f r z} : ∀ L n acc, r ∈ roots (N.items f n acc L z) → r ∈ acc ∨ r ∈ [z.m0, z.m1] ∨ ∃ e ∈ L, r ∈ [e.1.m0, e.1.m1]
  | [], _, _, h => (List.mem_append.mp (N.seg_roots h)).imp_right .inl
  | e :: L, n, acc, h => by
    have up : (r ∈ [z.m0, z.m1] ∨ ∃ e ∈ L, r ∈ [e.1.m0, e.1.m1]) → r ∈ acc ∨ r ∈ [z.m0, z.m1] ∨ ∃ e' ∈ e :: L, r ∈ [e'.1.m0, e'.1.m1] :=
      fun h => .inr (h.imp_right fun ⟨x, m, k⟩ => ⟨x, .tail _ m, k⟩)
    have hd : r ∈ acc ++ [e.1.m0, e.1.m1] → r ∈ acc ∨ r ∈ [z.m0, z.m1] ∨ ∃ e' ∈ e :: L, r ∈ [e'.1.m0, e'.1.m1] :=
      fun h => (List.mem_append.mp h).imp_right fun k => .inr ⟨e, .head _, k⟩
    rw [items] at h; split_ifs at h
    · rw [roots_append] at h
      exact (List.mem_append.mp h).elim (fun h => hd (N.seg_roots h)) fun h => up ((items_roots L _ _ h).resolve_left (by simp))
    · exact (items_roots L _ _ h).elim hd up
def tc (f : N.X) (l : ℕ) : Cl := (N.tbl f l).elim (fun _ => .fin) .dig
theorem rd_gd (f l i r) : (rdT π (N.tb f l) i r).Gd (fun _ _ => True) fun c d => c = .inl (N.tc f l) ∧ d = r := by
  unfold tc tb; cases N.tbl f l
  exacts [down_gd i _ _ _ ⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, fun _ _ => trivial⟩]
@[reducible] noncomputable def fmt : Fmt (sig π) N.X (List D) (List K) where
  R := D
  ptr f l r c d := c = .inl (N.tc f l) ∧ d = r
  Chain B f tr z := ∃ L, Tx π B (N.fd f) L z ∧ tr = N.items f 0 [] L z ∧ N.Tg f 0 L z
  Opens B f l r i s := (rdT π (N.tb f l) i r).Reads B s
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s r := r.mono s
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ w => .inl w, e⟩
  chain_ptr {B f tr z l r} := by
    rintro ⟨L, t, rfl, -⟩ m _ _ ⟨rfl, rfl⟩
    have w : ∀ {u d}, srt π u.ct = .abs → d ∈ [u.m0, u.m1] → (sig π).W u (.inl (N.tc f l)) d := fun a m => by
      unfold tc; cases N.tbl f l <;> simpa [Sig.W, a, names] using m
    rcases (N.items_roots _ _ _ (List.mem_of_getElem? m)).resolve_left (by simp) with h | ⟨e, me, h⟩
    · exact .inl (w t.abs h)
    · have := (t.cl fun _ _ w => .inl w).all e me
      exact .inr ⟨e, this.1, w this.2 h⟩
  chain_uniq hc := by
    rintro ⟨L, t, rfl, -⟩ ⟨L', t', rfl, -⟩
    obtain ⟨a, rfl⟩ := t.uniq hc t'
    cases N.fd_inj a; exact ⟨rfl, rfl⟩
  opens_cl r := (r.cl (N.rd_gd _ _ _ _) fun _ _ w => .inl w).1
  opens_uniq hc r r' := r.uniq hc r'

/-- the cell of a round as the IOP reads it: output block of the step, output blocks of its squeezes -/
abbrev Cell0 (n0 : ℕ) := Out × (Fin n0 → Out)
def rdc (f : N.X) (n : ℕ) (c : Cell π) : Cell0 n0 := (c.1 0, fun j => c.2 (N.kx f n j))
variable {α : Type}
/-- one message a segment: the words between two coins arrive at once and are cut by the format's lengths -/
def norm (f : N.X) : IOP (List K) (Cell0 n0) (List K) α → ℕ → List K → IOP (List D) (Cell π) (List K) α
  | .ret a, _, _ => .ret a
  | .rej, _, _ => .rej
  | .send n k, rd, b => norm f (k (b.take n)) rd (b.drop n)
  | .commit n k, rd, b => .commit n (norm f k rd (b.drop 4))
  | .coin n k, rd, _ => .coin n fun c => .send 0 fun hs => norm f (k (N.rdc f rd c)) (rd + 1) (hs.flatMap D.l)
  | .read l i k, rd, b => .read l i fun s => norm f (k s) rd b
def ver (p : N.X → IOP (List K) (Cell0 n0) (List K) α) (f : N.X) : IOP (List D) (Cell π) (List K) α := .send 0 fun hs => N.norm f (p f) 0 (hs.flatMap D.l)
end NF
end TowerProofs.BlakeCipher

namespace TowerProofs
/-- reading distinct coordinates of a uniform table is uniform -/
theorem bal_restrict {A B V : Type} [Fintype A] [Fintype B] [Fintype V] (g : A → B) (hg : Function.Injective g) : IOP.Bal 1 fun (c : B → V) (a : A) => c (g a) := by
  intro S
  rw [one_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← card_univ, ← card_univ, ← card_product, ← card_product]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun p => (fun a => p.1 (g a), Function.extend g p.2 p.1)) (fun p m => ?_) fun p _ q _ e => ?_)
  · exact mem_product.mpr ⟨(mf.mp (mem_product.mp m).1).2, mem_univ _⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext (funext fun b => ?_) (funext fun a => by simpa [hg.extend_apply] using congrFun e2 (g a))
    by_cases c : ∃ a, g a = b
    · obtain ⟨a, rfl⟩ := c; exact congrFun e1 a
    · simpa [Function.extend_apply' _ _ _ c] using congrFun e2 b
theorem IOP.Bal.equiv {A A' C C' : Type} {_ : Fintype A} [Fintype A'] {_ : Fintype C} [Fintype C'] {ρ} {p : A → C} (h : IOP.Bal ρ p) (e : A' ≃ A) (g : C ≃ C') :
    IOP.Bal ρ fun a => g (p (e a)) := by
  intro S
  have := h (S.map g.symm.toEmbedding)
  rw [card_map, ← Fintype.card_congr e, Fintype.card_congr g] at this
  convert this using 3
  exact card_equiv e fun a => by simp [mf]
end TowerProofs

namespace TowerProofs.BlakeCipher.NF
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par} {n0 : ℕ} (N : NF π n0) {α : Type}
theorem rdc_bal (f n) : IOP.Bal 1 (N.rdc f n) := by
  have := (bal_restrict (V := Out) (Sum.map (fun _ : Unit => (0 : Fin (π.J + 1))) (N.kx f n)) (Function.Injective.sumMap (fun _ _ _ => rfl) (N.kx_inj f n))).equiv
    (Equiv.sumArrowEquivProdArrow _ _ _).symm ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.funUnique _ _).prodCongr (Equiv.refl _)))
  exact this
theorem norm_safe {ε Φ f} {p : IOP (List K) (Cell0 n0) (List K) α} {T} (rd b) (h : p.Safe ε Φ T) : (N.norm f p rd b).Safe ε Φ T := by
  induction p generalizing T rd b with
  | ret => exact h
  | rej => trivial
  | send n k ih => exact ih _ _ _ (h _)
  | commit n k ih => exact fun u => ih _ _ (h u)
  | coin n k ih => exact IOP.safe_coin (N.rdc_bal f rd) {c | ¬ (k c).Safe ε Φ T} (by rw [one_mul]; exact h) fun y m _ => ih _ _ _ (by simpa using m)
  | read l i k ih => exact fun s e => ih _ _ _ (h s e)
theorem ver_safe {ε Φ f} {p : N.X → IOP (List K) (Cell0 n0) (List K) α} (h : (p f).Safe ε Φ []) : (N.ver p f).Safe ε Φ [] := fun _ => N.norm_safe _ _ h
end TowerProofs.BlakeCipher.NF
