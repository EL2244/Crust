import TowerProofs.LedgerHandover
/-! Export semantics of the tree programs m, x, s, y, z, j, t, u, the block check and covers, on witnesses. -/
namespace TowerProofs
open SealedCell TowerField Leaf
/-- How Cm is read: in state κ open a digest of rank field t κ; its words name children (state, place in 32-byte units); cmb joins their lists. -/
structure Auto where
  St : Type
  t : St → ℕ
  ch : St → (ℕ → K) → List (St × ℕ)
  cmb : St → (ℕ → K) → List (List Dg) → List Dg
  (ht sz : St → ℕ)
  /-- the states in which a block's Cm is read -/
  tops : Finset St
structure Auto.OK (A : Auto) : Prop where
  ch : ∀ κ m, ∀ p ∈ A.ch κ m, A.ht p.1 < A.ht κ ∧ A.t p.1 ≠ A.t κ
  sz : ∀ κ m mss, List.Forall₂ (fun p (ms : List Dg) => ms.length ≤ A.sz p.1) (A.ch κ m) mss → (A.cmb κ m mss).length ≤ A.sz κ
/-- nm t = the name of the digest chain with rank field t; ln = the hash of a block's list; ag = the key of St; hd = the words before the fact in St -/
structure Cfg where
  F : Type
  fld : Field F
  φ : Dg → F
  φ_inj : Function.Injective φ
  nm : ℕ → String
  (ln ag : String)
  hd : List K
  r : ℕ
  N : ℕ
  /-- the option ψ (Cm in Com form): cd as a function of four 32-byte words of gam's input and of Cm's input -/
  ψ : Option (List Dg → (ℕ → K) → Dg) := none
attribute [instance] Cfg.fld
def flat (l : List Dg) : List K := l.flatMap D.l
theorem flat_inj : ∀ {a b : List Dg}, flat a = flat b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flat, D.l] at h
  | _ :: _, [], h => by simp [flat, D.l] at h
  | _ :: _, _ :: _, h => by have := l_inj h; rw [this.1, flat_inj this.2]
/-- the items whose bit is set -/
def sel {α : Type} (b : ℕ → K) : ℕ → List α → List α
  | _, [] => []
  | i, y :: l => if (b (i / 64)).getLsbD (i % 64) then y :: sel b (i + 1) l else sel b (i + 1) l
theorem sel_sub {α : Type} (b) : ∀ i (l : List α), (sel b i l).Sublist l
  | _, [] => .slnil
  | i, y :: l => by unfold sel; split; exacts [(sel_sub b _ l).cons_cons _, (sel_sub b _ l).cons _]
theorem sel_map {α β : Type} (f : α → β) (b) : ∀ i (l : List α), sel b i (l.map f) = (sel b i l).map f
  | _, [] => rfl
  | i, y :: l => by simp only [List.map_cons, sel, sel_map f b (i + 1) l]; split <;> rfl
theorem sel_rel {α β : Type} {R : α → β → Prop} (b) {l l'} (h : List.Forall₂ R l l') : ∀ i, List.Forall₂ R (sel b i l) (sel b i l') := by
  induction h with
  | nil => exact fun _ => .nil
  | cons a _ ih => intro i; unfold sel; split; exacts [.cons a (ih _), ih _]
def gd (m : List K) : ℕ → K := (m.getD · 0)
def half (m : ℕ → K) (i : ℕ) : Dg := ⟨m (4 * i), m (4 * i + 1), m (4 * i + 2), m (4 * i + 3)⟩
theorem half_flat {r} : ∀ (l : List Dg) (a : List K) o, a.length = 4 * o →
    List.Forall₂ (fun i y => 4 * i + 4 ≤ (a ++ flat l ++ r).length ∧ half (gd (a ++ flat l ++ r)) i = y) (List.range' o l.length) l
  | [], _, _, _ => .nil
  | y :: l, a, o, h => .cons ⟨by simp [flat, D.l]; omega, by simp [half, gd, flat, D.l, List.getD, ← h]⟩
      (by have := half_flat (r := r) l (a ++ y.l) (o + 1) (by simp [D.l]; omega); simpa [flat] using this)
namespace Cfg
variable (c : Cfg) (A : Auto) (E : Env) (Q : Qy → Prop)
def fp (g : Dg) (l : List Dg) : c.F := (l.map fun y => c.φ g + c.φ y).prod
def Is (d : String) (m : List K) (y : Dg) : Prop := Q (d, m) ∧ y = ev E (d, m)
/-- the circuit leaves the header words free; their number is fixed -/
def Item (y : Dg) : Prop := ∃ (hd : List K) (e : Dg), hd.length = c.hd.length ∧ Is E Q c.ag (SealedCell.aggM hd e) y ∧ ObjE E Q c.r e
/-- the digest of the statement of a rank-t node of the merge tree -/
def Dig : ℕ → Dg → Prop
  | 0, y => c.Item E Q y
  | t + 1, y => ∃ l, Is E Q (c.nm (t + 1)) (flat l) y ∧ ∀ x ∈ l, Dig t x
/-- cd opens in state κ to the live items ms -/
def CutN : ℕ → A.St → Dg → List Dg → Prop
  | 0, _, _, _ => False
  | n + 1, κ, d, ms => ∃ m mss, Is E Q (c.nm (A.t κ)) m d ∧ List.Forall₂ (fun p u => 4 * p.2 + 4 ≤ m.length ∧ CutN n p.1 (half (gd m) p.2) u) (A.ch κ (gd m)) mss ∧ ms = A.cmb κ (gd m) mss
def Cut (κ : A.St) (d : Dg) (ms : List Dg) : Prop := ∀ n, A.ht κ < n → c.CutN A E Q n κ d ms
/-- one client of x, y, j, t, u (C = True) or of s, S, z (C = its digest is true) -/
def CT (κ : A.St) (g cd : Dg) (p : c.F) (C : Prop) : Prop := ∃ ms, c.Cut A E Q κ cd ms ∧ p = c.fp g ms ∧ (C → ∀ y ∈ ms, c.Item E Q y)
/-- the fingerprint lemma's conclusion, for all coins that the log holds (gp = any further words of gam's input) -/
def Ax : Prop := ∀ κ L h cm gp g ms, κ ∈ A.tops → L.length ≤ c.N → Is E Q c.ln (flat L) h → Is E Q (c.nm 768) (h.l ++ cm.l ++ gp) g →
  c.Cut A E Q κ cm ms → c.fp g L = c.fp g ms → L.Perm ms
/-- a top in Com form, with key and shift kw -/
def CK (κ : A.St) (g cm : Dg) (p : c.F) (kw : List Dg) : Prop := ∃ ψ mc, c.ψ = some ψ ∧ kw.length = 4 ∧ Is E Q (c.nm 512) mc cm ∧ c.CT A E Q κ g (ψ kw (gd mc)) p True
def AxK : Prop := ∀ ψ κ L h cm kw gp mc g ms, c.ψ = some ψ → κ ∈ A.tops → L.length ≤ c.N → Is E Q c.ln (flat L) h → kw.length = 4 → Is E Q (c.nm 768) (h.l ++ cm.l ++ (flat kw ++ gp)) g →
  Is E Q (c.nm 512) mc cm → c.Cut A E Q κ (ψ kw (gd mc)) ms → c.fp g L = c.fp g ms → L.Perm ms
/-- a true statement of a top: (gam, Cm, product), and (key, shift) under the derived-pointer option -/
def Top (κ : A.St) (S : List Dg) : Prop := ∃ g cm p kw, S = g :: cm :: p :: kw ∧ (kw = [] ∧ c.CT A E Q κ g cm (c.φ p) True ∨ c.CK A E Q κ g cm (c.φ p) kw)
variable {c A E Q}
theorem CutN.len (o : A.OK) : ∀ {n κ cd ms}, c.CutN A E Q n κ cd ms → ms.length ≤ A.sz κ
  | _ + 1, _, _, _, ⟨_, _, _, f, e⟩ => e ▸ o.sz _ _ _ (f.imp fun _ _ h => CutN.len o h.2)
theorem Cut.mk (o : A.OK) {κ m d mss} (i : Is E Q (c.nm (A.t κ)) m d) (f : List.Forall₂ (fun p u => 4 * p.2 + 4 ≤ m.length ∧ c.Cut A E Q p.1 (half (gd m) p.2) u) (A.ch κ (gd m)) mss) :
    c.Cut A E Q κ d (A.cmb κ (gd m) mss)
  | n + 1, l => ⟨m, mss, i, ((List.forall₂_and_left _ _).mpr ⟨o.ch κ _, f⟩).imp fun _ _ h => ⟨h.2.1, h.2.2 n (by have := h.1.1; omega)⟩, rfl⟩
theorem Dig.inv (J : Inj E Q) {t l y} (h : c.Dig E Q (t + 1) y) (i : Is E Q (c.nm (t + 1)) (flat l) y) : ∀ x ∈ l, c.Dig E Q t x := by
  obtain ⟨l', a, b⟩ := h; cases flat_inj (J.inj a.1 i.1 rfl (a.2.symm.trans i.2)); exact b
theorem m_step {t l y} (h : ∀ x ∈ l, c.Dig E Q t x) (i : Is E Q (c.nm (t + 1)) (flat l) y) : c.Dig E Q (t + 1) y := ⟨l, i, h⟩
theorem CT.imp {κ g cd p} {C C' : Prop} (h : c.CT A E Q κ g cd p C) (i : C' → C) : c.CT A E Q κ g cd p C' := Exists.imp (fun _ x => ⟨x.1, x.2.1, x.2.2 ∘ i⟩) h
/-- a state that concatenates the lists of its children l = (product, condition) -/
theorem join (o : A.OK) {κ g m cd} (i : Is E Q (c.nm (A.t κ)) m cd) (e : ∀ mss, A.cmb κ (gd m) mss = mss.flatten) (l : List (c.F × Prop))
    (h : List.Forall₂ (fun p x => 4 * p.2 + 4 ≤ m.length ∧ c.CT A E Q p.1 g (half (gd m) p.2) x.1 x.2) (A.ch κ (gd m)) l) : c.CT A E Q κ g cd (l.map (·.1)).prod (∀ x ∈ l, x.2) := by
  have : ∃ mss, List.Forall₂ (fun p u => 4 * p.2 + 4 ≤ m.length ∧ c.Cut A E Q p.1 (half (gd m) p.2) u) (A.ch κ (gd m)) mss ∧ (l.map (·.1)).prod = c.fp g mss.flatten ∧
      ((∀ x ∈ l, x.2) → ∀ y ∈ mss.flatten, c.Item E Q y) := by
    generalize A.ch κ (gd m) = u at h
    induction h with
    | nil => exact ⟨[], .nil, rfl, by simp⟩
    | cons x _ ih =>
      rw [List.forall_mem_cons]
      obtain ⟨z, ms, a, b, d⟩ := x; obtain ⟨mss, a', b', d'⟩ := ih
      exact ⟨ms :: mss, .cons ⟨z, a⟩ a', by simp [fp, b, b'], fun k => List.forall_mem_append.mpr ⟨d k.1, d' k.2⟩⟩
  obtain ⟨mss, a, b, d⟩ := this
  exact ⟨_, e mss ▸ Cut.mk o i a, b, d⟩
/-- The block check: every item of the list is true. -/
theorem block (X : c.Ax A E Q) (Y : c.AxK A E Q) {κ L h cm kw gp g q} (p : κ ∈ A.tops) (l : L.length ≤ c.N) (a : Is E Q c.ln (flat L) h) (b : Is E Q (c.nm 768) (h.l ++ cm.l ++ (flat kw ++ gp)) g)
    (e : c.φ q = c.fp g L) (t : c.Top A E Q κ (g :: cm :: q :: kw)) : ∀ y ∈ L, c.Item E Q y := by
  obtain ⟨_, _, _, _, ⟨⟩, ⟨-, ms, u, v, w⟩ | ⟨ψ, mc, x, n, i, ms, u, v, w⟩⟩ := t
  · exact fun y m => w trivial y ((X κ L h cm _ g ms p l a b u (e ▸ v)).subset m)
  · exact fun y m => w trivial y ((Y ψ κ L h cm kw gp mc g ms x p l a n b i u (e ▸ v)).subset m)
theorem Item.fact (J : Inj E Q) {e y : Dg} (h : c.Item E Q y) (i : Is E Q c.ag (SealedCell.aggM c.hd e) y) : ObjE E Q c.r e := by
  obtain ⟨_, e', n, a, b⟩ := h; cases (l_inj (List.append_inj (by simpa only [aggM, List.append_assoc] using J.inj a.1 i.1 rfl (a.2.symm.trans i.2)) (by simp [n])).2).1; exact b
/-- covers: digests over the statements (gam, Cm, product) of tops, then digests of digests -/
def Cov (c : Cfg) (A : Auto) (E : Env) (Q : Qy → Prop) (κ : A.St) : List ℕ → Dg → Prop
  | [], _ => False
  | [t], y => ∃ S, Is E Q (c.nm t) (flat S) y ∧ c.Top A E Q κ S
  | t :: u :: ts, y => ∃ l, Is E Q (c.nm t) (flat l) y ∧ ∀ x ∈ l, Cov c A E Q κ (u :: ts) x
theorem Cov.top (J : Inj E Q) {κ t y} {S} (h : c.Cov A E Q κ [t] y) (i : Is E Q (c.nm t) (flat S) y) : c.Top A E Q κ S := by
  obtain ⟨_, a, b⟩ := h; cases flat_inj (J.inj a.1 i.1 rfl (a.2.symm.trans i.2)); exact b
theorem Cov.down (J : Inj E Q) {κ t u ts l y} (h : c.Cov A E Q κ (t :: u :: ts) y) (i : Is E Q (c.nm t) (flat l) y) : ∀ x ∈ l, c.Cov A E Q κ (u :: ts) x := by
  obtain ⟨_, a, b⟩ := h; cases flat_inj (J.inj a.1 i.1 rfl (a.2.symm.trans i.2)); exact b
/-- one step of the history chain: y = dig(x, dig(D, tau)), D the digest of a true top statement -/
def HStep (c : Cfg) (A : Auto) (E : Env) (Q : Qy → Prop) (κ : A.St) (t : ℕ) (x y : Dg) : Prop :=
  ∃ d τ s : Dg, c.Cov A E Q κ [t] d ∧ Is E Q (c.nm 1536) (d.l ++ τ.l) s ∧ Is E Q (c.nm 1537) (x.l ++ s.l) y
theorem hist_back (J : Inj E Q) {κ t} {x y p s : Dg} (h : Relation.TransGen (c.HStep A E Q κ t) x y) (i : Is E Q (c.nm 1537) (p.l ++ s.l) y) :
    (p = x ∨ Relation.TransGen (c.HStep A E Q κ t) x p) ∧ ∀ d τ : Dg, Is E Q (c.nm 1536) (d.l ++ τ.l) s → c.Cov A E Q κ [t] d := by
  obtain ⟨u, a, d, τ, s', b, k, m⟩ := Relation.TransGen.tail'_iff.mp h
  obtain ⟨rfl, rfl⟩ := l_inj2 (J.inj m.1 i.1 rfl (m.2.symm.trans i.2))
  exact ⟨Relation.reflTransGen_iff_eq_or_transGen.mp a, fun _ _ n => (l_inj2 (J.inj k.1 n.1 rfl (k.2.symm.trans n.2))).1 ▸ b⟩
/-- two lists that are not permutations have equal fingerprints at few points -/
theorem fp_roots {F : Type} [Field F] [DecidableEq F] {a b : List F} (h : ¬ a.Perm b) :
    ∃ S : Finset F, S.card ≤ max a.length b.length ∧ ∀ x, (a.map (x + ·)).prod = (b.map (x + ·)).prod → x ∈ S := by
  let P : List F → Polynomial F := fun l => (((l.map (-·) : List F) : Multiset F).map fun u => Polynomial.X - Polynomial.C u).prod
  have ev : ∀ l x, (P l).eval x = (l.map (x + ·)).prod := fun l x => by
    simp [P, Polynomial.eval_list_prod, Function.comp_def]
  have dg : ∀ l, (P l).natDegree = l.length := fun l => by simp only [P, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; simp
  have ne : P a - P b ≠ 0 := fun e => h (by
    have := congrArg Polynomial.roots (sub_eq_zero.mp e)
    simp only [P, Polynomial.roots_multiset_prod_X_sub_C, Multiset.coe_eq_coe] at this
    simpa [Function.comp_def] using this.map (-·))
  refine ⟨(P a - P b).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (by rw [dg, dg]))), fun x e => ?_⟩
  simp [ne, ev, e]
end Cfg
end TowerProofs
