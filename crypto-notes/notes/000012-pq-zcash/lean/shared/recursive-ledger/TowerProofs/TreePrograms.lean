import TowerProofs.ExportSemantics
/-! The programs of the tree (those of Kind) as relations on one client, their types, and the meaning of a node's statement. -/
namespace TowerProofs
open SealedCell TowerField Leaf
/-- y lists the formats among which a hidden word picks (universal form), all of rank rk with k clients -/
inductive Kind (X : Type) | r1 | m (ch : X) | x (ch : X) | s (n : ℕ) | S (n : ℕ) | y (top : Bool) (rk k : ℕ) (chs : List X) | z (ch : X) | j (top : Bool) (ch ch2 : X)
  /-- the top with Cm in Com form -/
  | v (ch : X)
  /-- history: C = one step; B joins the steps of a C node; H joins the intervals of a B node or, if the common word is fd, of an H node -/
  | C (ch : X) | B (ch : X) | H (ch self : X) (fd : Dg)
inductive Ty (X : Type) | dig (t : ℕ) | ct | ck | cs (u : ℕ) | cov (top : X) (ts : List ℕ) | step (top : X) | hist (top : X) (fd : Dg)
structure Regy (X : Type) where
  kind : X → Kind X
  (rank nc sz : X → ℕ)
  ty : X → Ty X
  tops : Finset X
def pairs (l : List (Dg × Dg)) : List Dg := l.flatMap fun x => [x.1, x.2]
def trips (l : List (Dg × Dg × Dg)) : List Dg := l.flatMap fun x => [x.1, x.2.1, x.2.2]
theorem pairs_inj : ∀ {a b}, pairs a = pairs b → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h; rw [h.1, h.2.1, pairs_inj h.2.2]
theorem trips_inj : ∀ {a b}, trips a = trips b → a = b
  | [], [], _ => rfl
  | (_, _, _) :: _, (_, _, _) :: _, h => by simp only [trips, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h; rw [h.1, h.2.1, h.2.2.1, trips_inj h.2.2.2]
/-- 32-byte units that hold the bits of k children; the live members of a list of k -/
def _root_.Leaf.hb (k : ℕ) : ℕ := if k = 1 then 0 else ((k + 127) / 128 + 1) / 2
def live {α : Type} (b : ℕ → K) (l : List α) : List α := if l.length = 1 then l else sel b 0 l
theorem sel_congr {α : Type} {b b' : ℕ → K} : ∀ i (l : List α), (∀ j < i + l.length, b (j / 64) = b' (j / 64)) → sel b i l = sel b' i l
  | _, [], _ => rfl
  | i, y :: l, h => by simp only [sel, h i (by simp), sel_congr (i + 1) l fun j a => h j (by simp; omega)]
theorem live_sub {α : Type} (b) (l : List α) : (live b l).Sublist l := by unfold live; split; exacts [.refl _, sel_sub _ _ _]
theorem live_map {α β : Type} (f : α → β) (b) (l : List α) : live b (l.map f) = (live b l).map f := by unfold live; rw [List.length_map, sel_map]; split <;> rfl
theorem live_rel {α β : Type} {R : α → β → Prop} (b) {l l'} (h : List.Forall₂ R l l') : List.Forall₂ R (live b l) (live b l') := by
  unfold live; rw [h.length_eq]; split; exacts [h, sel_rel b h 0]
theorem flat_len (l : List Dg) : (flat l).length = 4 * l.length := by induction l <;> simp_all [flat, D.l]; omega
theorem gd_right (a b : List K) : (fun i => gd (a ++ b) (a.length + i)) = gd b := funext fun i => by simp [gd, List.getD, List.getElem?_append_right]
theorem flatten_le {β : Type} {f : β → ℕ} {n} {l : List β} {mss : List (List Dg)} (h : List.Forall₂ (fun p (ms : List Dg) => ms.length ≤ f p) l mss) (k : ∀ p ∈ l, f p ≤ n) :
    mss.flatten.length ≤ l.length * n := by
  induction h with
  | nil => simp
  | cons a _ ih => have := k _ (.head _); have := ih fun p m => k p (.tail _ m); simp only [List.flatten_cons, List.length_append, List.length_cons]; nlinarith
inductive St (X : Type) | cm (f : X) | mid (f : X) | lst (n : ℕ) | two (n : ℕ)
namespace Regy
variable {X : Type} (R : Regy X) (c : Cfg) (Is : String → List K → Dg → Prop) (Kid : X → List Dg → Prop) (Lf : Dg → Prop)
def top : Kind X → Bool | .y t .. | .j t .. => t | _ => false
def st (f : X) : St X := if top (R.kind f) then .cm f else .mid f
/-- a cut over a list, or a fold (rank, number, formats of the children) -/
def shape : Kind X → St X ⊕ ℕ × ℕ × List X
  | .x ch => .inl (.lst (R.nc ch))
  | .s n => .inl (.lst n)
  | .S n => .inl (.two n)
  | .y _ rk k chs => .inr (rk, k, chs)
  | .z ch | .j _ ch _ | .v ch => .inr (R.rank ch, R.nc ch, [ch])
  | _ => .inr (0, 0, [])
def size : St X → ℕ | .cm f | .mid f => R.sz f | .lst n => n | .two n => 15 * n
open Classical in
@[reducible] noncomputable def auto : Auto where
  St := St X
  t | .cm _ => 512 | .mid f => 256 + (R.shape (R.kind f)).elim (fun _ => 0) (·.1) | .lst _ => 1 | .two _ => 2
  ch κ m := match κ with
    | .cm f => [(.mid f, 0)]
    | .mid f => (R.shape (R.kind f)).elim (fun u => [(u, 0)]) fun p =>
        (live (fun i => m (4 * (hb p.2.1 + p.2.1) + i)) p.2.2).head?.toList.flatMap fun ch => live m ((List.range' (hb p.2.1) p.2.1).map (R.st ch, ·))
    | .lst _ => []
    | .two n => (List.range' 0 15).map (.lst n, ·)
  cmb κ m mss := match κ with
    | .mid f => (R.shape (R.kind f)).elim (fun _ => sel (fun i => m (4 + i)) 0 mss.flatten) fun _ => mss.flatten
    | .lst n => (List.range' 0 n).map (half m)
    | _ => mss.flatten
  ht | .cm f => 2 * R.rank f + 3 | .mid f => 2 * R.rank f + 2 | .lst _ => 0 | .two _ => 1
  sz := R.size
  tops := R.tops.image R.st
def fin (top : Bool) (d cd : Dg) : Prop := if top then ∃ salt, Is (c.nm 512) (d.l ++ salt) cd else cd = d
/-- the fold of y, z, j over children (cd, product): bit words bw, class word sw -/
def Fold (rk : ℕ) (chs : List X) (ch : X) (l : List (Dg × Dg)) (d p : Dg) : Prop := ∃ bw sw, bw.length = 4 * hb l.length ∧ live (gd sw) chs = [ch] ∧
  Is (c.nm (256 + rk)) (bw ++ flat (l.map (·.1)) ++ sw) d ∧ c.φ p = ((live (gd bw) l).map fun x => c.φ x.2).prod
/-- live intervals are joined end to start -/
inductive Joins : Dg → List (Dg × Dg) → Dg → Prop
  | nil {b} : Joins b [] b
  | skip {b x l e} : Joins b l e → Joins b (x :: l) e
  | take {b u l e} : Joins u l e → Joins b ((b, u) :: l) e
def CutP (g d : Dg) (S : List Dg) (cd p : Dg) : Prop := ∃ b, Is (c.nm 256) (d.l ++ b) cd ∧ c.φ p = c.fp g (sel (gd b) 0 S)
/-- One client: g = the common word, own = its public words. Is = a hash was evaluated; Kid = a child is accepted on a statement; Lf = a leaf is accepted. -/
def Client (g : Dg) (own : List Dg) : Kind X → Prop
  | .r1 => ∃ y, own = [y] ∧ Lf y
  | .m ch => ∃ S d, Kid ch S ∧ Is (c.nm (R.rank ch)) (flat S) d ∧ own = [d]
  | .x ch => ∃ S d cd p, Kid ch S ∧ S.length = R.nc ch ∧ Is (c.nm (R.rank ch)) (flat S) d ∧ CutP c Is g d S cd p ∧ own = [cd, p]
  | .s n => ∃ S d cd p, S.length = n ∧ Is (c.nm 1) (flat S) d ∧ CutP c Is g d S cd p ∧ own = [d, cd, p]
  | .S n => ∃ (L : List (List Dg × Dg)) (e d cd p : Dg), L.length = 15 ∧ (∀ x ∈ L, x.1.length = n ∧ Is (c.nm 1) (flat x.1) x.2) ∧ Is (c.nm 2) (flat (L.map (·.2) ++ [e])) d ∧
      CutP c Is g d (L.map (·.1)).flatten cd p ∧ own = [d, cd, p]
  | .y top rk k chs => ∃ ch l d cd p, Kid ch (g :: pairs l) ∧ l.length = k ∧ Fold c Is rk chs ch l d p ∧ fin c Is top d cd ∧ own = [cd, p]
  | .z ch => ∃ l d cd p, Kid ch (g :: trips l) ∧ l.length = R.nc ch ∧ Is (c.nm (R.rank ch - 15)) (flat (l.map (·.1))) d ∧ Fold c Is (R.rank ch) [ch] ch (l.map (·.2)) cd p ∧ own = [d, cd, p]
  | .j top ch ch2 => ∃ l d cd p, Kid ch (g :: trips l) ∧ Kid ch2 (l.map (·.1)) ∧ l.length = R.nc ch ∧ Fold c Is (R.rank ch) [ch] ch (l.map (·.2)) d p ∧ fin c Is top d cd ∧ own = [cd, p]
  | .v ch => ∃ l d cm p kw mc ψ, Kid ch (g :: pairs l) ∧ l.length = R.nc ch ∧ Fold c Is (R.rank ch) [ch] ch l d p ∧ c.ψ = some ψ ∧ kw.length = 4 ∧ Is (c.nm 512) mc cm ∧
      d = ψ kw (gd mc) ∧ own = cm :: p :: kw
  | .C ch => ∃ (S : List Dg) (d τ s x y : Dg), Kid ch S ∧ Is (c.nm (R.rank ch)) (flat S) d ∧ Is (c.nm 1536) (d.l ++ τ.l) s ∧ Is (c.nm 1537) (x.l ++ s.l) y ∧ own = [x, y]
  | .B ch => ∃ x l e, Kid ch (pairs (x :: l)) ∧ Joins x.2 l e ∧ own = [x.1, e]
  | .H ch self fd => ∃ x l e, (Kid ch (g :: pairs (x :: l)) ∨ (g = fd → Kid self (g :: pairs (x :: l)))) ∧ Joins x.2 l e ∧ own = [x.1, e]
def com (g : Dg) : Kind X → List Dg | .r1 | .m _ | .C _ => [] | _ => [g]
/-- the relation of a node on its statement S -/
def Rel (f : X) (S : List Dg) : Prop := ∃ g owns, S = com g (R.kind f) ++ List.flatten owns ∧ owns.length = R.nc f ∧ ∀ o ∈ owns, R.Client c Is Kid Lf g o (R.kind f)
/-- typing of the format table: a finite check on format numbers -/
def WT (f : X) : Prop := match R.kind f with
  | .r1 => R.ty f = .dig 0
  | .m ch => match R.ty ch with
    | .dig t => R.rank ch = t + 1 ∧ R.ty f = .dig (t + 1)
    | .ct | .ck => R.nc ch = 1 ∧ R.ty f = .cov ch [R.rank ch]
    | .cov u ts => ts ≠ [] ∧ R.ty f = .cov u (R.rank ch :: ts)
    | _ => False
  | .x ch => R.ty ch = .dig 0 ∧ R.rank ch = 1 ∧ R.ty f = .ct
  | .s _ => R.ty f = .cs 1
  | .S _ => R.ty f = .cs 2
  | .y _ _ _ chs => (∀ ch ∈ chs, R.ty ch = .ct) ∧ R.ty f = .ct
  | .z ch => ∃ u, R.ty ch = .cs u ∧ R.rank ch - 15 = u + 1 ∧ R.ty f = .cs (u + 1)
  | .j _ ch ch2 => ∃ u, R.ty ch = .cs u ∧ R.ty ch2 = .dig u ∧ R.ty f = .ct
  | .v ch => R.ty ch = .ct ∧ R.nc f = 1 ∧ R.ty f = .ck
  | .C ch => (R.ty ch = .ct ∨ R.ty ch = .ck) ∧ R.nc ch = 1 ∧ R.ty f = .step ch
  | .B ch => ∃ u fd, R.ty ch = .step u ∧ R.ty f = .hist u fd
  | .H ch self fd => ∃ u, R.ty ch = .hist u fd ∧ R.ty self = .hist u fd ∧ R.ty f = .hist u fd
/-- ranks fall, sizes add up -/
def WS (f : X) : Prop := 0 < R.rank f ∧ R.rank f < 256 ∧ (R.shape (R.kind f)).elim (fun u => R.size u ≤ R.sz f) fun p => p.1 < R.rank f ∧ ∀ ch ∈ p.2.2, R.rank ch = p.1 ∧ p.2.1 * R.sz ch ≤ R.sz f
theorem st_cases (f) : R.st f = .cm f ∨ R.st f = .mid f := by unfold st; split <;> simp
theorem shape_inl {k u} (h : R.shape k = .inl u) : ∃ n, u = .lst n ∨ u = .two n := by cases k <;> cases h <;> simp
theorem auto_ok (w : ∀ f, R.WS f) : R.auto.OK where
  ch κ m p h := by
    have tm : ∀ f, R.auto.t (.mid f) < 256 + R.rank f := fun f => by
      have := w f; unfold WS at this; simp only; cases e : R.shape (R.kind f) <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at this ⊢ <;> omega
    cases κ with
    | cm f => cases List.mem_singleton.mp h; have := tm f; have := (w f).2.1; exact ⟨Nat.lt_succ_self _, by simp only at *; omega⟩
    | lst => cases h
    | two => obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp
    | mid f =>
      have a := (w f).2.2
      simp only at h ⊢
      cases e : R.shape (R.kind f) <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at a h ⊢
      · cases List.mem_singleton.mp h; obtain ⟨n, rfl | rfl⟩ := R.shape_inl e <;> simp
      · obtain ⟨ch, m1, m2⟩ := List.mem_flatMap.mp h
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ((live_sub _ _).subset m2)
        have r := (a.2 ch ((live_sub _ _).subset (List.mem_of_mem_head? (Option.mem_toList.mp m1)))).1
        have := tm ch; have := (w ch).2.1
        rcases R.st_cases ch with e | e <;> rw [e] <;> simp only at * <;> omega
  sz κ m mss h := by
    cases κ with
    | cm f => simpa [size] using flatten_le (n := R.sz f) h (by simp [size])
    | lst => simp [size]
    | two n => simpa [size] using flatten_le (n := n) h (by simp [size])
    | mid f =>
      have a := (w f).2.2
      simp only at h ⊢
      cases e : R.shape (R.kind f) <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at a h ⊢
      · exact (sel_sub _ _ _).length_le.trans (by simpa [size] using flatten_le (n := R.sz f) h (by simpa using a))
      · rename_i p
        cases k : (live (fun i => m (4 * (hb p.2.1 + p.2.1) + i)) p.2.2).head? <;> simp only [k, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
        · cases h; exact Nat.zero_le _
        · rename_i ch
          refine (flatten_le (n := R.sz ch) h fun q x => ?_).trans ((Nat.mul_le_mul_right _ ((live_sub _ _).length_le.trans (by simp))).trans (a.2 ch ((live_sub _ _).subset (List.mem_of_mem_head? k))).2)
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ((live_sub _ _).subset x)
          unfold st; split <;> rfl
def MeanT (E : Env) (Q : Qy → Prop) (f : X) (S : List Dg) : Ty X → Prop
  | .dig t => ∀ y ∈ S, c.Dig E Q t y
  | .cov u ts => ∀ y ∈ S, c.Cov R.auto E Q (R.st u) ts y
  | .ct => ∃ g l, S = g :: pairs l ∧ l.length = R.nc f ∧ ∀ x ∈ l, c.CT R.auto E Q (R.st f) g x.1 (c.φ x.2) True
  | .cs u => ∃ g l, S = g :: trips l ∧ ∀ x ∈ l, c.CT R.auto E Q (R.st f) g x.2.1 (c.φ x.2.2) (c.Dig E Q u x.1)
  | .ck => c.Top R.auto E Q (R.st f) S
  | .step u => ∃ l, S = pairs l ∧ ∀ x ∈ l, Relation.TransGen (c.HStep R.auto E Q (R.st u) (R.rank u)) x.1 x.2
  | .hist u fd => ∃ g l, S = g :: pairs l ∧ (g = fd → ∀ x ∈ l, Relation.TransGen (c.HStep R.auto E Q (R.st u) (R.rank u)) x.1 x.2)
theorem Joins.trans {r : Dg → Dg → Prop} {a b l e} (h : Joins b l e) (s : Relation.TransGen r a b) (k : ∀ x ∈ l, Relation.TransGen r x.1 x.2) : Relation.TransGen r a e := by
  induction h with
  | nil => exact s
  | skip _ ih => exact ih s fun x m => k x (.tail _ m)
  | take _ ih => exact ih (s.trans (k _ (.head _))) fun x m => k x (.tail _ m)
def Mean (f : X) (S : List Dg) (E : Env) (Q : Qy → Prop) : Prop := R.MeanT c E Q f S (R.ty f)
theorem Mean.top {R : Regy X} {c f E Q S} (h : R.Mean c f S E Q) (t : R.ty f = .ct ∨ R.ty f = .ck) (n : R.nc f = 1) : c.Top R.auto E Q (R.st f) S := by
  unfold Mean at h; rcases t with t | t <;> rw [t] at h
  · obtain ⟨g, l, rfl, u, v⟩ := h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (u.trans n)
    exact ⟨g, x.1, x.2, [], rfl, .inl ⟨rfl, v x (.head _)⟩⟩
  · exact h
theorem gather {α : Type} {e : α → List Dg} {P : α → Prop} : ∀ owns : List (List Dg), (∀ o ∈ owns, ∃ a, o = e a ∧ P a) → ∃ l : List α, owns.flatten = l.flatMap e ∧ l.length = owns.length ∧ ∀ a ∈ l, P a
  | [], _ => ⟨[], rfl, rfl, by simp⟩
  | o :: t, h => by
    obtain ⟨a, rfl, p⟩ := h o (.head _); obtain ⟨l, u, v, w⟩ := gather t fun o m => h o (.tail _ m)
    exact ⟨a :: l, by simp [u], by simp [v], List.forall_mem_cons.mpr ⟨p, w⟩⟩
variable {R c Is Kid Lf} {E : Env} {Q : Qy → Prop} (o : R.auto.OK) (hI : ∀ d m y, Is d m y → Cfg.Is E Q d m y)
include o
theorem cut_lst {S d} (i : Cfg.Is E Q (c.nm 1) (flat S) d) : c.Cut R.auto E Q (.lst S.length) d S := by
  have := Cfg.Cut.mk o (κ := .lst S.length) i .nil
  have e : (List.range' 0 S.length).map (half (gd (flat S))) = S := by
    have := half_flat (r := []) S [] 0 rfl
    rw [List.nil_append, List.append_nil] at this
    exact List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.mpr (this.imp fun _ _ h => h.2))
  simpa only [e] using this
include hI
theorem cut_ct {f u g d S cd p} {C : Prop} (e : R.shape (R.kind f) = .inl u) (a : c.Cut R.auto E Q u d S) (h : CutP c Is g d S cd p) (t : C → ∀ y ∈ S, c.Item E Q y) :
    c.CT R.auto E Q (.mid f) g cd (c.φ p) C := by
  obtain ⟨b, i, q⟩ := h
  have := Cfg.Cut.mk o (κ := .mid f) (mss := [S]) (m := d.l ++ b) (d := cd) (by simp only [e]; exact hI _ _ _ i) (by simp only [e]; exact .cons ⟨by simp [D.l], a⟩ .nil)
  simp only [e, Sum.elim_inl, List.flatten_singleton, show (fun i => gd (d.l ++ b) (4 + i)) = gd b from gd_right d.l b] at this
  exact ⟨_, this, q, fun k y m => t k y ((sel_sub _ _ _).subset m)⟩
theorem fold_ct {f rk chs ch g d p} {α : Type} (l : List α) (v : α → Dg × Dg) (C : α → Prop) (e : R.shape (R.kind f) = .inr (rk, l.length, chs))
    (h : Fold c Is rk chs ch (l.map v) d p) (a : ∀ x ∈ l, c.CT R.auto E Q (R.st ch) g (v x).1 (c.φ (v x).2) (C x)) : c.CT R.auto E Q (.mid f) g d (c.φ p) (∀ x ∈ l, C x) := by
  obtain ⟨bw, sw, n, s, i, q⟩ := h
  rw [List.length_map] at n
  have lv : ∀ {β : Type} (u : List β), u.length = l.length → live (gd (bw ++ flat ((l.map v).map (·.1)) ++ sw)) u = live (gd bw) u := fun u k => by
    unfold live; split
    · rfl
    · refine sel_congr _ _ fun j a => ?_
      have : j / 64 < bw.length := by rw [n, hb, if_neg (k ▸ ‹_›)]; omega
      simp [gd, List.getD, List.getElem?_append_left this]
  have := Cfg.join o (κ := .mid f) (g := g) (cd := d) (by simp only [e]; exact hI _ _ _ i) (fun _ => by simp only [e]; rfl) (live (gd bw) (l.map fun x => (c.φ (v x).2, C x))) (by
    have k := gd_right (bw ++ flat ((l.map v).map (·.1))) sw
    rw [List.length_append, n, flat_len, ← mul_add, List.length_map, List.length_map] at k
    simp only [e, Sum.elim_inr, k, s, List.head?_cons, Option.toList, List.flatMap_singleton]
    rw [lv _ (by simp)]
    have z := half_flat (r := sw) ((l.map v).map (·.1)) bw _ n
    rw [List.length_map, List.length_map] at z
    generalize bw ++ flat ((l.map v).map (·.1)) ++ sw = m at z
    rw [List.map_map, List.forall₂_map_right_iff] at z
    refine live_rel _ (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_))
    exact ((List.forall₂_and_left _ _).mpr ⟨a, z.flip⟩).flip.imp fun _ _ h => ⟨h.2.1, h.2.2 ▸ h.1⟩)
  rw [live_map, List.map_map] at this q
  exact q ▸ this.imp fun k => List.forall_mem_map.mpr fun x m => k x ((live_sub _ _).subset m)
theorem fin_ct {f g d cd p} (h : fin c Is (top (R.kind f)) d cd) (t : c.CT R.auto E Q (.mid f) g d p True) : c.CT R.auto E Q (R.st f) g cd p True := by
  unfold st fin at *; split_ifs at h ⊢
  · obtain ⟨s, i⟩ := h
    simpa using (Cfg.join o (κ := .cm f) (hI _ _ _ i) (fun _ => rfl) [(p, True)] (.cons ⟨by simp [D.l], t⟩ .nil)).imp (C' := True) (by simp)
  · exact h ▸ t
/-- every program passes the meaning up -/
theorem mean_step (J : Inj E Q) (hK : ∀ ch S, Kid ch S → R.Mean c ch S E Q) (hL : ∀ y, Lf y → c.Item E Q y)
    {f S} (w : R.WT f) (h : R.Rel c Is Kid Lf f S) : R.Mean c f S E Q := by
  obtain ⟨g, owns, rfl, n, h⟩ := h
  have one : ∀ {P : Dg → Prop}, (∀ o ∈ owns, ∃ a, o = [a] ∧ P a) → ∀ y ∈ [] ++ owns.flatten, P y := fun h y m => by
    obtain ⟨l, u, -, v⟩ := gather owns h; exact v y (by simpa [u] using m)
  have two : (∀ o ∈ owns, ∃ a : Dg × Dg, o = [a.1, a.2] ∧ c.CT R.auto E Q (R.st f) g a.1 (c.φ a.2) True) → R.MeanT c E Q f ([g] ++ owns.flatten) .ct := fun h =>
    have ⟨l, u, v, x⟩ := gather owns h; ⟨g, l, congrArg _ u, v.trans n, x⟩
  have three : ∀ {t}, (∀ o ∈ owns, ∃ a : Dg × Dg × Dg, o = [a.1, a.2.1, a.2.2] ∧ c.CT R.auto E Q (R.st f) g a.2.1 (c.φ a.2.2) (c.Dig E Q t a.1)) →
      R.MeanT c E Q f ([g] ++ owns.flatten) (.cs t) := fun h => have ⟨l, u, _, x⟩ := gather owns h; ⟨g, l, congrArg _ u, x⟩
  have sm : top (R.kind f) = false → R.st f = .mid f := fun e => by simp [st, e]
  have fc := @fin_ct X R c Is E Q o hI f g
  unfold WT at w; unfold Mean at hK ⊢
  cases k : R.kind f <;> have sh := congrArg R.shape k <;> rw [k] at w h sm fc <;> simp only [Client] at w h
  · rw [w]; exact one fun o m => (h o m).imp fun _ x => ⟨x.1, hL _ x.2⟩
  · rename_i ch
    cases t : R.ty ch <;> rw [t] at w <;> simp only at w
    all_goals rw [w.2]; refine one fun o m => ?_; obtain ⟨S, d, a, b, e⟩ := h o m; have a0 := hK _ _ a; have a := a0; rw [t] at a; refine ⟨d, e, ?_⟩
    · exact Cfg.m_step a (w.1 ▸ hI _ _ _ b)
    · exact ⟨S, hI _ _ _ b, Mean.top a0 (.inl t) w.1⟩
    · exact ⟨S, hI _ _ _ b, a⟩
    · obtain ⟨u, ts, rfl⟩ := List.exists_cons_of_ne_nil w.1
      exact ⟨S, hI _ _ _ b, a⟩
  · rw [w.2.2]; refine two fun u m => ?_
    obtain ⟨S, d, cd, p, a, l, i1, i2, e⟩ := h u m
    have a := hK _ _ a; rw [w.1] at a; rw [w.2.1] at i1
    exact ⟨(cd, p), e, sm rfl ▸ cut_ct o hI sh (l ▸ cut_lst o (hI _ _ _ i1)) i2 fun _ => a⟩
  · rw [w]; refine three fun u m => ?_
    obtain ⟨S, d, cd, p, l, i1, i2, e⟩ := h u m
    exact ⟨(d, cd, p), e, sm rfl ▸ cut_ct o hI sh (l ▸ cut_lst o (hI _ _ _ i1)) i2 fun x => x.inv J (hI _ _ _ i1)⟩
  · rename_i n'
    rw [w]; refine three fun u m => ?_
    obtain ⟨L, e', d, cd, p, l, a, i1, i2, e⟩ := h u m
    refine ⟨(d, cd, p), e, sm rfl ▸ cut_ct o hI sh (Cfg.Cut.mk o (κ := .two n') (hI _ _ _ i1) ?_) i2 fun x y m => ?_⟩
    · have z := half_flat (r := e'.l) (L.map (·.2)) [] 0 rfl
      rw [List.length_map, l, show [] ++ flat (L.map (·.2)) ++ e'.l = flat (L.map (·.2) ++ [e']) by simp [flat], List.forall₂_map_right_iff] at z
      refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact ((List.forall₂_and_left _ _).mpr ⟨a, z.flip⟩).flip.imp fun _ _ h => ⟨h.2.1, h.2.2 ▸ h.1.1 ▸ cut_lst o (hI _ _ _ h.1.2)⟩
    · obtain ⟨_, m1, m2⟩ := List.mem_flatten.mp m; obtain ⟨q, m3, rfl⟩ := List.mem_map.mp m1
      exact (x.inv J (hI _ _ _ i1) _ (List.mem_append_left _ (List.mem_map_of_mem m3))).inv J (hI _ _ _ (a q m3).2) y m2
  · rw [w.2]; refine two fun u m => ?_
    obtain ⟨ch, l, d, cd, p, a, rfl, i1, i2, e⟩ := h u m
    have a := hK _ _ a
    rw [w.1 ch ((live_sub _ _).subset (by rw [i1.choose_spec.choose_spec.2.1]; exact .head _))] at a; obtain ⟨g', l', q, -, a⟩ := a
    obtain ⟨rfl, q'⟩ := List.cons.inj q; cases pairs_inj q'
    exact ⟨(cd, p), e, fc i2 ((fold_ct o hI l id (fun _ => True) sh (by simpa using i1) a).imp fun _ _ _ => trivial)⟩
  · obtain ⟨t, t1, r, t2⟩ := w; rw [t2]; refine three fun u m => ?_
    obtain ⟨l, d, cd, p, a, ln, i1, i2, e⟩ := h u m
    have a := hK _ _ a; rw [t1] at a; obtain ⟨g', l', q, a⟩ := a
    obtain ⟨rfl, q'⟩ := List.cons.inj q; cases trips_inj q'
    exact ⟨(d, cd, p), e, sm rfl ▸ (fold_ct o hI l (·.2) _ (ln ▸ sh) i2 a).imp fun x y m => x.inv J (r ▸ hI _ _ _ i1) _ (List.mem_map_of_mem m)⟩
  · obtain ⟨t, t1, t3, t2⟩ := w; rw [t2]; refine two fun u m => ?_
    obtain ⟨l, d, cd, p, a, b, ln, i1, i2, e⟩ := h u m
    have a := hK _ _ a; rw [t1] at a; obtain ⟨g', l', q, a⟩ := a
    have b := hK _ _ b; rw [t3] at b
    obtain ⟨rfl, q'⟩ := List.cons.inj q; cases trips_inj q'
    exact ⟨(cd, p), e, fc i2 ((fold_ct o hI l (·.2) _ (ln ▸ sh) i1 a).imp fun _ x m => b _ (List.mem_map_of_mem m))⟩
  · rw [w.2.2]
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp (n.trans w.2.1)
    obtain ⟨l, d, cm, p, kw, mc, ψ, a, ln, i1, x, y, i2, rfl, rfl⟩ := h u (.head _)
    have a := hK _ _ a; rw [w.1] at a; obtain ⟨g', l', q, -, a⟩ := a
    obtain ⟨rfl, q'⟩ := List.cons.inj q; cases pairs_inj q'
    exact ⟨g, cm, p, kw, by simp [com], .inr ⟨ψ, mc, x, y, hI _ _ _ i2, sm rfl ▸ (fold_ct o hI l id (fun _ => True) (by rw [ln]; exact sh) (by simpa using i1) a).imp fun _ _ _ => trivial⟩⟩
  · rw [w.2.2]
    refine (gather (e := fun x : Dg × Dg => [x.1, x.2]) owns fun u m => ?_).imp fun _ x => ⟨x.1, x.2.2⟩
    obtain ⟨S, d, τ, s, x, y, a, i1, i2, i3, e⟩ := h u m
    exact ⟨(x, y), e, .single ⟨d, τ, s, ⟨S, hI _ _ _ i1, Mean.top (hK _ _ a) w.1 w.2.1⟩, hI _ _ _ i2, hI _ _ _ i3⟩⟩
  · obtain ⟨t, fd, t1, t2⟩ := w; rw [t2]
    refine ⟨g, (gather (e := fun x : Dg × Dg => [x.1, x.2]) owns fun u m => ?_).imp fun _ x => ⟨congrArg _ x.1, fun _ => x.2.2⟩⟩
    obtain ⟨x, l, y, a, i, e⟩ := h u m
    have a := hK _ _ a; rw [t1] at a; obtain ⟨l', q, a⟩ := a; cases pairs_inj q
    exact ⟨(x.1, y), e, i.trans (a _ (.head _)) fun z m => a z (.tail _ m)⟩
  · rename_i fd
    obtain ⟨t, t1, t3, t2⟩ := w; rw [t2]
    refine ⟨g, (gather (e := fun x : Dg × Dg => [x.1, x.2]) (P := fun x => g = fd → _) owns fun u m => ?_).imp fun _ x => ⟨congrArg _ x.1, fun e z m => x.2.2 z m e⟩⟩
    obtain ⟨x, l, y, a, i, e⟩ := h u m
    refine ⟨(x.1, y), e, fun z => ?_⟩
    obtain ⟨g', l', q, a⟩ : R.MeanT c E Q f (g :: pairs (x :: l)) (.hist t fd) := a.elim (fun a => by have := hK _ _ a; rw [t1] at this; exact this) fun a => by have := hK _ _ (a z); rw [t3] at this; exact this
    obtain ⟨rfl, q'⟩ := List.cons.inj q; cases pairs_inj q'
    exact i.trans (a z _ (.head _)) fun y m => a z y (.tail _ m)
end Regy
end TowerProofs
