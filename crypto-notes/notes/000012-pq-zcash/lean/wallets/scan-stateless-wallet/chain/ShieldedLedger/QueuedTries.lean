import ShieldedLedger.TermAlgebra
/-! Queued tries: the trie R, facts X and U. -/
namespace ShieldedLedgerModel
open Tm (z H)

abbrev Dig := Tm → Nat → Fin 8

def leafD (ld : Dom) (k1 k2 k3 : Tm) : Tm := H ld (k1 ∥ k2 ∥ k3)
def leaf3 (k1 k2 k3 : Tm) : Tm := leafD .qleaf k1 k2 k3
def leafOf (L : List Tm) : Tm := leaf3 (L.getD 0 z) (L.getD 1 z) (L.getD 2 z)
def Zr : Tm := leafOf []
def node (i : Nat) (c : Fin 8 → Tm) : Tm :=
  H (.qp 3 i) (H (.qp 0 i) (c 0 ∥ c 1 ∥ c 2) ∥ H (.qp 1 i) (c 3 ∥ c 4 ∥ c 5) ∥ H (.qp 2 i) (c 6 ∥ c 7 ∥ z))
def sub (dig : Dig) (i : Nat) (j : Fin 8) (L : List Tm) : List Tm := L.filter (fun k => dig k i = j)

/-- r = R_i(L). -/
inductive Canon (dig : Dig) : Nat → List Tm → Tm → Prop
  | leaf (i L) : L.length ≤ 3 → Canon dig i L (leafOf L)
  | node (i L) (c : Fin 8 → Tm) : 3 < L.length → (∀ j, Canon dig (i+1) (sub dig i j L) (c j)) →
      Canon dig i L (node i c)

/-- Executable R with a depth budget; fits says that the budget was enough. -/
def build (dig : Dig) : Nat → Nat → List Tm → Tm
  | 0, _, L => leafOf L
  | f+1, i, L => if L.length ≤ 3 then leafOf L else node i (fun j => build dig f (i+1) (sub dig i j L))
def fits (dig : Dig) : Nat → Nat → List Tm → Bool
  | 0, _, L => L.length ≤ 3
  | f+1, i, L => L.length ≤ 3 || (List.finRange 8).all (fun j => fits dig f (i+1) (sub dig i j L))

/-- One level of a path: two siblings inside the part, two sibling parts (2 calls). -/
structure Sib where (s1 s2 t1 t2 : Tm)
def ins3 (j : Nat) (x s1 s2 : Tm) : Tm :=
  if j = 0 then x ∥ s1 ∥ s2 else if j = 1 then s1 ∥ x ∥ s2 else s1 ∥ s2 ∥ x
def up (i : Nat) (d : Fin 8) (x : Tm) (w : Sib) : Tm :=
  H (.qp 3 i) (ins3 (d.val / 3) (H (.qp (d.val / 3) i) (ins3 (d.val % 3) x w.s1 w.s2)) w.t1 w.t2)
def climb (dig : Dig) (nf : Tm) : Nat → List Sib → Tm → Tm
  | _, [], x => x
  | i, w :: ws, x => up i (dig nf i) (climb dig nf (i+1) ws x) w
structure Path where
  sibs : List Sib
  (k1 k2 k3 : Tm)
def xCheckD (ld : Dom) (dig : Dig) (c : Nat) (rt nf : Tm) (p : Path) : Bool :=
  climb dig nf c p.sibs (leafD ld p.k1 p.k2 p.k3) = rt ∧ p.k1 ≠ nf ∧ p.k2 ≠ nf ∧ p.k3 ≠ nf
/-- Fact X(rt, nf). -/
def xCheck := xCheckD .qleaf

/-- New subtree at level i: first free slot, or split within m further levels. -/
def put (dig : Dig) (i m : Nat) (nf : Tm) (p : Path) : Option Tm :=
  if p.k1 = z then some (leaf3 nf p.k2 p.k3) else if p.k2 = z then some (leaf3 p.k1 nf p.k3)
  else if p.k3 = z then some (leaf3 p.k1 p.k2 nf)
  else if fits dig m i [p.k1, p.k2, p.k3, nf] then some (build dig m i [p.k1, p.k2, p.k3, nf]) else none
/-- ux = false deletes "X on the running root". -/
def uStep (ux : Bool) (dig : Dig) (c : Nat) (rt nf : Tm) (w : Path × Nat) : Option Tm :=
  if ux → xCheck dig c rt nf w.1 then
    (put dig (c + w.1.sibs.length) w.2 nf w.1).map (climb dig nf c w.1.sibs) else none
/-- Fact U: inserting the keys in order turns rt into the result. -/
def uRun (ux : Bool) (dig : Dig) (c : Nat) : Tm → List Tm → List (Path × Nat) → Option Tm
  | rt, [], [] => some rt
  | rt, k :: ks, w :: ws => (uStep ux dig c rt k w).bind (fun r => uRun ux dig c r ks ws)
  | _, _, _ => none
def kdc : List Tm → Tm
  | [] => z
  | k :: l => H .kd (k ∥ kdc l)

theorem kdc_inj : ∀ {l l' : List Tm}, kdc l = kdc l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [kdc] at h
  | _ :: _, [], h => by simp [kdc] at h
  | x :: l, y :: l', h => by
    simp only [kdc, Tm.H.injEq, Tm.p.injEq, true_and] at h
    rw [h.1, kdc_inj h.2]

theorem fin8 (d : Fin 8) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
  revert d; decide

def setc (c : Fin 8 → Tm) (d : Fin 8) (y : Tm) : Fin 8 → Tm := fun j => if j = d then y else c j

theorem up_node {i d x w c} (h : up i d x w = node i c) :
    x = c d ∧ ∀ y, up i d y w = node i (setc c d y) := by
  have v3 : (3 : Fin 8).val = 3 := rfl
  have v4 : (4 : Fin 8).val = 4 := rfl
  have v5 : (5 : Fin 8).val = 5 := rfl
  have v6 : (6 : Fin 8).val = 6 := rfl
  have v7 : (7 : Fin 8).val = 7 := rfl
  rcases fin8 d with h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;>
    simp [up, node, ins3, setc, v3, v4, v5, v6, v7] at h ⊢ <;> simp [h]

theorem up_ex (i d c) : ∃ w, up i d (c d) w = node i c := by
  let A := H (.qp 0 i) (c 0 ∥ c 1 ∥ c 2)
  let B := H (.qp 1 i) (c 3 ∥ c 4 ∥ c 5)
  let C := H (.qp 2 i) (c 6 ∥ c 7 ∥ z)
  rcases fin8 d with h' | h' | h' | h' | h' | h' | h' | h' <;> subst h'
  · exact ⟨⟨c 1, c 2, B, C⟩, rfl⟩
  · exact ⟨⟨c 0, c 2, B, C⟩, rfl⟩
  · exact ⟨⟨c 0, c 1, B, C⟩, rfl⟩
  · exact ⟨⟨c 4, c 5, A, C⟩, rfl⟩
  · exact ⟨⟨c 3, c 5, A, C⟩, rfl⟩
  · exact ⟨⟨c 3, c 4, A, C⟩, rfl⟩
  · exact ⟨⟨c 7, z, A, B⟩, rfl⟩
  · exact ⟨⟨c 6, z, A, B⟩, rfl⟩

theorem Canon.cases' {dig i L r} (h : Canon dig i L r) :
    (L.length ≤ 3 ∧ r = leafOf L) ∨
    (3 < L.length ∧ ∃ c, r = ShieldedLedgerModel.node i c ∧ ∀ j, Canon dig (i+1) (sub dig i j L) (c j)) := by
  cases h with
  | leaf _ _ h => exact .inl ⟨h, rfl⟩
  | node _ _ c h hc => exact .inr ⟨h, c, rfl, hc⟩

/-- R is a function of the list. -/
theorem Canon.unique {dig i L r} (h : Canon dig i L r) : ∀ {r'}, Canon dig i L r' → r = r' := by
  induction h with
  | leaf i L h => intro r' h'; rcases h'.cases' with ⟨_, e⟩ | ⟨g, _⟩; exact e.symm; omega
  | node i L c h _ ih =>
    intro r' h'
    rcases h'.cases' with ⟨g, _⟩ | ⟨_, c', e, hc'⟩
    · omega
    · rw [e, show c = c' from funext fun j => ih j (hc' j)]

theorem build_canon (dig) : ∀ f i L, fits dig f i L = true → Canon dig i L (build dig f i L)
  | 0, i, L, h => .leaf i L (by simpa [fits] using h)
  | f+1, i, L, h => by
    unfold build
    split
    · exact .leaf i L ‹_›
    · rename_i g
      refine .node i L _ (by omega) fun j => build_canon dig f _ _ ?_
      simp [fits, g] at h
      exact h j

/-- Any two entries of L differ at a digit in [i, N). -/
def Sep (dig : Dig) (i N : Nat) (L : List Tm) : Prop :=
  L.Pairwise (fun x y => ∃ l, i ≤ l ∧ l < N ∧ dig x l ≠ dig y l)

theorem Sep.sub {dig i N L} (j) (h : Sep dig i N L) : Sep dig (i+1) N (sub dig i j L) := by
  unfold Sep ShieldedLedgerModel.sub at *
  have h2 := h.filter (fun k => decide (dig k i = j))
  refine List.Pairwise.imp_of_mem ?_ h2
  intro a b ha hb ⟨l, h1, h2, h3⟩
  simp at ha hb
  refine ⟨l, ?_, h2, h3⟩
  rcases Nat.lt_or_ge i l with g | g
  · exact g
  · have : l = i := by omega
    subst this; exact absurd (ha.2.trans hb.2.symm) h3

theorem sep_fits (dig) : ∀ f i L, Sep dig i (i+f) L → fits dig f i L = true
  | 0, i, L, h => by
    match L, h with
    | [], _ => rfl
    | [_], _ => rfl
    | x :: y :: L, h =>
      obtain ⟨l, h1, h2, _⟩ := (List.pairwise_cons.1 h).1 y (by simp)
      omega
  | f+1, i, L, h => by
    simp only [fits, Bool.or_eq_true, List.all_eq_true]
    refine .inr fun j _ => sep_fits dig f _ _ ?_
    have := h.sub j
    rwa [show i + (f+1) = i + 1 + f by omega] at this

/-- R exists (N = 86 in the parameters used) for separated keys. -/
theorem canon_exists {dig i N L} (hi : i ≤ N) (h : Sep dig i N L) : Canon dig i L (build dig (N - i) i L) :=
  build_canon _ _ _ _ (sep_fits _ _ _ _ (by rwa [show i + (N - i) = N by omega]))

/-- The keys of L that share the n digits of nf from level i. -/
def along (dig : Dig) (nf : Tm) : Nat → Nat → List Tm → List Tm
  | _, 0, L => L
  | i, n+1, L => along dig nf (i+1) n (sub dig i (dig nf i) L)

theorem along_sub {dig nf x} : ∀ {n i L}, x ∈ along dig nf i n L → x ∈ L
  | 0, _, _, h => h
  | _+1, _, _, h => (List.mem_filter.1 (along_sub h)).1
theorem along_self {dig nf} : ∀ {n i L}, nf ∈ L → nf ∈ along dig nf i n L
  | 0, _, _, h => h
  | n+1, i, L, h => along_self (n := n) (i := i+1) (L := sub dig i (dig nf i) L) (List.mem_filter.2 ⟨h, by simp⟩)
theorem sub_snoc (dig i j L nf) :
    sub dig i j (L ++ [nf]) = if j = dig nf i then sub dig i j L ++ [nf] else sub dig i j L := by
  unfold sub
  split
  · rename_i h; simp [List.filter_append, h]
  · rename_i h
    have : ¬ dig nf i = j := fun e => h e.symm
    simp [List.filter_append, this]
theorem along_sep {dig nf N} : ∀ {n i L}, Sep dig i N (L ++ [nf]) → Sep dig (i+n) N (along dig nf i n L ++ [nf])
  | 0, _, _, h => h
  | n+1, i, L, h => by
    have := h.sub (dig nf i)
    rw [sub_snoc, ite_eq_left rfl] at this
    have := along_sep (n := n) this
    rwa [show i + 1 + n = i + (n+1) by omega] at this

/-- A path that hashes to R(L) is the honest path. -/
theorem walk {dig nf k1 k2 k3} : ∀ (ws : List Sib) (i L), Canon dig i L (climb dig nf i ws (leaf3 k1 k2 k3)) →
    (along dig nf i ws.length L).length ≤ 3 ∧ leaf3 k1 k2 k3 = leafOf (along dig nf i ws.length L) ∧
    ∀ y, Canon dig (i + ws.length) (along dig nf i ws.length L ++ [nf]) y →
      Canon dig i (L ++ [nf]) (climb dig nf i ws y)
  | [], i, L, h => by
    rcases h.cases' with ⟨g, e⟩ | ⟨_, c, e, _⟩
    · exact ⟨g, e, fun y hy => hy⟩
    · simp [climb, leaf3, leafD, node] at e
  | w :: ws, i, L, h => by
    rcases h.cases' with ⟨_, e⟩ | ⟨g, c, e, hc⟩
    · simp [climb, leaf3, leafD, leafOf, up] at e
    · obtain ⟨e1, e2⟩ := up_node e
      have h1 := hc (dig nf i)
      rw [← e1] at h1
      obtain ⟨a, b, d⟩ := walk ws (i+1) _ h1
      refine ⟨a, b, fun y hy => ?_⟩
      have := d y (by rwa [show i + 1 + ws.length = i + (w :: ws).length by simp; omega])
      simp only [climb, e2]
      refine .node _ _ _ (by simp; omega) fun j => ?_
      rw [sub_snoc]; unfold setc
      split
      · rename_i e; rw [e]; exact this
      · exact hc j

theorem short {M : List Tm} (h : M.length ≤ 3) :
    M = [] ∨ (∃ a, M = [a]) ∨ (∃ a b, M = [a, b]) ∨ ∃ a b c, M = [a, b, c] := by
  match M, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | [_, _, _], _ => simp
  | _ :: _ :: _ :: _ :: _, h => simp at h

theorem xCheck_sound {dig c L rt nf p} (h : Canon dig c L rt) (x : xCheck dig c rt nf p = true) : nf ∉ L := by
  simp only [xCheck, xCheckD, decide_eq_true_eq] at x
  obtain ⟨e, n1, n2, n3⟩ := x
  subst e
  obtain ⟨a, b, _⟩ := walk p.sibs c L h
  intro hm
  have hm := along_self (dig := dig) (n := p.sibs.length) (i := c) hm
  rcases short a with e | ⟨q1, e⟩ | ⟨q1, q2, e⟩ | ⟨q1, q2, q3, e⟩ <;> rw [e] at hm b <;>
    simp [leafOf, leaf3, leafD] at hm b <;> grind

theorem xCheck_complete {dig c L rt nf} (h : Canon dig c L rt) (hz : nf ≠ z) (hn : nf ∉ L) :
    ∃ p, xCheck dig c rt nf p = true := by
  induction h with
  | leaf i L h =>
    refine ⟨⟨[], L.getD 0 z, L.getD 1 z, L.getD 2 z⟩, ?_⟩
    rcases short h with e | ⟨q1, e⟩ | ⟨q1, q2, e⟩ | ⟨q1, q2, q3, e⟩ <;> subst e <;>
      simp [xCheck, xCheckD, climb, leafOf, leaf3] at hn ⊢ <;> grind
  | node i L c _ _ ih =>
    obtain ⟨p, hp⟩ := ih (dig nf i) (fun m => hn (List.mem_filter.1 m).1)
    obtain ⟨w, hw⟩ := up_ex i (dig nf i) c
    refine ⟨⟨w :: p.sibs, p.k1, p.k2, p.k3⟩, ?_⟩
    simp only [xCheck, xCheckD, decide_eq_true_eq] at hp ⊢
    exact ⟨by simp only [climb, hp.1, hw], hp.2⟩

theorem zr_empty {dig c L} (h : Canon dig c L Zr) (hz : z ∉ L) : L = [] := by
  match L with
  | [] => rfl
  | k :: L =>
    have hk : k ≠ z := fun e => hz (by simp [e])
    exact absurd (by simp) (xCheck_sound (nf := k) (p := ⟨[], z, z, z⟩) h
      (by simp [xCheck, xCheckD, climb, Zr, leafOf, leaf3, hk.symm]))

theorem uStep_sound {dig c L rt nf w r} (h : Canon dig c L rt) (hz : z ∉ L)
    (u : uStep true dig c rt nf w = some r) : nf ∉ L ∧ Canon dig c (L ++ [nf]) r := by
  unfold uStep at u
  split at u
  case isFalse => simp at u
  rename_i x
  have x := x rfl
  refine ⟨xCheck_sound h x, ?_⟩
  simp only [xCheck, xCheckD, decide_eq_true_eq] at x
  obtain ⟨e, -⟩ := x
  subst e
  obtain ⟨a, b, d⟩ := walk w.1.sibs c L h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 u
  apply d
  have hz' : z ∉ along dig nf c w.1.sibs.length L := fun m => hz (along_sub m)
  unfold put at hy
  rcases short a with e | ⟨q1, e⟩ | ⟨q1, q2, e⟩ | ⟨q1, q2, q3, e⟩ <;> rw [e] at hz' b ⊢ <;>
    simp [leafOf, leaf3, leafD] at hz' b <;> obtain ⟨b1, b2, b3⟩ := b <;> rw [b1, b2, b3] at hy
  · simp at hy; subst hy; exact .leaf _ _ (by simp)
  · rw [ite_eq_right (Ne.symm hz')] at hy; simp at hy; subst hy; exact .leaf _ _ (by simp)
  · rw [ite_eq_right (Ne.symm hz'.1), ite_eq_right (Ne.symm hz'.2)] at hy; simp at hy; subst hy; exact .leaf _ _ (by simp)
  · rw [ite_eq_right (Ne.symm hz'.1), ite_eq_right (Ne.symm hz'.2.1), ite_eq_right (Ne.symm hz'.2.2)] at hy
    split at hy
    · simp at hy; subst hy; exact build_canon _ _ _ _ ‹_›
    · simp at hy

theorem uRun_sound {dig c} : ∀ {ks L rt ws r}, Canon dig c L rt → z ∉ L ++ ks →
    uRun true dig c rt ks ws = some r → Canon dig c (L ++ ks) r ∧ ks.Nodup ∧ ∀ k ∈ ks, k ∉ L
  | [], L, rt, [], r, h, _, u => by simp [uRun] at u; subst u; simpa using h
  | [], _, _, _ :: _, _, _, _, u => by simp [uRun] at u
  | _ :: _, _, _, [], _, _, _, u => by simp [uRun] at u
  | k :: ks, L, rt, w :: ws, r, h, hz, u => by
    obtain ⟨r1, u1, u2⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨a, b⟩ := uStep_sound h (fun m => hz (by simp [m])) u1
    obtain ⟨d, e, f⟩ := uRun_sound b (by simpa using hz) u2
    refine ⟨by simpa using d, List.nodup_cons.2 ⟨fun m => f k m (by simp), e⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact a
    · exact fun m => f x hx (by simp [m])

theorem Sep.not_mem {dig i N L k} (h : Sep dig i N (L ++ [k])) : k ∉ L := fun m => by
  obtain ⟨l, _, _, h⟩ := (List.pairwise_append.1 h).2.2 k m k (by simp)
  exact h rfl

theorem Sep.mono {dig i N N' L} (hN : N ≤ N') (h : Sep dig i N L) : Sep dig i N' L :=
  List.Pairwise.imp (fun ⟨l, a, b, c⟩ => ⟨l, a, by omega, c⟩) h

theorem uStep_complete {dig c N L rt nf} (h : Canon dig c L rt) (hz : nf ≠ z)
    (hs : Sep dig c N (L ++ [nf])) : ∃ w r, uStep true dig c rt nf w = some r := by
  obtain ⟨p, hp⟩ := xCheck_complete h hz hs.not_mem
  refine ⟨(p, N), ?_⟩
  have x := hp
  simp only [xCheck, xCheckD, decide_eq_true_eq] at x
  obtain ⟨e, -⟩ := x
  subst e
  obtain ⟨a, b, -⟩ := walk p.sibs c L h
  have hf := sep_fits dig N _ _ ((along_sep (n := p.sibs.length) hs).mono (Nat.le_add_left _ _))
  simp only [uStep, hp, implies_true, ite_true, put]
  rcases short a with e | ⟨q1, e⟩ | ⟨q1, q2, e⟩ | ⟨q1, q2, q3, e⟩ <;> rw [e] at hf b <;>
    simp [leafOf, leaf3, leafD] at b <;> obtain ⟨b1, b2, b3⟩ := b <;> rw [b1, b2, b3] <;>
    (repeat' split) <;> first | exact ⟨_, rfl⟩ | simp_all

theorem uRun_complete {dig c N} : ∀ {ks L rt}, Canon dig c L rt → z ∉ L ++ ks → Sep dig c N (L ++ ks) →
    ∃ ws r, uRun true dig c rt ks ws = some r
  | [], _, rt, _, _, _ => ⟨[], rt, rfl⟩
  | k :: ks, L, rt, h, hz, hs => by
    have e : L ++ k :: ks = (L ++ [k]) ++ ks := by simp
    rw [e] at hs
    obtain ⟨w, r, u⟩ := uStep_complete (nf := k) h (fun e => hz (by simp [e])) (List.pairwise_append.1 hs).1
    obtain ⟨ws, r', u'⟩ := uRun_complete (uStep_sound h (fun m => hz (by simp [m])) u).2 (e ▸ hz) hs
    exact ⟨w :: ws, r', by simp [uRun, u, u']⟩
end ShieldedLedgerModel
