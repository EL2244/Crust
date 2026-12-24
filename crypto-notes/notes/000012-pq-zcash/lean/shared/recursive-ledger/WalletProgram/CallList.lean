import WalletProgram.RunUniverse
import WalletGames.RecursiveNet
import LedgerRules.BuiltLaneNode
/-! The one list of calls: a run's objects as lists; each discharge names a function from them to calls; off a clash the listed calls are clean. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N}
structure Lst (P : Prog N) where
  (blk : List (Chain N × N.Blk × N.Wit)) (rq : List (Nat × P.Req)) (word : List N.I) (st : List P.St) (msg : List P.Msg) (act : List (Nat × Act N.I))
structure Univ.In (U : Univ P) (Y : Lst P) : Prop where
  (blk : ∀ {c b t}, U.blk c b t → (c, b, t) ∈ Y.blk) (rq : ∀ {p q}, U.rq p q → (p, q) ∈ Y.rq) (word : ∀ {x}, U.word x → x ∈ Y.word)
  (st : ∀ {s}, U.st s → s ∈ Y.st) (msg : ∀ {x}, U.msg x → x ∈ Y.msg) (act : ∀ {i a}, U.act i a → (i, a) ∈ Y.act)
def Lst.of (E : Env N) (ms : List (Move P)) : Lst P := let ws := (range (ms.length + 1)).filterMap (run E <| ms.take ·)
  ⟨ws.flatMap fun w => ms.flatMap fun | .mine p b t => (w.chain p).toList.map (·, b, t) | _ => [], ws.flatMap (·.recs.flatMap fun r => r.who.toList.map (·, r.q)), N.gen :: ms.map (·.co),
    ws.flatMap (·.snaps.map (·.st)), ws.flatMap (·.snaps.flatMap (·.ln.pub.flatMap fun | (_, _, .net _ _ _ x) => [x] | _ => [])), ws.flatMap (·.acts.zipIdx.map Prod.swap)⟩
theorem of_in (E : Env N) (ms : List (Move P)) : (Univ.of E ms).In (.of E ms) := by
  have a {w} (h : ∃ a, a <+: ms ∧ run E a = some w) : w ∈ (range (ms.length + 1)).filterMap (run E <| ms.take ·) :=
    let ⟨l, p, r⟩ := h; mem_filterMap.2 ⟨l.length, mem_range.2 (Nat.lt_succ_of_le p.length_le), by rw [← prefix_iff_eq_take.1 p]; exact r⟩
  refine ⟨fun ⟨_, _, h, m, c⟩ => mem_flatMap.2 ⟨_, a h, mem_flatMap.2 ⟨_, m, mem_map_of_mem (Option.mem_toList.2 c)⟩⟩, fun ⟨_, h, r, m, u, e⟩ => mem_flatMap.2 ⟨_, a h, mem_flatMap.2 ⟨r, m, e ▸ mem_map_of_mem (Option.mem_toList.2 u)⟩⟩,
    fun h => mem_cons.2 (h.imp_right mem_map.2), fun ⟨_, h, m⟩ => mem_flatMap.2 ⟨_, a h, mem_map.2 m⟩, fun ⟨_, h, s, m, _, _, _, _, _, u⟩ => mem_flatMap.2 ⟨_, a h, mem_flatMap.2 ⟨s, m, mem_flatMap.2 ⟨_, u, mem_singleton_self _⟩⟩⟩,
    fun ⟨_, h, m⟩ => mem_flatMap.2 ⟨_, a h, mem_map.2 ⟨(_, _), mem_zipIdx_iff_getElem?.2 m, rfl⟩⟩⟩
namespace OnceLinks
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
/-- calls of the design, history calls, lane calls, others (set, hdr, kg, ask, lkg, ek, kem, lane tags from 256) -/
structure Cs where (D D2 : List (Safe.Call W4) := []) (B : List (_root_.Lane.Cl Nat) := []) (X : List Call := [])
instance : Append Cs := ⟨fun a b => ⟨a.D ++ b.D, a.D2 ++ b.D2, a.B ++ b.B, a.X ++ b.X⟩⟩
structure Cs.Sub (a b : Cs) : Prop where (D : a.D ⊆ b.D) (D2 : a.D2 ⊆ b.D2) (B : a.B ⊆ b.B) (X : a.X ⊆ b.X)
def Cs.join (l : List Cs) : Cs := ⟨l.flatMap (·.D), l.flatMap (·.D2), l.flatMap (·.B), l.flatMap (·.X)⟩
theorem Cs.Sub.of_join {l a b} (h : (join l).Sub b) (m : a ∈ l) : a.Sub b :=
  ⟨fun _ u => h.D (mem_flatMap.2 ⟨a, m, u⟩), fun _ u => h.D2 (mem_flatMap.2 ⟨a, m, u⟩), fun _ u => h.B (mem_flatMap.2 ⟨a, m, u⟩), fun _ u => h.X (mem_flatMap.2 ⟨a, m, u⟩)⟩
theorem Cs.Sub.rfl {a : Cs} : a.Sub a := ⟨Subset.refl _, Subset.refl _, Subset.refl _, Subset.refl _⟩
def Cs.list (a : Cs) : List Call := (a.D ++ a.D2).map (fun x => .pool x.1 x.2) ++ (a.B.map toW).map (fun x => .lane x.1 x.2) ++ a.X
variable (S : Setup)
/-- what each component proves of its list -/
structure Cs.Wf (a : Cs) : Prop where
  (D : ∀ x ∈ a.D, x.1 < 64 ∨ 128 ≤ x.1 ∧ x.1 < 512) (D2 : ∀ x ∈ a.D2, x.1 ≠ DomainTagNumber.nf ∧ (Call.pool x.1 x.2).form S a.list) (B : ∀ x ∈ a.B, x.1 < 296) (X : ∀ x ∈ a.X, x.form S a.list)
/-- no bad event among the calls -/
structure Good (a : Cs) : Prop where
  same : ∀ x ∈ a.list, ∀ y ∈ a.list, ∀ v, x.meet y → x.val S = some v → y.val S = some v → x = y
  big : ∀ x ∈ a.list, x.meet (.lane 0 []) → ∀ v ∈ x.val S, 2 ^ 128 ≤ v.toNat
  kem : ∀ x ∈ a.list, x.fails S = false
  acyc : ∀ l ⊆ a.list, (∀ x ∈ l, ∃ y ∈ l, (y.val S).any x.ins.contains) → l = []
  (nc : NC S.o.H (zero S.o) a.D) (nc2 : NC S.o.H (zero S.o) a.D2) (ncL : NC S.net.H (zero S.o) (a.B.map toW))
variable {S} {a b : Cs}
theorem Cs.pool {x} (m : x ∈ a.D ∨ x ∈ a.D2) : Call.pool x.1 x.2 ∈ a.list := mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_append.2 m)))
theorem Cs.lane {x} (m : x ∈ a.B.map toW) : Call.lane x.1 x.2 ∈ a.list := mem_append_left _ (mem_append_right _ (mem_map_of_mem m))
theorem Cs.Sub.list (h : a.Sub b) : a.list ⊆ b.list := append_subset.2 ⟨append_subset.2 ⟨forall_mem_map.2 fun _ m => Cs.pool ((mem_append.1 m).imp (h.D ·) (h.D2 ·)),
  forall_mem_map.2 fun _ m => Cs.lane (map_subset _ h.B m)⟩, fun _ m => mem_append_right _ (h.X m)⟩
theorem form_mono {l r} (h : l ⊆ r) {x : Call} (f : x.form S l) : x.form S r := by
  cases x <;> try exact f
  swap; · simp only [Call.form, all_eq_true, any_eq_true] at f ⊢; exact fun w m => (f w m).imp fun _ g => ⟨h g.1, g.2⟩
  simp only [Call.form, Bool.and_eq_true] at f ⊢; refine ⟨f.1, ?_⟩; have f := f.2
  iterate 3 (split; · simp_all)
  rename_i u v w; rw [if_neg u, if_neg v, if_neg w] at f; simp only [Bool.or_eq_true] at f ⊢; refine f.imp_right fun f => ?_
  split at f; swap; exact f; simp only [Bool.and_eq_true, any_eq_true] at f ⊢; exact ⟨f.1, f.2.imp fun _ g => ⟨h g.1, g.2⟩⟩
theorem Cs.Wf.join {l} (h : ∀ a ∈ l, Wf S a) : (join l).Wf S :=
  ⟨fun x m => let ⟨a, u, v⟩ := mem_flatMap.1 m; (h a u).D x v, fun x m => let ⟨a, u, v⟩ := mem_flatMap.1 m; ((h a u).D2 x v).imp_right (form_mono (Sub.rfl.of_join u).list),
   fun x m => let ⟨a, u, v⟩ := mem_flatMap.1 m; (h a u).B x v, fun x m => let ⟨a, u, v⟩ := mem_flatMap.1 m; form_mono (Sub.rfl.of_join u).list ((h a u).X x v)⟩
theorem good_of (z : (zero S.o).toNat = 0) (w : a.Wf S) (n : ¬ clash S a.list) : Good S a := by
  have f : a.list.all (·.form S a.list) := all_eq_true.2 fun x m => by
    simp only [Cs.list, mem_append, mem_map] at m; rcases m with (⟨y, u | u, rfl⟩ | ⟨_, ⟨y, u, rfl⟩, rfl⟩) | m
    · have := w.D y u; simp only [Call.form]; rw [if_neg, if_neg, if_neg] <;> simp [DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.ka, DomainTagNumber.record, DomainTagNumber.fin] <;> omega
    · exact (w.D2 y u).2
    · have := w.B y u; exact decide_eq_true (show 216 + y.1 < 512 by omega)
    · exact w.X x m
  have n := not_or.1 fun h => n ⟨f, h⟩; have k := not_or.1 n.2
  have s : ∀ x ∈ a.list, ∀ y ∈ a.list, ∀ v, x.meet y → x.val S = some v → y.val S = some v → x = y := fun x u y v t p q r => Classical.byContradiction fun c => n.1 ⟨x, u, y, v, t, c, p, q, r⟩
  have g : ∀ x ∈ a.list, x.meet (.lane 0 []) → ∀ v ∈ x.val S, 2 ^ 128 ≤ v.toNat := fun x u p v q => Nat.le_of_not_lt fun c => k.1 ⟨x, u, .inl ⟨p, by rw [show x.val S = _ from q]; simpa using c⟩⟩
  have nz {x v} (u : x ∈ a.list) (p) (q : x.val S = some v) : v ≠ zero S.o := fun e => by have := g x u p v q; rw [e, z] at this; omega
  have pr {α β} {x y : α × β} (h : x.1 = y.1 ∧ x.2 = y.2) : x = y := Prod.ext h.1 h.2
  refine ⟨s, g, fun x u => Bool.eq_false_iff.2 fun c => k.1 ⟨x, u, .inr c⟩, fun l u v => Classical.byContradiction fun c => k.2 ⟨l, u, c, v⟩,
    ⟨fun x u y v e => pr (Call.pool.inj (s _ (Cs.pool (.inl u)) _ (Cs.pool (.inl v)) _ ?_ rfl (congrArg some e.symm))), fun x u => nz (Cs.pool (.inl u)) rfl rfl⟩,
    ⟨fun x u y v e => pr (Call.pool.inj (s _ (Cs.pool (.inr u)) _ (Cs.pool (.inr v)) _ ?_ rfl (congrArg some e.symm))), fun x u => nz (Cs.pool (.inr u)) rfl rfl⟩,
    ⟨fun x u y v e => pr (Call.lane.inj (s _ (Cs.lane u) _ (Cs.lane v) _ rfl rfl (congrArg some e.symm))), fun x u => nz (Cs.lane u) rfl rfl⟩⟩
  · have := w.D x u; have := w.D y v; simp [Call.meet, DomainTagNumber.fin]; omega
  · simp [Call.meet, (w.D2 x u).1.symm, (w.D2 y v).1.symm]
/-- The form of a discharge: f lists calls of the run's objects; the law holds on any clean list above them -/
def Gives {P : Prog (net S)} (f : Env (net S) → Lst P → Cs) (Law : Env (net S) → Univ P → Prop) : Prop :=
  (∀ G Y, (f G Y).Wf S) ∧ ∀ G ms a, G.wf → (f G (.of G ms)).Sub a → Good S a → Law G (.of G ms)
theorem Gives.and {P : Prog (net S)} {f g L M} (x : Gives (P := P) f L) (y : Gives g M) : Gives (fun G Y => .join [f G Y, g G Y]) fun G U => L G U ∧ M G U :=
  ⟨fun G Y => .join (by simp [x.1, y.1]), fun G ms a w s k => ⟨x.2 G ms a w (s.of_join (by simp)) k, y.2 G ms a w (s.of_join (by simp)) k⟩⟩
theorem Gives.meets {P : Prog (net S)} {f Law g} (z : (zero S.o).toNat = 0) (x : Gives (P := P) f Law) (h : ∀ E U w, E.wf → Law E U → Play U E w → g ∉ w.alarm) :
    Meets P (fun G ms => (f G (.of G ms)).list) g := meets_of h fun G ms _ w _ _ _ n => x.2 G ms _ w .rfl (good_of z (x.1 ..) n)
end OnceLinks
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.OnceLinks.Gives.meets
