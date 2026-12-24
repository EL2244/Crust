import SeedRecovery.AcceptFacts
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
/-! The reader (Sync) over an abstract Index: what it holds is true; progress for a true server is sync_reaches, elsewhere. kappa: cuts; phi: the feed of a unit; alpha: the answer for a row. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver
variable {W κ φ α : Type} [DecidableEq W] [DecidableEq κ]
structure Rdr (W κ φ α : Type) where
  u : Nat
  root : φ → W
  test : Nat → W → φ → Bool           -- unit k above the root held
  list : φ → List κ
  opn : Nat → φ → α → Option (Rw W)   -- the pieces climb into unit k
  mt : φ → Rw W → κ → Bool            -- the cut is the one listed
  (pd po : φ → κ → Bool)
  pn : φ → W → κ → Bool
  off : Nat → Bool := fun _ => false
/-- a class, held under the root of its unit -/
structure Held (W κ : Type) where
  k : Nat
  R : W
  c : κ
  rows : List (Rw W)
structure Cache (W κ : Type) where
  k : Nat                 -- cursor a = k u
  R : W
  old : List (Nat × W)
  log : List (Ev W)
  held : List (Held W κ)
def Rw.le (a b : Rw W) : Prop := ¬ b.lt a
instance : DecidableRel (Rw.le (W := W)) := fun _ _ => by unfold Rw.le Rw.lt; infer_instance
def srt (l : List (Rw W)) : List (Rw W) := l.dedup.insertionSort Rw.le
variable (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (au vr : W) (I : Rdr W κ φ α)
namespace Rdr
def chain : Nat → W → List φ → Bool
  | _, _, [] => true | k, R, f :: r => I.test k R f && chain (k + 1) (I.root f) r
def on (H : List (Held W κ)) (y : φ × Nat) : List (Held W κ) := H.filter fun h => h.k == y.2 && (I.off 42 || h.R == I.root y.1)
def live (H : List (Held W κ)) (y : φ × Nat) : List (Rw W) := (I.on H y).flatMap (·.rows)
def has (H : List (Held W κ)) (y : φ × Nat) (c : κ) : Bool := (I.on H y).any (·.c == c)
def slot (y : φ × Nat) (c : κ) (a : α) : Option (Rw W) := (I.opn y.2 y.1 a).filter fun ρ => I.mt y.1 ρ c && y.2 * I.u ≤ ρ.t && ρ.t < (y.2 + 1) * I.u
/-- a class (unit j of the pass, cut c) with its answers -/
def ask (us : List (φ × Nat)) (q : Nat × κ × List α) : Option (Held W κ) := do
  let y ← us[q.1]?; let rs ← q.2.2.mapM (I.slot y q.2.1)
  guard ((I.list y.1).contains q.2.1 && (I.off 40 || rs.length == (I.list y.1).count q.2.1)); pure ⟨y.2, I.root y.1, q.2.1, rs⟩
/-- one trip: any classes, any pads; none = alarm -/
def trip (s : Cache W κ) (fs : List φ) (qs : List (Nat × κ × List α)) (pads : List (Nat × κ × α)) : Option (Cache W κ) := do
  let us := fs.zipIdx s.k
  let hs ← qs.mapM (I.ask us); let ps ← pads.mapM fun q => us[q.1]?.bind (I.slot · q.2.1 q.2.2)
  let pl := (hs.flatMap (·.rows) ++ ps).map (·.A)
  guard (I.chain s.k s.R fs && (I.off 41 || pl.Nodup && (us.flatMap (I.live s.held)).all (!pl.contains ·.A)))
  pure { s with held := hs ++ s.held }
def keys (s : Cache W κ) (fs : List φ) : List W := (X.listed s.log (s.k * I.u)).map (·.2) ++
  (((fs.zipIdx s.k).flatMap (I.live s.held)).flatMap (X.fat o P au vr)).filterMap fun c => if I.off 45 then none else c.ch
def need (K : List W) (f : φ) (c : κ) : Bool := I.pd f c || I.po f c || K.any (I.pn f · c)
def adv (s : Cache W κ) (f : φ) : Cache W κ := ⟨s.k + 1, I.root f, (s.k, s.R) :: s.old, X.run o P Hs au vr s.log (srt (I.live s.held (f, s.k))), s.held⟩
/-- replay, once every need is held -/
def close (s : Cache W κ) (fs : List φ) : Option (Cache W κ) :=
  if I.chain s.k s.R fs && (fs.zipIdx s.k).all fun y => (I.list y.1).all fun c => !I.need (I.keys o P X au vr s fs) y.1 c || I.has s.held y c
  then some (fs.foldl (I.adv o P Hs X au vr) s) else none
def back (s : Cache W κ) (y : Nat × W) : Cache W κ := ⟨y.1, y.2, s.old.filter (·.1 ≤ y.1), cutTo (y.1 * I.u) s.log, s.held⟩
/-- what is shown above the cursor -/
def early (s : Cache W κ) (fs : List φ) : List (Ev W) := X.run o P Hs au vr s.log ((fs.zipIdx s.k).flatMap fun y => srt (I.live s.held y))
/-- every snapshot that a reader ever wrote: any feeds and answers whose calls are listed (okF, okA); alarms write nothing -/
inductive Reach (okF : φ → Prop) (okA : φ → α → Prop) (k0 : Nat) (R0 : W) : Cache W κ → Prop
  | init : Reach okF okA k0 R0 ⟨k0, R0, [], [], []⟩
  | trip {s fs qs ps s'} : Reach okF okA k0 R0 s → (∀ f ∈ fs, okF f ∧ ∀ q ∈ qs, ∀ a ∈ q.2.2, okA f a) → I.trip s fs qs ps = some s' → Reach okF okA k0 R0 s'
  | close {s fs s'} : Reach okF okA k0 R0 s → (∀ f ∈ fs, okF f) → I.close o P Hs X au vr s fs = some s' → Reach okF okA k0 R0 s'
  | back {s y} : Reach okF okA k0 R0 s → y ∈ s.old → Reach okF okA k0 R0 (I.back s y)
  | drop {s old held} : Reach okF okA k0 R0 s → old ⊆ s.old → held ⊆ s.held → Reach okF okA k0 R0 { s with old, held }
variable (ch : List (List (Body W))) (rt : Nat → W) (cut : Nat → Rw W → κ) (okF : φ → Prop) (okA : φ → α → Prop)
abbrev unit (k : Nat) : List (Rw W) := X.span o ch (k * I.u) ((k + 1) * I.u)
/-- f is true for unit k of the chain; cut k: the node's cut of a row -/
structure Tru (k : Nat) (f : φ) : Prop where
  list : I.list f ~ (I.unit o X ch k).map (cut k)
  opn : ∀ a ρ, okA f a → I.opn k f a = some ρ → ρ ∈ X.rows o ch
  mt : ∀ ρ ∈ I.unit o X ch k, ∀ c ∈ I.list f, I.mt f ρ c = true ↔ cut k ρ = c
  pass : ∀ ρ ∈ I.unit o X ch k, (X.dOk o vr ρ = true → I.pd f (cut k ρ) = true) ∧ (X.oOk o vr ρ = true → I.po f (cut k ρ) = true) ∧
    ∀ x, X.nOk o x ρ = true → I.pn f x (cut k ρ) = true
/-- if R is a root of the chain, its length holds k units -/
def On (k : Nat) (R : W) : Prop := ∀ h, R = rt h → k * I.u ≤ h
/-- Index: a feed that passes under a root of the chain is true, and the root below it is the chain's -/
structure Index : Prop where
  on : ∀ i, I.off i = false
  test : ∀ k R f h, okF f → I.test k R f = true → I.root f = rt h → (k + 1) * I.u ≤ h ∧ (∃ h', R = rt h') ∧ I.Tru o X vr ch cut okA k f
def Ok1 (log : List (Ev W)) (y : Nat × W) : Prop := ∀ h, y.2 = rt h → cutTo (y.1 * I.u) log = X.Rec o P Hs au vr (ch.take (y.1 * I.u))
structure Inv (s : Cache W κ) : Prop where
  lt : ∀ e ∈ s.log, e.t < s.k * I.u
  ok : ∀ y ∈ (s.k, s.R) :: s.old, y.1 ≤ s.k ∧ I.Ok1 o P Hs X au vr ch rt s.log y
  held : ∀ h ∈ s.held, (∀ ρ ∈ h.rows, h.k * I.u ≤ ρ.t ∧ ρ.t < (h.k + 1) * I.u) ∧
    ((∃ n, h.R = rt n) → ∀ ρ, ρ ∈ h.rows ↔ ρ ∈ I.unit o X ch h.k ∧ cut h.k ρ = h.c)
variable {o P Hs X au vr I ch rt cut okF okA} {s s' : Cache W κ} {fs : List φ}
theorem mem_unit {ρ k} : ρ ∈ I.unit o X ch k ↔ ρ ∈ X.rows o ch ∧ k * I.u ≤ ρ.t ∧ ρ.t < (k + 1) * I.u := by simp [Ver.span]
theorem mapM_mem {α β} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m → ∀ b ∈ m, ∃ a ∈ l, f a = some b
  | [], _, h, _, m => by cases h; cases m
  | a :: l, _, h, b, m => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, x, _, y, rfl⟩ := h
    exact (mem_cons.1 m).elim (fun e => ⟨a, .head _, e ▸ x⟩) fun m => let ⟨c, u, v⟩ := mapM_mem y b m; ⟨c, .tail _ u, v⟩
/-- mu rows of the unit with cut c that differ are the class -/
theorem whole {β} {U rs : List β} {cut : β → κ} {L c} (p : L ~ U.map cut) (nd : rs.Nodup) (m : ∀ x ∈ rs, x ∈ U ∧ cut x = c) (n : rs.length = L.count c) :
    ∀ x, x ∈ rs ↔ x ∈ U ∧ cut x = c := fun x => by
  have := (subperm_of_subset (l₂ := U.filter (cut · == c)) nd fun x a => by simpa using m x a).perm_of_length_le
    (by rw [n, p.count_eq, count_eq_countP, countP_map, countP_eq_length_filter]; exact Nat.le_refl _)
  simpa using this.mem_iff
theorem chain_test : ∀ {fs k R}, I.chain k R fs = true → ∀ y ∈ fs.zipIdx k, ∃ R, I.test y.2 R y.1 = true
  | [], _, _, _, _, m => nomatch m
  | _ :: _, _, _, h, y, m => by
    simp only [chain, Bool.and_eq_true] at h; rw [zipIdx_cons] at m
    exact (mem_cons.1 m).elim (fun e => ⟨_, by rw [e]; exact h.1⟩) (chain_test h.2 y)
theorem mem_srt {l : List (Rw W)} {x} : x ∈ srt l ↔ x ∈ l := by simp [srt]
theorem tri {β} {R : β → β → Prop} {L : List β} (p : L.Pairwise R) : ∀ a ∈ L, ∀ b ∈ L, a = b ∨ R a b ∨ R b a := by
  induction p with
  | nil => nofun
  | cons h _ ih => exact forall_mem_cons.2 ⟨forall_mem_cons.2 ⟨.inl rfl, fun b m => .inr (.inl (h b m))⟩, fun a m => forall_mem_cons.2 ⟨.inr (.inr (h a m)), ih a m⟩⟩
theorem srt_eq {H L : List (Rw W)} (p : L.Pairwise Rw.lt) (e : ∀ x, x ∈ H ↔ x ∈ L) : srt H = L := by
  have : Std.Total (Rw.le (W := W)) := ⟨fun a b => by unfold Rw.le Rw.lt; omega⟩
  have : IsTrans _ (Rw.le (W := W)) := ⟨fun a b c => by unfold Rw.le Rw.lt; omega⟩
  refine Perm.eq_of_pairwise (le := Rw.le) (fun a b u v h g => (tri p a ((e a).1 (mem_srt.1 u)) b v).resolve_right (·.elim g h)) (pairwise_insertionSort ..)
    (p.imp fun h => by unfold Rw.le; unfold Rw.lt at *; omega) ((perm_insertionSort ..).trans ((perm_ext_iff_of_nodup (nodup_dedup _) (p.imp fun h e => ?_)).2 (by simpa using e)))
  subst e; unfold Rw.lt at h; omega
variable (J : I.Index o X vr ch rt cut okF okA)
include J
theorem mem_on {H y h} : h ∈ I.on H y ↔ h ∈ H ∧ h.k = y.2 ∧ h.R = I.root y.1 := by simp [on, J.on]
variable (v : I.Inv o P Hs X au vr ch rt cut s)
include v
theorem Inv.rng {y ρ} (m : ρ ∈ I.live s.held y) : y.2 * I.u ≤ ρ.t ∧ ρ.t < (y.2 + 1) * I.u := by
  obtain ⟨h, a, b⟩ := mem_flatMap.1 m; obtain ⟨a, e, _⟩ := (mem_on J).1 a; exact e ▸ (v.held h a).1 ρ b
theorem Inv.live {y : φ × Nat} {n ρ} (r : I.root y.1 = rt n) : ρ ∈ I.live s.held y ↔ ρ ∈ I.unit o X ch y.2 ∧ I.has s.held y (cut y.2 ρ) = true := by
  simp only [Rdr.live, has, mem_flatMap, any_eq_true, beq_iff_eq, mem_on J]
  exact ⟨fun ⟨h, a, b⟩ => let g := ((v.held h a.1).2 ⟨n, a.2.2.trans r⟩ ρ).1 b; ⟨a.2.1 ▸ g.1, h, a, a.2.1 ▸ g.2.symm⟩,
    fun ⟨u, h, a, b⟩ => ⟨h, a, ((v.held h a.1).2 ⟨n, a.2.2.trans r⟩ ρ).2 (a.2.1 ▸ ⟨u, b.symm⟩)⟩⟩
theorem Inv.srt {y : φ × Nat} {n} (r : I.root y.1 = rt n) : srt (I.live s.held y) = (I.unit o X ch y.2).filter fun ρ => I.has s.held y (cut y.2 ρ) :=
  srt_eq ((rows_sorted.filter _).filter _) fun _ => by rw [mem_filter]; exact v.live J r
theorem Inv.trip {qs ps} (ok : ∀ f ∈ fs, okF f ∧ ∀ q ∈ qs, ∀ a ∈ q.2.2, okA f a) (e : I.trip s fs qs ps = some s') : I.Inv o P Hs X au vr ch rt cut s' := by
  simp only [Rdr.trip, J.on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨hs, a, ps, _, _, ⟨c, nd, _⟩, rfl⟩ := e
  refine ⟨v.lt, v.ok, forall_mem_append.2 ⟨fun h m => ?_, v.held⟩⟩
  have nd : h.rows.Nodup := (nodup_flatMap.1 (nodup_append.1 (Nodup.of_map _ nd)).1).1 h m
  obtain ⟨q, mq, a⟩ := mapM_mem a h m
  simp only [ask, J.on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Bool.false_or, Bool.and_eq_true, beq_iff_eq, contains_iff_mem] at a
  obtain ⟨y, my, rs, b, _, ⟨l, n⟩, rfl⟩ := a
  have my := mem_of_getElem? my; obtain ⟨R, t⟩ := chain_test c y my; have ok := ok _ (fst_mem_of_mem_zipIdx my)
  have g := mapM_mem b; simp only [slot, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at g
  refine ⟨fun ρ m => let ⟨_, _, _, u⟩ := g ρ m; ⟨u.1.2, u.2⟩, fun ⟨n', r⟩ => ?_⟩
  have T := (J.test _ _ _ _ ok.1 t r).2.2
  refine whole T.list nd (fun ρ m => ?_) n
  obtain ⟨a, ma, u, w⟩ := g ρ m
  have := mem_unit.2 ⟨T.opn a ρ (ok.2 q mq a ma) u, w.1.2, w.2⟩
  exact ⟨this, (T.mt ρ this _ l).1 w.1.1⟩
theorem Inv.adv {f K} (ok : okF f) (t : I.test s.k s.R f = true) (k : X.Keys K (s.k * I.u) s.log)
    (n : ∀ c ∈ I.list f, I.need K f c = true → I.has s.held (f, s.k) c = true) (g : ∀ ρ ∈ I.live s.held (f, s.k), ∀ c ∈ X.fat o P au vr ρ, ∀ x, c.ch = some x → x ∈ K) :
    I.Inv o P Hs X au vr ch rt cut (I.adv o P Hs X au vr s f) ∧ X.Keys K ((s.k + 1) * I.u) (I.adv o P Hs X au vr s f).log := by
  have le : s.k * I.u ≤ (s.k + 1) * I.u := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have rg := fun ρ (m : ρ ∈ SeedWallet.srt (I.live s.held (f, s.k))) => v.rng J (mem_srt.1 m)
  have lt := run_lt (o := o) (P := P) (Hs := Hs) (X := X) (au := au) (vr := vr) (fun e m => Nat.lt_of_lt_of_le (v.lt e m) le) fun ρ m => (rg ρ m).2
  refine ⟨⟨lt, forall_mem_cons.2 ⟨⟨Nat.le_refl _, fun h r => ?_⟩, fun y m => ⟨Nat.le_succ_of_le (v.ok y m).1, fun h r => ?_⟩⟩, v.held⟩,
    (k.run fun ρ m => ⟨(rg ρ m).1, g ρ (mem_srt.1 m)⟩).mono (Subset.refl _) le⟩
  · obtain ⟨a, ⟨h', b⟩, T⟩ := J.test _ _ _ _ ok t r
    have e := (v.ok _ (.head _)).2 h' b; rw [cut_self v.lt] at e
    have hv : ∀ ρ ∈ I.unit o X ch s.k, I.need K f (cut s.k ρ) = true → I.has s.held (f, s.k) (cut s.k ρ) = true := fun ρ m => n _ (T.list.symm.subset (mem_map_of_mem m))
    refine (cut_self lt).trans ?_
    dsimp only [Rdr.adv] at e ⊢
    rw [Rec_span le, ← e, v.srt J (y := (f, s.k)) r]
    refine run_trips k (fun ρ m => ⟨(mem_unit.1 m).2.1, fun c u => g ρ ((v.live J (y := (f, s.k)) r).2 ⟨m, hv ρ m ?_⟩) c u⟩) fun ρ m q => hv ρ m ?_
    · simp [need, (T.pass ρ m).1 (fat_mem u).1]
    · simp only [need, Bool.or_eq_true, any_eq_true]
      exact q.elim (fun q => .inl (.inl ((T.pass ρ m).1 q))) (·.elim (fun ⟨x, a, q⟩ => .inr ⟨x, a, (T.pass ρ m).2.2 x q⟩) fun q => .inl (.inr ((T.pass ρ m).2.1 q)))
  · exact (cut_run fun ρ u => Nat.le_trans (Nat.mul_le_mul_right _ (v.ok y m).1) (rg ρ u).1).trans ((v.ok y m).2 h r)
theorem Inv.fold {K} (ok : ∀ f ∈ fs, okF f) (c : I.chain s.k s.R fs = true) (k : X.Keys K (s.k * I.u) s.log)
    (n : ∀ y ∈ fs.zipIdx s.k, (∀ c ∈ I.list y.1, I.need K y.1 c = true → I.has s.held y c = true) ∧ ∀ ρ ∈ I.live s.held y, ∀ c ∈ X.fat o P au vr ρ, ∀ x, c.ch = some x → x ∈ K) :
    I.Inv o P Hs X au vr ch rt cut (fs.foldl (I.adv o P Hs X au vr) s) := by
  induction fs generalizing s with
  | nil => exact v
  | cons f r ih =>
    simp only [chain, Bool.and_eq_true] at c; rw [zipIdx_cons] at n
    obtain ⟨a, b⟩ := v.adv J (ok f (.head _)) c.1 k (n _ (.head _)).1 (n _ (.head _)).2
    exact ih a (fun f m => ok f (.tail _ m)) c.2 b fun y m => n y (.tail _ m)
theorem Inv.close (ok : ∀ f ∈ fs, okF f) (e : I.close o P Hs X au vr s fs = some s') : I.Inv o P Hs X au vr ch rt cut s' := by
  simp only [Rdr.close, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, all_eq_true] at e
  obtain ⟨⟨c, n⟩, rfl⟩ := e
  exact v.fold (K := I.keys o P X au vr s fs) J ok c ((Keys.at v.lt).mono (subset_append_left ..) (Nat.le_refl _)) fun y m => ⟨fun c l q => by simpa [q] using n y m c l,
    fun ρ u c a x b => mem_append_right _ (mem_filterMap.2 ⟨c, mem_flatMap.2 ⟨ρ, mem_flatMap.2 ⟨y, m, u⟩, a⟩, by simpa [J.on]⟩)⟩
omit J v in
theorem cut_cut {a b} {l : List (Ev W)} (h : a ≤ b) : cutTo a (cutTo b l) = cutTo a l := by
  simp only [cutTo, filter_filter]; congr 1; funext e; by_cases e.t < a <;> simp [*]; omega
omit v
theorem Reach.inv' {k0 R0} (q : X.Rec o P Hs au vr (ch.take (k0 * I.u)) = []) (r : I.Reach o P Hs X au vr okF okA k0 R0 s) : I.Inv o P Hs X au vr ch rt cut s := by
  induction r with
  | init => exact ⟨nofun, fun y m => by cases mem_singleton.1 m; exact ⟨Nat.le_refl _, fun h e => q.symm⟩, nofun⟩
  | trip _ a e v => exact v.trip J a e
  | close _ a e v => exact v.close J a e
  | @back s y _ m v =>
    refine ⟨fun e u => of_decide_eq_true (mem_filter.1 u).2, fun z u => ?_, v.held⟩
    have : z ∈ s.old ∧ z.1 ≤ y.1 := (mem_cons.1 u).elim (fun e => e ▸ ⟨m, Nat.le_refl _⟩) fun u => by simpa [Rdr.back] using u
    exact ⟨this.2, fun h e => (cut_cut (Nat.mul_le_mul_right _ this.2)).trans ((v.ok z (.tail _ this.1)).2 h e)⟩
  | drop _ a c v => exact ⟨v.lt, fun y m => v.ok y (cons_subset_cons _ a m), fun h m => v.held h (c m)⟩
theorem Reach.inv {k0 R0} (_ : I.On rt k0 R0) (q : X.Rec o P Hs au vr (ch.take (k0 * I.u)) = []) (r : I.Reach o P Hs X au vr okF okA k0 R0 s) : I.Inv o P Hs X au vr ch rt cut s := r.inv' J q
theorem Reach.on {k0 R0} (r : I.Reach o P Hs X au vr okF okA k0 R0 s) : ∀ y ∈ (s.k, s.R) :: s.old, y = (k0, R0) ∨ I.On rt y.1 y.2 := by
  induction r with
  | init => exact fun y m => .inl (mem_singleton.1 m)
  | trip _ a e v =>
    simp only [Rdr.trip, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, _, _, _, _, _, rfl⟩ := e; exact v
  | @close s fs _ g a e v =>
    simp only [Rdr.close, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at e
    obtain ⟨⟨c, -⟩, rfl⟩ := e; clear g
    induction fs generalizing s with
    | nil => exact v
    | cons f l ih =>
      simp only [chain, Bool.and_eq_true] at c
      exact ih (fun f m => a f (.tail _ m)) (forall_mem_cons.2 ⟨.inr fun h e => (J.test _ _ _ h (a f (.head _)) c.1 e).1, v⟩) c.2
  | back _ m v => exact forall_mem_cons.2 ⟨v _ (.tail _ m), fun z u => v z (.tail _ (mem_filter.1 u).1)⟩
  | drop _ a c v => exact fun y m => v y (cons_subset_cons _ a m)
/-- the cache is true from ANY birthday root, tested or not -/
theorem true_any {k0 R0} (q : X.Rec o P Hs au vr (ch.take (k0 * I.u)) = []) (r : I.Reach o P Hs X au vr okF okA k0 R0 s) {k R h b} (m : (k, R) ∈ (s.k, s.R) :: s.old)
    (e : R = rt h) (l : b ≤ k * I.u) : ((k, R) = (k0, R0) ∨ k * I.u ≤ h) ∧ cutTo b s.log = X.Rec o P Hs au vr (ch.take b) :=
  ⟨(r.on J _ m).imp_right (· h e), by rw [← cut_cut l, ((r.inv' J q).ok _ m).2 h e, (Rec_prefix b).2, take_take, Nat.min_eq_left l]⟩
/-- Any server, any snapshot: if a root that the cache keeps for k units is a root of the chain, the cache holds Rec below each b <= k u. -/
theorem true_or_stays {k0 R0} (b0 : I.On rt k0 R0) (q : X.Rec o P Hs au vr (ch.take (k0 * I.u)) = []) (r : I.Reach o P Hs X au vr okF okA k0 R0 s)
    {k R h b} (m : (k, R) ∈ (s.k, s.R) :: s.old) (e : R = rt h) (l : b ≤ k * I.u) : k * I.u ≤ h ∧ cutTo b s.log = X.Rec o P Hs au vr (ch.take b) := by
  exact (true_any J q r m e l).imp_left (·.elim (fun g => by cases g; exact b0 h e) id)
omit J in
theorem span_units (k) : ∀ fs : List φ, X.rows o (ch.take ((k + fs.length) * I.u)) = X.rows o (ch.take (k * I.u)) ++ (fs.zipIdx k).flatMap fun y => I.unit o X ch y.2
  | [] => by simp
  | f :: r => by
    rw [zipIdx_cons, flatMap_cons, ← append_assoc, ← rows_span (Nat.mul_le_mul_right _ (Nat.le_succ _)), ← span_units (k + 1) r, length_cons]; congr 3; omega
/-- credits: on roots of the chain, rows held above the cursor show only credits of Rec -/
theorem Inv.early (v : I.Inv o P Hs X au vr ch rt cut s) {h} (e : s.R = rt h) (r : ∀ f ∈ fs, ∃ n, I.root f = rt n) {c} (m : .cr c ∈ I.early o P Hs X au vr s fs) :
    .cr c ∈ X.Rec o P Hs au vr (ch.take ((s.k + fs.length) * I.u)) := by
  have a := (v.ok _ (.head _)).2 h e; rw [cut_self v.lt] at a
  rw [Rec, span_units, run_append]
  refine run_mono ?_ (fun _ m => by rw [a] at m; exact m) c m
  have : ∀ y ∈ fs.zipIdx s.k, SeedWallet.srt (I.live s.held y) <+ I.unit o X ch y.2 := fun y m => by
    obtain ⟨n, r⟩ := r _ (fst_mem_of_mem_zipIdx m); rw [v.srt J r]; exact filter_sublist
  generalize fs.zipIdx s.k = l at this
  induction l with
  | nil => exact .slnil
  | cons y l ih => exact (this y (.head _)).append (ih fun y m => this y (.tail _ m))
end Rdr
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.Rdr.true_or_stays
#print axioms LedgerRules.ChainCircuits.SeedWallet.Rdr.Inv.early
