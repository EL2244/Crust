import FeeChannel.HeadSync
import FeeChannel.AnyBlocks
import FeeChannel.ListAdvice
/-! Heads and second reads compute what the bodies give. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
def OLe {α} (a b : Option α) : Prop := ∀ u, a = some u → b = some u
theorem OLe.rfl {α} {a : Option α} : OLe a a := fun _ => id
theorem OLe.bind {α β} {a b : Option α} {f g : α → Option β} (h : OLe a b) (k : ∀ u, OLe (f u) (g u)) : OLe (a.bind f) (b.bind g) :=
  fun _ e => let ⟨u, p, q⟩ := Option.bind_eq_some_iff.1 e; Option.bind_eq_some_iff.2 ⟨u, h u p, k u _ q⟩
theorem OLe.map {α β} {a b : Option α} {f : α → β} (h : OLe a b) : OLe (a.map f) (b.map f) :=
  fun _ e => let ⟨u, p, q⟩ := Option.map_eq_some_iff.1 e; Option.map_eq_some_iff.2 ⟨u, h u p, q⟩
theorem OLe.mapM {α β} {l : List α} {f g : α → Option β} (k : ∀ u, OLe (f u) (g u)) : OLe (l.mapM f) (l.mapM g) :=
  fun _ e => mapM_zip.2 ((mapM_zip.1 e).imp_right fun h x m => k _ _ (h x m))
theorem mapM_tot {α β} {l : List α} {f : α → Option β} {g : α → β} (k : ∀ u ∈ l, f u = some (g u)) : l.mapM f = some (l.map g) :=
  mapM_zip.2 ⟨length_map .., fun x m => by rw [← map_id l, map_map, zip_map'] at m; obtain ⟨y, a, rfl⟩ := mem_map.1 m; exact k y a⟩
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (k : Nat)
/-- the true view of a row; k entries are read of an own bundle -/
def vw (b : Rwf W) : Vw W := ⟨X.hed o b, fun p => some (b.2.at p), some ((X.ents o b.2.toHd).take k), (filed P b).contains⟩
def ownK (b : Rwf W) : List (It W) := (X.kept o P au vr b.2 []).map (.hld b.1) ++
  (((X.ents o b.2.toHd).take k).filterMap (X.out o P (X.ovk o vr) b.2)).flatMap (X.sntI o P au vr b)
def seedH (y : Etr W) : List (Ft W) := (X.seedM o P au vr (vw o P X k y.1) y.2.1).getD []
def baseH (bs : List (Rwf W)) (ms : Ms W) : List (Ft W) := (X.ix o bs).flatMap (seedH o P X au vr k) ++ (X.mintI o P au vr ms).map (·.ft o)
abbrev RcH (bs : List (Rwf W)) (ms : Ms W) := (X.sysH o P Hs au vr).Rec (baseH o P X au vr k bs ms) (bs.map (vw o P X k))
def Vle (r r' : Vw W) : Prop := r.toHed = r'.toHed ∧ (∀ p, OLe (r.cel p) (r'.cel p)) ∧ OLe r.ent r'.ent
variable {o P Hs X au vr k} {bs : List (Rwf W)} {ms : Ms W} {b : Rwf W} {g : GoF W} {r r' : Vw W} {tip : Nat}
local notation "Y" => FeePay.sys o P Hs X au vr
local notation "YH" => FeePay.sysH o P Hs X au vr
local notation "V" => vw o P X k
theorem Vle.snt (h : Vle r r') (l) : OLe (X.sntM o P au vr r l) (X.sntM o P au vr r' l) := by
  cases r; cases r'; obtain ⟨⟨⟩, a, _⟩ := h; exact .map (.mapM fun _ => .map (.map (a _)))
theorem Vle.own (h : Vle r r') : OLe (X.ownM o P au vr r) (X.ownM o P au vr r') := by
  have s := h.snt (o := o) (P := P) (X := X) (au := au) (vr := vr)
  cases r; cases r'; obtain ⟨⟨⟩, a, c⟩ := h; exact .bind (.map (a _)) fun _ => .bind c fun _ => .bind (.mapM fun _ => .map (a _)) fun _ => .map (s _)
theorem Vle.next (h : Vle r r') (x) : OLe (X.nextM o P Hs au vr r x) (X.nextM o P Hs au vr r' x) := by
  have s := h.snt (o := o) (P := P) (X := X) (au := au) (vr := vr)
  cases x <;> try exact h.own
  all_goals cases r; cases r'; obtain ⟨⟨⟩, a, c⟩ := h
  · exact .map (.map (a _))
  · simp only [nextM]; split; exact .bind (.map (a _)) fun _ => s _; exact .rfl
theorem Vle.seed (h : Vle r r') (e) : OLe (X.seedM o P au vr r e) (X.seedM o P au vr r' e) := by
  have s := h.own (o := o) (P := P) (X := X) (au := au) (vr := vr)
  cases r; cases r'; obtain ⟨⟨⟩, a, c⟩ := h
  exact .bind (.mapM fun _ => by simp only [recvM]; split; exact .map (a _); exact .rfl) fun _ => .map (by split; exact s; exact .rfl)
theorem syn_at (h : Hed W) (u p) : (h.syn u).at p = u := by cases u <;> rfl
theorem thinM_vw : X.thinM o P g (V b) = some (X.thin o P g b.2) := by
  simp only [thinM, vw, hed, thin, at', syn_at, Option.map_some]; cases X.prs b.2.toHd <;> rfl
theorem keptM_vw {gs} : X.keptM o P au vr gs (V b) = some (((X.kept o P au vr b.2 gs).map (It.hld b.1)).map (·.ft o)) := by
  simp only [keptM, vw, hed, kept, at', syn_at, Option.map_some, map_map]; cases X.prs b.2.toHd <;> rfl
theorem sntM_vw {l} : X.sntM o P au vr (V b) l = some ((l.flatMap (X.sntI o P au vr b)).map (·.ft o)) := by
  rw [sntM, mapM_tot (g := fun g => (X.sntI o P au vr b g).map (·.ft o)) fun _ _ => by rw [keptM_vw]; rfl, map_flatMap]; rfl
theorem ownM_vw : X.ownM o P au vr (V b) = some (.own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o)) := by
  rw [ownM, keptM_vw, Option.bind_some, show (V b).ent = some _ from rfl, Option.bind_some, mapM_tot (g := X.out o P (X.ovk o vr) b.2) fun _ _ => by
    simp only [outM, vw, hed, out, syn_at, Option.map_some], Option.bind_some, sntM_vw, filterMap_map, ownK, map_append]; rfl
theorem ownK_sub : ownK o P X au vr k b ⊆ X.own o P au vr b := fun _ m => mem_append.2 ((mem_append.1 m).imp_right fun m =>
  let ⟨g, a, c⟩ := mem_flatMap.1 m; let ⟨e, u, v⟩ := mem_filterMap.1 a; mem_flatMap.2 ⟨g, mem_filterMap.2 ⟨e, mem_of_mem_take u, v⟩, c⟩)
theorem ft_key (x : It W) : X.keyF o P (x.ft o) = (Y).key x ∧ (x.ft o).t = (Y).t x ∧ (x.ft o).rx = x.rx := by cases x <;> exact ⟨rfl, rfl, rfl⟩
theorem lead_vw {x} : X.lead0 o P Hs x (X.hed o b) = leads o P Hs (X.keyF o P x) b := by simp only [lead0, leads, filed, head?_map]; rfl
/-- facts are born at the height of their row; only receipts give receipts -/
def At (t : Nat) (p : Prop) (a : Option (List (Ft W))) : Prop := ∀ l, a = some l → ∀ y ∈ l, y.t = t ∧ (y.rx = true → p)
theorem At.kept {p gs} : At r.t p (X.keptM o P au vr gs r) := fun _ e => let ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; e ▸ forall_mem_map.2 fun _ _ => ⟨rfl, nofun⟩
theorem At.snt {p l} : At r.t p (X.sntM o P au vr r l) := fun _ e y m => by
  obtain ⟨z, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨u, a, c⟩ := mem_flatten.1 m
  obtain ⟨_, _, d⟩ := ((Sys.mapM_mem e1).2 u).1 a
  obtain ⟨_, d1, rfl⟩ := Option.map_eq_some_iff.1 d
  exact (mem_cons.1 c).elim (· ▸ ⟨rfl, nofun⟩) (At.kept _ d1 y)
theorem At.own {p} : At r.t p (X.ownM o P au vr r) := fun _ e => by
  simp only [ownM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨_, a, _, _, _, _, _, c, rfl⟩ := e
  exact forall_mem_append.2 ⟨forall_mem_cons.2 ⟨⟨rfl, nofun⟩, At.kept _ a⟩, At.snt _ c⟩
theorem rcvF_t {h : Hed W} {l : List (GoF W)} : ∀ y ∈ l.flatMap (X.rcvF o au vr h), y.t = h.t := fun y m => by
  obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain rfl | m := mem_cons.1 m; rfl; cases mem_singleton.1 m; rfl
theorem At.next {x} : At r.t (x.rx = true) (X.nextM o P Hs au vr r x) := by
  cases x <;> try exact At.own
  · exact fun _ e => let ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; e ▸ fun y m => ⟨rcvF_t y m, fun _ => rfl⟩
  · simp only [nextM]; split
    · exact fun _ e => let ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; At.snt _ e
    · rintro _ ⟨⟩; nofun
theorem At.seed {e} : At r.t True (X.seedM o P au vr r e) := fun _ u => by
  simp only [seedM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at u
  obtain ⟨_, _, _, a, rfl⟩ := u
  refine forall_mem_append.2 ⟨fun y m => ⟨rcvF_t y m, fun _ => trivial⟩, ?_⟩
  split at a; exact At.own _ a; cases a; nofun
theorem At.get {t p a} (h : At (W := W) t p a) : ∀ y ∈ a.getD [], y.t = t ∧ (y.rx = true → p) := by cases a; nofun; exact h _ rfl
theorem nextM_vw (x) : (X.nextM o P Hs au vr (V b) x).isSome = true := by
  cases x <;> simp only [nextM, ownM_vw, thinM_vw, sntM_vw, Option.bind_some, Option.map_some, Option.isSome_some]; split <;> rfl
variable (on : ∀ c, P.off c = false)
include on
theorem seedM_vw {e} : X.seedM o P au vr (V b) e = some ((((range (X.q (X.ik o vr))).filterMap (X.recv o P (X.ik o vr) (fun j => (X.pub o au vr j).pk o P) b.2 e)).flatMap
    (X.rcvI o au vr b)).map (·.ft o) ++ if e.1.tau == X.tag o (X.ck o vr) (X.cut 8 e.2) then .own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o) else []) := by
  rw [seedM, mapM_tot (g := X.recv o P (X.ik o vr) (fun j => (X.pub o au vr j).pk o P) b.2 e) fun i _ => by
    simp only [recvM]; split
    · simp only [vw, recv, syn_at, Option.map_some]
    · next t => exact congrArg some (Option.eq_none_iff_forall_ne_some.2 fun _ u => t (beq_iff_eq.2 (recv_some on u).2.2.2)).symm,
    Option.bind_some, ownM_vw, filterMap_map, map_flatMap]
  split <;> rfl
theorem hit_vw {x : It W} : (YH).hit (x.ft o) (V b) = (decide ((Y).t x < b.1) && (X.sysL o P Hs au vr).hit x b) := by
  cases x <;> simp only [Sys.hit, sysH, sysL, sys, It.ft, on, id, Bool.false_or, Ft.rx, It.rx, ite_true, Bool.false_eq_true, ite_false] <;> rw [Bool.and_left_comm]
  · rw [show (V b).toHed = X.hed o b from rfl, lead_vw]; rfl
  all_goals rfl
theorem next_vw {x : It W} (u : (X.sysL o P Hs au vr).hit x b = true) : (YH).next (x.ft o) (V b) =
    match x with | .hld .. => .own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o) | _ => ((Y).next x b).map (·.ft o) := by
  cases x <;> simp only [sysH, sys, It.ft, nextM, ownM_vw, thinM_vw, sntM_vw, Option.bind_some, Option.map_some, Option.getD_some]
  · next a g =>
    rw [show X.hits o P Hs (a, g) b = true from u, map_flatMap]
    cases X.thin o P g b.2 <;> rfl
  · next a g =>
    rw [show (V b).toHed = X.hed o b from rfl, lead_vw, show X.hits o P Hs (a, g) b = leads o P Hs (X.keyF o P (.snt a.1 (a.2.A o) g)) b from
      (congrArg (· && _) (Bool.and_eq_true_iff.1 u).1).trans (Bool.true_and _)]
    cases leads o P Hs _ b <;> cases X.thin o P g b.2 <;> rfl
/-- SOUND: a fact of the record on heads is a fact of Rec, or an own head of the chain -/
theorem rcH_sound {y} (h : RcH o P Hs X au vr k bs ms y) : (∃ x, Rc o P Hs X au vr bs ms x ∧ x.ft o = y) ∨ ∃ b ∈ bs, Own o P Hs X au vr bs ms b ∧ .own (X.hed o b) = y := by
  have ow {b y} (m : b ∈ bs) (w : Own o P Hs X au vr bs ms b) (u : y ∈ Ft.own (X.hed o b) :: (ownK o P X au vr k b).map (·.ft o)) :
      (∃ x, Rc o P Hs X au vr bs ms x ∧ x.ft o = y) ∨ ∃ b ∈ bs, Own o P Hs X au vr bs ms b ∧ .own (X.hed o b) = y :=
    (mem_cons.1 u).symm.imp (fun u => let ⟨x, a, e⟩ := mem_map.1 u; ⟨x, w x (ownK_sub a), e⟩) (⟨b, m, w, ·.symm⟩)
  induction h with
  | base m =>
    obtain m | m := mem_append.1 m
    · obtain ⟨z, mz, m⟩ := mem_flatMap.1 m
      have bz {x} (u : x ∈ X.seed o P au vr z) : Rc o P Hs X au vr bs ms x := .base (mem_append_left _ (mem_flatMap.2 ⟨z, mz, u⟩))
      rw [seedH, seedM_vw on, Option.getD_some, mem_append, mem_ite_nil_right] at m
      exact m.elim (fun m => let ⟨x, a, e⟩ := mem_map.1 m; .inl ⟨x, bz (mem_append_left _ a), e⟩)
        fun m => ow (mem_ix.1 mz).1 (fun _ u => bz (mem_seed.2 (.inr ⟨beq_iff_eq.1 m.1, u⟩))) m.2
    · exact let ⟨x, a, e⟩ := mem_map.1 m; .inl ⟨x, .base (mem_append_right _ a), e⟩
  | next _ m u v ih =>
    obtain ⟨b, mb, rfl⟩ := mem_map.1 m
    obtain ⟨x, rx, rfl⟩ | ⟨_, _, _, rfl⟩ := ih; swap; cases u
    rw [hit_vw on, Bool.and_eq_true] at u
    have st {y} (t : y ∈ (Y).next x b) : Rc o P Hs X au vr bs ms y := recL.1 (.next (recL.2 rx) mb u.2 t)
    rw [next_vw on u.2] at v
    cases x
    case hld => exact ow mb (fun _ => st) v
    all_goals exact let ⟨y, a, e⟩ := mem_map.1 v; .inl ⟨y, st a, e⟩
theorem neat (T : Td o P Hs X au vr tip bs ms) : (YH).Neat (baseH o P X au vr k bs ms) (bs.map V) := by
  refine ⟨fun _ => rfl, fun x b y m => (At.next.get y m).1, fun x b u => show x.t < b.t by simpa [on] using (Bool.and_eq_true_iff.1 u).1, fun y h => forall_mem_map.2 fun b m =>
    forall_mem_map.2 fun b' m' u u' => ?_⟩
  obtain ⟨x, rx, rfl⟩ | ⟨_, _, _, rfl⟩ := rcH_sound on h; swap; cases u
  rw [hit_vw on, Bool.and_eq_true] at u u'
  rw [(tdL T).once x (recL.2 rx) b m b' m' (Sys.hit_files u.2) (Sys.hit_files u'.2)]
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.neat
