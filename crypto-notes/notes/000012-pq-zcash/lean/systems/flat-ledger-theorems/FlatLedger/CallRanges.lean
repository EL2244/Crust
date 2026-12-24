import FlatLedger.DummySearch
/-! Ranges: every call that the finders list has its numbers inside their fields. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par
variable {W : Type} {P : Par W}

/-- Formats of the parts that are not numbers (id, signed data, DEM part), and the sizes that fields ask of Par. -/
structure Fm (P : Par W) where
  id : P.Id → Prop
  tx : P.Sd → Prop
  en : P.Dem → Prop
  tx_n : ∀ s, tx s → s.n ≤ 2 ^ 8
  tx_id : ∀ s, tx s → ∀ i, P.idOf s = some i → id i
  top : P.top < 2 ^ 256
  dE : P.dE ≤ 51
  dN : P.dE + P.dN < 2 ^ 51
  dF : P.dF < 2 ^ 51
/-- A call in range. -/
def Fm.In (G : Fm P) : P.Cl → Prop
  | .cm _ a j v => a < 2 ^ 256 ∧ j < 2 ^ 8 ∧ v < 2 ^ 51 | .nf _ _ f => f < 2 ^ 51 | .dm _ f => f < 2 ^ 51
  | .B _ _ n => n < 2 ^ 51 | .D _ _ i => i < 2 ^ 51 | .fe0 _ w k l => w < 2 ^ 64 ∧ k < 2 ^ 64 ∧ l < 2 ^ 64
  | .fe1 _ i => ∀ x, i = some x → G.id x | .tx s => G.tx s | .en d => G.en d | .pd _ a => a < 2 ^ 256
  | .w1 _ _ i => i + 1 < 2 ^ 51 | .w2 _ _ i => i + 1 < 2 ^ 51 | .nd _ t _ _ => t < 2 ^ 51
  | .fl a b d e => a < 2 ^ 256 ∧ b < 2 ^ 256 ∧ d < 2 ^ 256 ∧ e < 2 ^ 256 | _ => True
/-- The validator and Approve test formats, and named openings are in range. -/
structure View.Rng (G : Fm P) (V : View P) : Prop where
  forms : ∀ x ∈ V.ch, G.tx x.f.sd
  log : ∀ z ∈ V.lg, G.tx (z.2.sd (V.A z.1))
  named : ∀ o ∈ V.named, o.Rng
def View.WitsR (V : View P) (ws : List P.Wit) : Prop :=
  List.Forall₂ (fun x w => Rel (stmt V.ch x.1.f) x.2 w ∧ w.Rng x.1.f) V.items ws
theorem View.WitsR.wits {V : View P} {ws} (h : V.WitsR ws) : V.Wits ws := List.Forall₂.imp (fun _ _ h => h.1) h
open Classical in
/-- What a finder searches: the calls in range. -/
noncomputable def Fm.only (G : Fm P) (C : List P.Cl) : List P.Cl := C.filter fun c => decide (G.In c)

namespace Fm
variable (G : Fm P)
abbrev All (C : List P.Cl) : Prop := ∀ c ∈ C, G.In c
theorem mem_only {C c} : c ∈ G.only C ↔ c ∈ C ∧ G.In c := by simp [only]
theorem sub_only {C D} (h : G.All C) (s : C ⊆ D) : C ⊆ G.only D := fun c hc => G.mem_only.mpr ⟨s hc, h c hc⟩
theorem app {C D} (h : G.All C) (h' : G.All D) : G.All (C ++ D) := fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)
theorem flat {α : Type} {l : List α} {f} (h : ∀ a ∈ l, G.All (f a)) : G.All (l.flatMap f) := fun c hc => by
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc; exact h a ha c hc
theorem maps {α : Type} {l : List α} {f} (h : ∀ a ∈ l, G.In (f a)) : G.All (l.map f) := fun c hc => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact h a ha
include G in
theorem eras {f} (h : f < 2 ^ P.dE) : f < 2 ^ 51 := h.trans_le (Nat.pow_le_pow_right (by norm_num) G.dE)
theorem tree (tr lf d) : ∀ p, d < 2 ^ 51 → G.All (P.tcalls tr lf d p) := by
  induction d with
  | zero => intro _ _ _ h; cases h
  | succ d ih => intro p h; exact List.forall_mem_cons.mpr ⟨h, G.app (ih _ (by omega)) (ih _ (by omega))⟩
theorem climbs (tr zs) : ∀ ht x, ht + zs.length < 2 ^ 51 → G.All (P.pcalls tr ht x zs) := by
  induction zs with
  | nil => intro _ _ _ _ h; cases h
  | cons z zs ih =>
    intro ht x h
    rw [List.length_cons] at h
    refine List.forall_mem_cons.mpr ⟨?_, ih _ _ (by omega)⟩
    unfold up; split_ifs <;> (show ht + 1 < _; omega)
theorem opening {o : P.Opening} (h : o.Rng) : G.All o.calls := by
  simp only [All, Opening.calls, List.forall_mem_cons, In, true_and]; exact ⟨⟨h.2.1, h.2.2, h.1⟩, by simp⟩
theorem plan {q : P.Plan} (n : q.n ≤ 2 ^ 8) (i : ∀ x, q.id = some x → G.id x) (w : q.w < 2 ^ 51) (c : q.cap ≤ q.w)
    (l : q.lmax < 2 ^ 56) : G.All q.calls := by
  refine G.app ?_ (G.maps fun a ha => ?_)
  · simp only [All, List.forall_mem_cons, In]; exact ⟨by omega, i, by omega, by simp⟩
  · have := List.mem_range.mp ha; show a + 1 < _; omega
theorem keys (vk uw) : G.All (P.kcalls vk uw) := by simp [All, kcalls, In]
theorem witness {ch} {x : P.Mined} {q w} (ok : x.Ok) (fm : G.tx x.f.sd) (t : Tie x.f q) (r : Rel (stmt ch x.f) q w)
    (g : w.Rng x.f) : G.All (w.calls x.f) := by
  have n := G.tx_n _ fm
  have e := G.eras ok.eras
  have il := ix_le (P := P) ok.since
  have dN := G.dN
  have dF := G.dF
  refine G.app (G.app (G.keys _ _) (G.plan n (G.tx_id _ fm) r.wlt r.cap r.lmx)) (G.flat fun i hi => ?_)
  have hi := List.mem_range.mp hi
  obtain ⟨a, j, p, rd⟩ := g i hi
  have y : ∀ f < 2 ^ 51, G.In (w.ycall i f) := fun f hf => by unfold Wit.ycall; split_ifs <;> exact hf
  refine G.app (G.app (G.app (G.opening ⟨(r.vlt i hi).1, a, j⟩) ?_) (G.climbs _ _ _ _ (by omega))) (G.flat fun f hf => ?_)
  · simp only [All, List.forall_mem_cons]
    exact ⟨y _ (by omega), y _ (by omega), ⟨t.a.trans_lt ((name_lt _).trans G.top), by omega, (r.vlt i hi).2⟩, by simp⟩
  · obtain ⟨s, l⟩ := rd f (List.mem_range.mp hf)
    exact List.forall_mem_cons.mpr ⟨s, G.climbs _ _ _ _ (by omega)⟩

variable {G} {V : View P} {ws : List P.Wit}
/-- Every clear or witness call of a clean view is in range. -/
theorem all_in (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) : G.All (V.all ws) ∧ G.All V.short := by
  refine ⟨G.app (G.app (G.app (G.app (G.flat fun x _ => G.app (G.tree _ _ _ _ G.dN) (G.flat fun g _ =>
    G.app (G.tree _ _ _ _ G.dF) (G.maps fun j _ => ?_))) (G.flat fun z hz => ?_)) (G.flat fun _ _ => G.keys _ _))
    (G.flat fun o ho => G.app (G.opening (rg.named o ho)) (G.maps fun f hf => G.eras (List.mem_range.mp hf))))
    (G.flat fun z hz => ?_), G.app (G.app (G.flat fun x hx => G.app ?_ (G.flat fun _ _ => by simp [All, In]))
    (G.flat fun z hz => ?_)) (G.flat fun _ _ => G.maps fun _ _ => trivial)⟩
  · have k := fun j => (key_le (P := P) (F (pre V.ch x.f.l) g) (fun y hy => View.filed_le cl g y (by
      obtain ⟨x, hx, h⟩ := mem_F.mp hy
      exact mem_F.mpr ⟨x, (mem_pre.mp hx).1, h⟩)) j).trans_lt G.top
    exact ⟨k _, k _, k _, k _⟩
  · have ok := cl.approved z hz
    exact G.plan (G.tx_n _ (rg.log z hz)) (G.tx_id _ (rg.log z hz)) ok.wlt ok.cap ok.lmx
  · rw [View.ch, List.zip_map_left] at hz
    obtain ⟨⟨it, w⟩, hy, rfl⟩ := List.mem_map.mp hz
    have m := (List.of_mem_zip hy).1
    have r := List.forall₂_zip hw hy
    exact G.witness (cl.valid.each _ (List.mem_map_of_mem m)) (rg.forms _ (List.mem_map_of_mem m)) (cl.tie _ m) r.1 r.2
  · simpa [All, In] using rg.forms _ (List.mem_map_of_mem hx)
  · simpa [All, In] using rg.log z hz
theorem job_in {J : Job P} {Rev} (h : J.Premise V Rev) : G.All (J.wide V) ∧ G.All (J.short V) := by
  have e := G.eras h.eras
  have il := ix_le (P := P) h.ready.since
  refine ⟨G.flat fun _ _ => G.flat fun _ _ => ?_, G.maps fun _ _ => trivial⟩
  simp only [All, List.forall_mem_cons, In]; exact ⟨by omega, by omega, by simp⟩

/-- All six events on witnesses in range, from no collision among calls IN RANGE. -/
theorem six (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) (J : Job P) (Rev : ℕ → Prop)
    (nc : NC P (G.only (V.all ws ++ J.wide V))) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only (V.short ++ J.short V))) :
    (∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧
      (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) ∧ (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V) := by
  obtain ⟨i1, i2⟩ := all_in cl rg hw
  have u1 := G.sub_only i1 (List.subset_append_left _ (J.wide V))
  have u2 := G.sub_only i2 (List.subset_append_left _ (J.short V))
  obtain ⟨a, b, c⟩ := View.three cl hw.wits nc s1 u1 u2
  obtain ⟨d, e⟩ := View.thf cl hw.wits nc s1 u1 u2 Rev
  exact ⟨a, b, c, d, e, fun h => View.frz G.top rg.named cl hw.wits J nc s1
    (G.sub_only (G.app i1 (job_in h.1).1) (List.Subset.refl _)) (G.sub_only (G.app i2 (job_in h.1).2) (List.Subset.refl _)) Rev h⟩
/-- What Scan credits on a clean view is an opening in range. -/
theorem scan_rng (cl : V.Clean) (rg : V.Rng G) {A : P.Acct} {z} (h : z ∈ A.scan V.ch) : (A.op z).Rng := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, d⟩ := List.mem_filter.mp h
  have d := of_decide_eq_true d
  have n := G.tx_n _ (rg.forms x hx)
  have s := (cl.valid.each x hx).shape
  have j := (List.getElem?_eq_some_iff.mp d.2).1
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have a : z.a = it.1.f.sd.a := by
    simp only [Acct.trials, List.mem_append, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff,
      Option.mem_toList] at t
    rcases t with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  refine ⟨d.1, (a.trans (cl.tie _ hit).a).trans_lt ((name_lt _).trans G.top), ?_⟩
  simp only [Form.cms, List.length_cons] at j
  show z.j < _; omega
end Fm
/-- The change of an approved request is an opening in range. -/
theorem change_rng (G : Fm P) {r : P.Req} (h : r.Ok) (A : P.Acct) (fee : ℕ) : (A.op (r.change A fee)).Rng :=
  ⟨(Nat.sub_le _ _).trans_lt h.wlt, (name_lt _).trans G.top, (by norm_num : 0 < 2 ^ 8)⟩
end FlatLedger.Par
