import BranchLedger.Safe
/-! Ranges: every call that the finders list has its numbers inside their fields; the four events on witnesses. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}

/-- Formats of the parts that are not numbers, and the sizes that fields ask of Par. -/
structure Fm (P : Par W) where
  id : P.Id → Prop
  ent : P.Ent → Prop
  rest : P.Rest → Prop
  rest_id : ∀ r, rest r → ∀ i ∈ P.tins r, id i
  top : P.top < 2 ^ 256
  dE : P.dE ≤ 32
  dT : ∀ b, P.dT b ≤ 32
  dP : P.dP ≤ 32
  dF : P.dF < 2 ^ 7
/-- The format of signed data and parts. -/
structure Fm.tx (G : Fm P) (s : P.Sd) (ps : List P.Ent) : Prop where
  br : s.br < 2 ^ 32
  n : s.n < 2 ^ 12
  R : s.R ≤ 16
  vbal : s.vbal.natAbs < 2 ^ 51
  as : s.as.length = groups s.n ∧ ∀ a ∈ s.as, a < 2 ^ 256
  outs : s.outs.length + 1 = s.n
  lams : s.lams.length = s.n
  rest : G.rest s.rest
  parts : ∀ e ∈ ps, G.ent e
/-- A call in range. -/
def Fm.In (G : Fm P) : P.Cl → Prop
  | .po _ _ t => t < 2 ^ 16 | .pp p => p < 16 | .cm _ _ j v => j < 2 ^ 8 ∧ v < 2 ^ 51 | .nf _ _ f => f < 2 ^ 32
  | .dm _ f => f < 2 ^ 32 | .B _ s a r _ n g => s < 2 ^ 64 ∧ a < 2 ^ 16 ∧ r < 2 ^ 16 ∧ n < 2 ^ 12 ∧ g < 2 ^ 11
  | .fe0 _ w k l => w < 2 ^ 64 ∧ k < 2 ^ 64 ∧ l < 2 ^ 64 | .fe1 _ i => ∀ x, i = some x → G.id x
  | .bA as => as.length ≤ 2 ^ 11 ∧ ∀ a ∈ as, a < 2 ^ 256 | .bg _ g => g < 2 ^ 11 | .bm t k => t < 2 ^ 32 ∧ k < 4
  | .tx b n R v _ as o l => b < 2 ^ 32 ∧ n < 2 ^ 12 ∧ R ≤ 16 ∧ v.natAbs < 2 ^ 51 ∧ (as.length = groups n ∧ ∀ a ∈ as, a < 2 ^ 256) ∧
      o.length + 1 = n ∧ l.length = n
  | .fm e => G.ent e | .fr r => G.rest r | .nd _ t _ _ => t < 2 ^ 7
  | .fl a b d e => a < 2 ^ 256 ∧ b < 2 ^ 256 ∧ d < 2 ^ 256 ∧ e < 2 ^ 256 | _ => True
/-- The validator and Approve test formats; named openings and files are in range. -/
structure View.Rng (G : Fm P) (V : View P) : Prop where
  forms : ∀ x ∈ V.ch, G.tx x.f.sd x.f.parts
  log : ∀ z ∈ V.lg, G.tx z.2.sd z.2.parts
  named : ∀ o ∈ V.named, o.Rng
  files : ∀ φ ∈ V.files, φ.t ≤ 16
def View.WitsR (V : View P) (ws : List (View.Ring P)) : Prop := List.Forall₂ (fun x w => ∀ g < groups x.1.f.sd.n,
  Rel (stmt V.ch V.ms x.1.f) g (x.2 g) (w g).1 (w g).2 ∧ (w g).2.Rng x.1.f) V.items ws
theorem View.WitsR.wits {V : View P} {ws} (h : V.WitsR ws) : V.Wits ws := List.Forall₂.imp (fun _ _ h g hg => (h g hg).1) h

namespace View
variable {V : View P} {ws : List (Ring P)}
theorem entries {R : P.Mined × (ℕ → Ports W) → Ring P → Prop} {it ws} (h : List.Forall₂ R it ws) :
    ∃ es : List (En P), es.map (fun e => (e.x, e.q)) = it ∧ es.map (fun e => (e.x, e.r)) = (it.map (·.1)).zip ws ∧
      ∀ e ∈ es, R (e.x, e.q) e.r := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons x w _ _ h _ ih =>
    obtain ⟨es, a, b, c⟩ := ih
    exact ⟨⟨x.1, x.2, w⟩ :: es, by simp [a], by simp [b], List.forall_mem_cons.mpr ⟨h, c⟩⟩
theorem four (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) :
    (∀ c ⊆ V.named, ¬ V.Sup c) ∧ ¬ V.Dbl ∧ ¬ V.Dev ∧ ∀ Hon, V.Thf Hon → V.Fg Hon ws := by
  obtain ⟨es, a, b, c⟩ := entries hw
  have e : chain es = V.ch := by rw [View.ch, ← a, List.map_map]; rfl
  have it : ∀ e ∈ es, (e.x, e.q) ∈ V.items := fun e he => a ▸ List.mem_map_of_mem (f := fun e : En P => (e.x, e.q)) he
  have zp : ∀ e ∈ es, (e.x, e.r) ∈ V.ch.zip ws := fun e he => by
    rw [View.ch, ← b]; exact List.mem_map_of_mem (f := fun e : En P => (e.x, e.r)) he
  simp only [all, wide, short, List.append_subset] at hC hC1
  have fm : ∀ {α : Type} {l : List α} {f : α → List P.Cl} {D : List P.Cl}, l.flatMap f ⊆ D → ∀ x ∈ l, f x ⊆ D :=
    fun h x hx _ hc => h (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
  have X : Ctx V.len es V.ms C C1 := ⟨e ▸ cl.valid, e ▸ cl.tr, e ▸ c, fun x hx => cl.tie _ (it x hx), nc, s1,
    fun x hx g hg => fm (fm hC.2 _ (zp x hx)) g (List.mem_range.mpr hg),
    fun x hx => by rw [e]; exact fm hC.1.1.1.1.1 x.x (e ▸ List.mem_map_of_mem hx), fun x hx => fm hC1.1.1.1 _ (it x hx),
    fun m hm => ⟨hC.1.1.1.1.2 (List.mem_map_of_mem hm), hC1.1.1.2 (List.mem_map_of_mem hm)⟩⟩
  refine ⟨fun l hl h => absurd (X.no_sup (fun o ho _ h => fm hC.1.2 o (hl ho) (List.mem_append_left _ h)) h.1 (e ▸ h.2.1))
    (not_le.mpr (e ▸ h.2.2)), X.no_dbl e.symm rfl (fm hC.1.2) (fm hC1.2),
    X.no_dev rfl e.symm rfl (fm hC.1.1.1.2) (fm hC1.1.2) (fm hC.1.2) (fm hC1.2), fun Hon h => ?_⟩
  obtain ⟨x, hx, h⟩ := X.thf e.symm (fm hC.1.1.1.2) (fm hC1.1.2) (fm hC.1.2) (fm hC1.2) (fm hC.1.1.2) h
  exact ⟨_, zp x hx, h⟩
theorem filed_le (cl : V.Clean) : ∀ g, ∀ y ∈ F V.ch g, y ≤ P.top := fun g y hy => by
  obtain ⟨x, hx, i, hi, -, rfl⟩ := mem_F.mp hy
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have ti := cl.tie it hit _ (half hi)
  have t0 := ti.n0 _ (two i)
  have t1 := fun p => ti.n1 p _ (two i)
  simp only [Nat.div_add_mod, Form.N0, Form.N1, if_pos hi] at t0 t1
  unfold filed; split_ifs
  · exact t0.trans_le (name_lt _).le
  · cases hp : P.pb it.1.f.sd.br it.1.f.l with
    | false => exact ((cl.valid.each _ hx).one hp i hi).trans_le (Nat.zero_le _)
    | true => exact (t1 hp).trans_le (name_lt _).le
end View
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
theorem eras {f} (h : f < 2 ^ P.dE) : f < 2 ^ 32 := h.trans_le (Nat.pow_le_pow_right (by norm_num) G.dE)
theorem tree (tr lf d) : ∀ p, d < 2 ^ 7 → G.All (P.tcalls tr lf d p) := by
  induction d with
  | zero => intro _ _ _ h; cases h
  | succ d ih => intro p h; exact List.forall_mem_cons.mpr ⟨h, G.app (ih _ (by omega)) (ih _ (by omega))⟩
theorem climbs (tr zs) : ∀ ht x, ht + zs.length < 2 ^ 7 → G.All (P.pcalls tr ht x zs) := by
  induction zs with
  | nil => intro _ _ _ _ h; cases h
  | cons z zs ih =>
    intro ht x h
    rw [List.length_cons] at h
    refine List.forall_mem_cons.mpr ⟨?_, ih _ _ (by omega)⟩
    unfold up; split_ifs <;> (show ht + 1 < _; omega)
theorem opening {o : P.Opening} (h : o.Rng) : G.All o.calls := by
  simp only [All, Opening.calls, List.forall_mem_cons, In, true_and]; exact ⟨⟨h.2, h.1⟩, by simp⟩
theorem plan {q : P.Plan} (n : q.n < 2 ^ 12) (g : q.g < groups q.n) (s : q.sm < 2 ^ 64) (a : q.acc < 2 ^ 16) (r : q.rem < 2 ^ 16)
    (i : ∀ x, q.id = some x → G.id x) (w : q.w < 2 ^ 52) (c : q.cap ≤ q.w) (l : q.lmax < 2 ^ 56) : G.All q.calls := by
  simp only [All, Plan.calls, List.forall_mem_cons, In, true_and]; unfold groups at g; exact ⟨by omega, i, by omega, by simp⟩
theorem signed {s ps} (h : G.tx s ps) : G.All (P.scalls s ps) := G.app (List.forall_mem_cons.mpr
  ⟨⟨h.br, h.n, h.R, h.vbal, h.as, h.outs, h.lams⟩, List.forall_mem_singleton.mpr h.rest⟩) (G.maps h.parts)
theorem witness {ch ms} {x : P.Mined} {k q pc w} (hk : k < groups x.f.sd.n) (ok : x.Ok) (fm : G.tx x.f.sd x.f.parts)
    (r : Rel (stmt ch ms x.f) k q pc w) (g : w.Rng x.f) : G.All (w.calls x.f k) := by
  have n := fm.n
  have e := G.eras ok.eras
  have il := ix_le (P := P) (b := x.f.sd.br) ok.since
  have dT := G.dT x.f.sd.br
  have dP := G.dP
  have dF := G.dF
  have nu := g.nums
  have pv := prev_lt hk
  have bal := r.bal
  refine G.app (G.app (G.app ?_ (G.climbs _ _ _ _ (by omega))) (G.plan n hk (by show w.sm < _; omega) nu.1 nu.2.1 (fun i h =>
    G.rest_id _ fm.rest i (List.mem_of_mem_head? h)) (by
      have a := r.chg; have := (r.vlt 0 two_pos).2; have := ok.fee1
      simp only [stmt] at a; show w.w < _; split_ifs at a <;> omega) r.cap r.lmx)) (G.flat fun i hi => ?_)
  · simp only [All, Wit.Bc, List.forall_mem_cons, In, true_and]; unfold groups at pv; exact ⟨by omega, r.tm.1, by simp⟩
  have hi := List.mem_range.mp hi
  obtain ⟨⟨j, -⟩, p, rd⟩ := g.ins i hi
  have y : ∀ f < 2 ^ 32, G.In (w.ycall i f) := fun f hf => by unfold Wit.ycall; split_ifs <;> exact hf
  refine G.app (G.app (G.app (G.opening ⟨(r.vlt i hi).1, j⟩) ?_) (G.climbs _ _ _ _ (by omega))) (G.flat fun f hf => ?_)
  · simp only [All, List.forall_mem_cons]
    exact ⟨y _ (by omega), y _ (by omega), ⟨by omega, (r.vlt i hi).2⟩, by simp⟩
  · obtain ⟨s, l⟩ := rd f (List.mem_range.mp hf)
    exact List.forall_mem_cons.mpr ⟨s, G.climbs _ _ _ _ (by omega)⟩

variable {G} {V : View P} {ws : List (View.Ring P)}
/-- Every clear or witness call of a clean view is in range. -/
theorem all_in (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) : G.All (V.all ws) ∧ G.All V.short := by
  have dT := G.dT
  have dP := G.dP
  refine ⟨G.app (G.app (G.app (G.app (G.app (G.flat fun x hx => G.app (G.tree _ _ _ _ (by have := dT x.f.sd.br; omega)) (G.app (G.flat fun g _ =>
    G.app (G.flat fun _ _ => G.tree _ _ _ _ G.dF) (G.maps fun j _ => ?_)) ?_)) (G.maps fun m hm => ?_))
    (G.flat fun z hz => G.flat fun g hg => ?_)) (G.flat fun φ hφ => List.forall_mem_cons.mpr ⟨?_,
      G.app (G.tree _ _ _ _ (by omega)) (G.flat fun p hp => ?_)⟩))
    (G.flat fun o ho => G.app (G.opening (rg.named o ho)) (G.maps fun f hf => G.eras (List.mem_range.mp hf))))
    (G.flat fun z hz => G.flat fun g hg => ?_), G.app (G.app (G.app (G.flat fun x hx => ?_) (G.maps fun m hm => ?_))
    (G.flat fun z hz => G.app (G.signed (rg.log z hz)) (G.maps fun _ _ => trivial))) (G.flat fun _ _ => G.maps fun _ _ => trivial)⟩
  · have k := fun j => (key_le (P := P) (F (pre V.ch x.f.l) g) (fun y hy => View.filed_le cl g y (by
      obtain ⟨x, hx, h⟩ := mem_F.mp hy
      exact mem_F.mpr ⟨x, (mem_pre.mp hx).1, h⟩)) j).trans_lt G.top
    exact ⟨k _, k _, k _, k _⟩
  · have := G.eras (cl.valid.each x hx).eras
    have := ix_le (P := P) (b := x.f.sd.br) (cl.valid.each x hx).since
    simp only [All, List.forall_mem_cons, In]; exact ⟨by omega, by omega, by simp⟩
  · exact ⟨by omega, (cl.valid.mints m hm).2.2.1⟩
  · have ok := cl.approved z hz
    have hg := List.mem_range.mp hg
    have := ok.bal g hg; have := ok.wlt; have := ok.cap; have := ok.vout (2 * g)
    exact G.plan ok.few hg (by show z.2.sm g < _; omega) (ok.nums g hg).1 (ok.nums g hg).2 (fun i h => G.rest_id _ (rg.log z hz).rest i
      (List.mem_of_mem_head? h)) (by simp only [Req.plan, Req.wg]; split_ifs <;> omega)
      (by simp only [Req.plan, Req.wg]; split_ifs <;> omega) ok.lmx
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (rg.files φ hφ)
    show _ < _; omega
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr trivial⟩
    unfold File.lc; split_ifs; exacts [trivial, List.mem_range.mp hp]
  · rw [View.ch, List.zip_map_left] at hz
    obtain ⟨⟨it, w⟩, hy, rfl⟩ := List.mem_map.mp hz
    have m := (List.of_mem_zip hy).1
    have r := List.forall₂_zip hw hy g (List.mem_range.mp hg)
    exact G.witness (List.mem_range.mp hg) (cl.valid.each _ (List.mem_map_of_mem m)) (rg.forms _ (List.mem_map_of_mem m)) r.1 r.2
  · have f := rg.forms _ (List.mem_map_of_mem hx)
    have := f.n; have := f.as.1
    unfold groups at this
    refine G.app (G.signed f) (G.app (List.forall_mem_cons.mpr ⟨⟨by omega, f.as.2⟩, List.forall_mem_singleton.mpr trivial⟩)
      (G.flat fun g hg => ?_))
    have := List.mem_range.mp hg
    unfold groups at this
    simp only [All, alc, List.forall_mem_cons, In, true_and]; exact ⟨by omega, by simp⟩
  · have := cl.valid.mints m hm
    exact ⟨by omega, by omega⟩
/-- Four events on witnesses in range, from no collision among calls IN RANGE. -/
theorem four (cl : V.Clean) (rg : V.Rng G) (hw : V.WitsR ws) {C C1} (nc : NC P (G.only C))
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only C1)) (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) :
    (∀ c ⊆ V.named, ¬ V.Sup c) ∧ ¬ V.Dbl ∧ ¬ V.Dev ∧ ∀ Hon, V.Thf Hon → V.Fg Hon ws :=
  View.four cl hw.wits nc s1 (G.sub_only (all_in cl rg hw).1 hC) (G.sub_only (all_in cl rg hw).2 hC1)
end Fm
end BranchLedgers.Par
