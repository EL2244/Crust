import Ledger.PlanConstruction
import Ledger.MintRules
import Ledger.Tree
/-! When Prove answers (any H). -/
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat} {K : Keys Nat} {q : Req Nat} {z : Nat}
  {dec : Nat → Nat} {memo : List Nat}

theorem shown_concat (ch : Chain) (b) : shown P (ch ++ [b]) =
    shown P ch ++ b.flatMap fun Y => Y.pairs.map fun p => ⟨ch.length / P.E, Y.e, p⟩ := by
  simp [shown, forms_concat, List.flatMap_map]
theorem RulesM.init {ch : Chain} {b} (h : RulesM P (ch ++ [b])) : RulesM P ch := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp at h1; omega, fun c hc => h2 c (by simp [hc]),
    fun x hx => h3 x (by rw [forms_concat]; exact List.mem_append_left _ hx), ?_⟩
  rw [N4, shown_concat] at h4; exact (List.pairwise_append.1 h4).1
theorem RulesM.take {ch : Chain} (h : RulesM P ch) (ℓ) : RulesM P (ch.take ℓ) := by
  induction ch using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton ch b ih =>
    by_cases l : ℓ ≤ ch.length
    · rw [List.take_append_of_le_length l]; exact ih h.init
    · rw [List.take_of_length_le (by simp; omega)]; exact h
theorem F_len' (hP : P.Ok) {ch : Chain} (h : ∀ b ∈ ch, (leaves b).length ≤ P.ν) (f) :
    (F P ch f).length ≤ (min ch.length (f * P.E + P.E) - f * P.E) * P.ν := by
  induction ch using List.reverseRecOn with
  | nil => simp [F, shown, forms]
  | append_singleton ch b ih =>
    have ih := ih fun c hc => h c (by simp [hc])
    simp only [F, shown_concat, List.filter_append, List.length_map, List.length_append] at ih ⊢
    by_cases e : ch.length / P.E = f
    · have a := Nat.div_add_mod ch.length P.E
      have c := Nat.mod_lt ch.length (show 0 < P.E by have := hP.L; omega)
      rw [e, Nat.mul_comm] at a
      have l : ∀ b : List Form, (b.flatMap fun Y => Y.pairs.map
          fun p => (⟨ch.length / P.E, Y.e, p⟩ : Shown)).length ≤ (leaves b).length := by
        intro b; induction b <;> simp_all [leaves]; omega
      have := (List.length_filter_le (fun x : Shown => x.y = f) _).trans ((l b).trans (h b (by simp)))
      rw [show min (ch.length + [b].length) (f * P.E + P.E) - f * P.E =
        (min ch.length (f * P.E + P.E) - f * P.E) + 1 by simp; omega, Nat.succ_mul]
      omega
    · rw [(List.filter_eq_nil_iff (l := b.flatMap _)).2 (by
        intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha
        obtain ⟨_, _, _, _, rfl⟩ := ha; simpa using e)]
      exact ih.trans (Nat.mul_le_mul_right _ (by omega))
theorem F_len (hP : P.Ok) {ch : Chain} (h : RulesM P ch) (f) : (F P ch f).length ≤ P.E * P.ν :=
  (F_len' hP h.2.1 f).trans (Nat.mul_le_mul_right _ (by omega))

theorem readOf_ok (hP : P.Ok) {c : Chain} (hc : RulesM P c) {x f r} (hf : f < ep P c.length)
    (h : readOf P H c x f = some r) : r.Ok P H x f (hist P H c) ∧ x ∉ 0 :: F P c f := by
  simp only [readOf, Option.ite_none_left_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨n, g, hg, rfl⟩ := h
  have p := List.find?_some hg; have m := List.mem_of_find?_eq_some hg
  simp only [decide_eq_true_eq] at p
  have e : (files P H c (ep P c.length)).getD f [] = file H (F P c f) := by simp [files, List.getD, hf]
  obtain ⟨a, b⟩ := paths_complete (P := P) (H .hn) (ls := files P H c (ep P c.length)) (i := f)
    (x := H .gap [g.1, g.2])
    (by have := hc.1; have := ep_le (P := P) (le_refl c.length); have := Nat.div_le_self c.length P.E
        simp [files]; omega) (by simpa [files])
    (by rw [e]; have := gaps_len (F P c f); have := F_len hP hc f; have := hP.cap; simp [file]; omega)
    (by rw [e]; exact List.mem_map.2 ⟨g, m, rfl⟩)
  exact ⟨⟨b, p.1, p.2, a⟩, by simp [n]; omega⟩
theorem readOf_some {c : Chain} {x f} (h : x ∉ 0 :: F P c f) : ∃ r, readOf P H c x f = some r := by
  simp only [List.mem_cons, not_or] at h
  obtain ⟨g, m, p⟩ := gap_exists h.1 h.2
  rw [← Option.isSome_iff_exists]
  simp only [readOf, if_neg h.2, Option.isSome_map, List.find?_isSome]
  exact ⟨g, m, by simpa using p⟩
/-- the tests that Prove makes on an input -/
abbrev Found (P : Params) (H : Hash Nat) (c : Chain) (N : Full Nat) : Prop := born c (N.cm H) < c.length ∧
  ∀ f ∈ List.range' (born c (N.cm H) / P.E) (ep P c.length - born c (N.cm H) / P.E), N.nf H f ∉ 0 :: F P c f
theorem evid_path (hP : P.Ok) {c : Chain} (hc : RulesM P c) {N : Full Nat} (h : born c (N.cm H) < c.length) :
    Climbs P (H .nd) (N.cm H) (evid P H c N).π (rt P H c) ∧
      (evid P H c N).birth P = born c (N.cm H) / P.E := by
  have e : (c.map leaves).getD (born c (N.cm H)) [] = leaves c[born c (N.cm H)] := by simp [List.getD, h]
  obtain ⟨a, b⟩ := paths_complete (P := P) (H .nd) (ls := c.map leaves) (i := born c (N.cm H)) (x := N.cm H)
    (by simpa using hc.1.le) (by simpa)
    (by rw [e]; have := hc.2.1 _ (List.getElem_mem h); have := hP.cap
        have := Nat.le_mul_of_pos_left P.ν (show 0 < P.E by have := hP.L; omega); omega)
    (by rw [e]; exact of_decide_eq_true (List.findIdx_getElem (w := h)))
  simp only [evid, Evid.birth, if_pos h]; exact ⟨a, by rw [b]⟩
theorem evid_iff (hP : P.Ok) {c : Chain} (hc : RulesM P c) {N : Full Nat} :
    (Climbs P (H .nd) (N.cm H) (evid P H c N).π (rt P H c) ∧ ∀ f < ep P c.length,
      (evid P H c N).birth P ≤ f → ∃ r ∈ (evid P H c N).reads, r.Ok P H (N.nf H f) f (hist P H c)) ↔
    Found P H c N := by
  by_cases h : born c (N.cm H) < c.length
  · obtain ⟨a, b⟩ := evid_path hP hc h
    rw [b]; simp only [evid, if_pos h, List.mem_filterMap, Found, List.mem_range'_1] at a ⊢
    constructor
    · refine fun g => ⟨h, fun f hf => ?_⟩
      obtain ⟨r, ⟨f', hf', e⟩, ok⟩ := g.2 f (by omega) hf.1
      have := readOf_ok hP hc (by omega) e
      rw [← ok.1, this.1.1]; exact this.2
    · refine fun g => ⟨a, fun f h1 h2 => ?_⟩
      obtain ⟨r, e⟩ := readOf_some (H := H) (g.2 f (by omega))
      exact ⟨r, ⟨f, by omega, e⟩, (readOf_ok hP hc h1 e).1⟩
  · have := hP.d; simp [evid, h, Climbs, Found]; omega
theorem evid_len {c : Chain} {N : Full Nat} (h : Found P H c N) :
    (evid P H c N).reads.length = ep P c.length - born c (N.cm H) / P.E := by
  simp only [evid, if_pos h.1]
  rw [List.length_filterMap_eq_countP, List.countP_eq_length.2, List.length_range']
  intro f hf; obtain ⟨r, e⟩ := readOf_some (H := H) (h.2 f hf); simp [e]

theorem build_iff (hP : P.Ok) {c : Chain} (hc : RulesM P c) (ok : q.Ok P H K) {sig fee} :
    (build P H (plan P H K q z dec memo) sig c fee).WitV P H (anchor P H c) ↔
    ep P c.length ≤ q.eb ∧ fee ≤ q.cap ∧ ∀ x ∈ (plan P H K q z dec memo).cells,
      (∀ N ∈ x.ins, Found P H c N) ∧
      (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K := by
  have hc0 := Req.c_pos hP ok
  have key : ∀ (x : Cell Nat) (i : Inst), i.e = ep P c.length →
      let w : Wit := ⟨x, rt P H c, hist P H c, x.ins.map (evid P H c)⟩
      (V7 P H w ∧ V8 P H i w ↔ (∀ N ∈ x.ins, Found P H c N) ∧
        (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K) := by
    intro x i e w
    have s : w.spends = x.ins.map fun N => (N, evid P H c N) := by
      simp only [w, Wit.spends]; induction x.ins <;> simp_all
    have t : (∀ N ∈ x.ins, Found P H c N) → w.ev.map (·.reads.length) =
        x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E := fun h => by
      simp only [w, List.map_map]; exact List.map_congr_left fun N m => evid_len (h N m)
    simp only [V7, V8, s, List.forall_mem_map, e]
    constructor
    · rintro ⟨⟨_, a⟩, b, d⟩
      have := fun N m => (evid_iff hP hc).1 ⟨a N m, b N m⟩
      exact ⟨this, t this ▸ d⟩
    · rintro ⟨a, d⟩
      have := fun N m => (evid_iff hP hc).2 (a N m)
      exact ⟨⟨by simp [w], fun N m => (this N m).1⟩, fun N m => (this N m).2, (t a).symm ▸ d⟩
  simp only [WForm.WitV, build_c]
  constructor
  · intro h
    have a := (h 0 hc0).2.2.2.2.1.2.1
    have b := ((h (q.c P - 1) (by omega)).2.2.2.2.1.2.2 (fee, _)
      (by simp only [Form.inst, build_c]; rw [if_pos (by omega)]; rfl)).1
    rw [build_v hc0] at a; rw [build_v (by omega)] at b
    refine ⟨a, by simpa [pcell, show q.c P - 1 + 1 = q.c P by omega] using b, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    have := (h j hj).2.2.2.2.2.2; rw [build_v hj] at this
    exact (key _ _ rfl).1 this
  · rintro ⟨a, b, h⟩ j hj
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := build_V (z := z) (dec := dec) (memo := memo) (sig := sig) hP ok a b hj
    refine ⟨v1, v2, v3, v4, v5, v6, ?_⟩
    rw [build_v hj]
    exact (key _ _ rfl).2 (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
end PrunedLedger
