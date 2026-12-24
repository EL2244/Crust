import Wallet.CompressingInstances
/-! once without the premise Guarded.one: a held key also approves a request with p's ring and a blank part 0. That request is mined, and no row shows. -/
open TapeTheorems
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.BlankRecord
open Par Toy Toy.Tm
abbrev R : Par Tm := {P with
  E := 2 ^ 15, γ := 512, Λ := 4096, dE := 10, dT := 25, dP := 15, dF := 19, room := 2 ^ 14 - 1, mat := 100, X := 2 ^ 12
  E_pos := by decide, lag := by decide, fitT := by decide, fitP := by decide, X_ge := by decide, leaf_inj := by simp, cap := fun _ _ => some 256}
instance (a b : Slot) : Decidable (R.Passes a b) := by unfold Passes; infer_instance
instance (f : R.Form) (i : ℕ) (o : R.Opening) : Decidable (Shows f i o) := by unfold Shows; infer_instance
def A : Wal R := {MetInstances.A with}
def ψ : R.File := ⟨1, 1, fun _ => 14, fun _ => z 1, z 2, fun _ => none⟩
def note (i : ℕ) : R.Opening := ⟨ψ.kd, 3, 4, 5 + i, num (hh (.bm 0 0)), 10, i⟩
def ms : List R.Mint := minted 0 [((note 0).ow, (), 10), ((note 1).ow, (), 10)]
def rq (i lmax : ℕ) : R.Req := ⟨0, 2, 1, 0, [], [0, 9], ψ.kd, ψ, (60 + i + ·), 0, 1, 0, 7, 2, lmax,
  fun j => if j = 0 then some (note i) else none, fun j => if j = 0 then R.h (.ow 27 (R.pk ψ.kd 10 11)) else z (2 - j), fun j => if j = 1 then 3 else 0,
  fun g => if g = 0 then some 0 else none⟩
def p : R.Req := {rq 0 2200 with parts := [2 * (12 ^^^ 7), 9]}
def fm (i l t : ℕ) : R.Mined := ⟨t, (rq i l).form (90 + 2 * i + ·) l 1⟩
def pt (i l : ℕ) := (rq i l).ports (90 + 2 * i + ·) l
def ch : List R.Mined := [fm 0 2200 6295, fm 1 6296 6296]
theorem ins {i l j y} (h : (rq i l).ins j = some y) : j = 0 ∧ y = note i := by
  simp only [rq] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
theorem okq (i l) (h : i < 2 ∧ l < 9999) : (rq i l).Ok := by
  refine ⟨le_rfl, by simp [rq], by simp [rq], by simp [rq], h.2.trans (by decide), by simp [rq], fun j o e => ?_, fun j => ?_, ⟨rfl, rfl⟩,
    fun g hg => ?_, fun _ _ => by simp [rq]⟩
  · rw [(ins e).1, (ins e).2]
    exact ⟨two_pos, rfl, by simp [note], h.1.trans (by decide)⟩
  · simp only [rq]; split_ifs <;> decide
  · obtain rfl : g = 0 := by simpa [rq, groups] using hg
    simp [rq, Req.vin, Req.wg, note]
theorem seated (i l) : (rq i l).Seated := ⟨rfl, by simp [rq, ψ], fun g p h => by simp only [rq, ψ] at h ⊢; split_ifs at h; cases h; simp [*],
  fun g hg => by obtain rfl : g = 0 := by simpa [rq, groups] using hg
                 simp [rq, ψ, Step], rfl⟩
theorem valid (n) (c : List R.Mined) (s : c.Sublist ch) (b : ∀ x ∈ c, x.t < n) (n0 : 0 < n) : Valid n c ms := by
  have a1 : ch.Pairwise (·.t ≤ ·.t) := by decide +kernel
  have a2 : ∀ x ∈ ch, x.Ok := by decide +kernel
  have a3 : (slots ch).Pairwise R.Passes := by decide +kernel
  have a4 : ∀ m ∈ ms, m.t < 1 ∧ m.i < 2 ^ 10 ∧ m.v < 2 ^ 51 ∧ m.t + R.mat < 2 ^ R.dT := by decide +kernel
  refine ⟨a1.sublist s, b, fun x h => a2 x (s.subset h), a3.sublist (s.flatMap _), fun m h => (a4 m h).imp_left (by omega), by decide +kernel, fun t _ => ?_⟩
  have u : load c t ≤ 4 := (((List.filter_sublist.trans s).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans (by decide +kernel)
  have v : (ms.filter (·.t + R.mat = t)).length ≤ 2 := List.filter_sublist.length_le
  show _ ≤ 2 ^ 14 - 1; omega
theorem ready (i l n c) (h : i < 2 ∧ l < 9999) (a : l ≤ n ∧ n < l + 4096 ∧ 100 < l) (b : (note i).cm ∈ born c ms 100) : Ready n c ms (rq i l) l 1 :=
  ⟨okq i l h, seated i l, a.1, a.2.1, le_rfl, ⟨256, rfl, by show (l - 512) / 2 ^ 15 ≤ _; omega⟩, one_pos, one_le_two,
    fun _ _ _ e => ⟨0, 100, a.2.2, by decide, (ins e).2 ▸ b⟩, fun _ _ _ _ _ _ e e' _ => (ins e).1.trans (ins e').1.symm⟩
theorem w0 : ∃ w, Rel (stmt ch ms (fm 0 2200 6295).f) 0 (pt 0 2200 0) (8, 14) w := by
  obtain ⟨w, h, -⟩ := witness_exists (valid 6295 [] (List.nil_sublist _) nofun (by decide)) (ready 0 2200 6295 [] (by decide) (by decide) (by decide +kernel))
    (by decide) (by simp) (by decide) (by simp [F, slots]) (90 + 2 * 0 + ·) (fun _ => 8) id (g := 0) (by decide)
  rw [← stmt_stable [] [fm 0 2200 6295] ms [] _ (len := 6295) (by decide) (by simp [fm]) (by simp),
    ← stmt_stable _ [fm 1 6296 6296] _ [] _ (len := 6296) (by decide) (by simp [fm]) (by simp), List.append_nil, List.append_nil] at h
  exact ⟨w, h⟩
theorem unshown : ∀ j < 2, ¬ Shows (fm 0 2200 6295).f j (note 1) := by decide +kernel
theorem w1 : ∃ w, Rel (stmt ch ms (fm 1 6296 6296).f) 0 (pt 1 6296 0) (8, 14) w := by
  obtain ⟨w, h, -⟩ := witness_exists (valid 6296 [fm 0 2200 6295] (List.sublist_append_left _ [_]) (by simp [fm]) (by decide))
    (ready 1 6296 6296 _ (by decide) (by decide) (by decide +kernel)) (by decide)
    (fun _ _ _ e x m j s => by rw [List.mem_singleton.mp m, (ins e).2] at s; exact unshown j s.1 s) (by decide)
    (fun g y m => by
      obtain ⟨x, hx, i, hi, -, e⟩ := mem_F.mp m
      obtain rfl := List.mem_singleton.mp hx
      have : ∀ i < 2, R.filed ((fm 0 2200 6295).slot i) ≤ R.top := by decide +kernel
      exact e ▸ this i hi) (90 + 2 * 1 + ·) (fun _ => 8) id (g := 0) (by decide)
  rw [← stmt_stable _ [fm 1 6296 6296] _ [] _ (len := 6296) (by decide) (by simp [fm]) (by simp), List.append_nil] at h
  exact ⟨w, h⟩
noncomputable def e0 : En R := ⟨fm 0 2200 6295, pt 0 2200, fun _ => ((8, 14), w0.choose)⟩
noncomputable def e1 : En R := ⟨fm 1 6296 6296, pt 1 6296, fun _ => ((8, 14), w1.choose)⟩
noncomputable def es : List (En R) := [e0, e1]
def lg : Log R := [(14, rq 0 2200), (14, rq 1 6296), (14, p)]
noncomputable def C : List R.Cl := (es.flatMap fun e => (e.w 0).calls e.x.f 0 ++ vcalls ch ms e.x.f) ++ (ms.map (·.call) ++ (ψ.calls ++
  (lg.flatMap (·.2.wide) ++ tree ch ms 6295)))
def C1 : List R.Cl := (tieCalls (fm 0 2200 6295).f (pt 0 2200) ++ tieCalls (fm 1 6296 6296).f (pt 1 6296)) ++ (ms.map (·.alc) ++ lg.flatMap (·.2.short))
theorem s1 : NoColl (fun c => R.bits (R.h c)) C1 := fun a ha b hb x => hh_inj ((MetInstances.free_spec (g := R.bits) (C1.map hh) []
  (by decide +kernel)).2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) x)
theorem both {p : En R → Prop} (a : p e0) (b : p e1) : ∀ e ∈ es, p e := List.forall_mem_cons.mpr ⟨a, List.forall_mem_singleton.mpr b⟩
theorem g0 {e} (h : e ∈ es) {g} (l : g < groups e.n) : g = 0 := by
  have := both (p := fun e => groups e.n = 1) rfl rfl e h
  omega
theorem ctx : Ctx 6297 es ms C C1 := ⟨valid _ ch (.refl _) (by decide +kernel) (by decide), ⟨by show (ch.flatMap _).Nodup; decide +kernel, by show ∀ x ∈ ch, _; decide +kernel⟩,
  fun e h _ l => g0 h l ▸ both (p := fun e => Rel (stmt ch ms e.x.f) 0 (e.q 0) (e.r 0).1 (e.w 0)) w0.choose_spec w1.choose_spec e h,
  both (fun _ => tie_holds (okq 0 2200 (by decide)) _ _ _) fun _ => tie_holds (okq 1 6296 (by decide)) _ _ _, fun _ _ _ _ e => hh_inj e, s1,
  fun e h _ l _ c => List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, h, List.mem_append_left _ (g0 h l ▸ c)⟩),
  fun e h _ c => List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, h, List.mem_append_right _ c⟩),
  both (fun _ c => List.mem_append_left _ (List.mem_append_left _ c)) fun _ c => List.mem_append_left _ (List.mem_append_right _ c),
  fun _ h => ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h)), List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))⟩⟩
theorem logged : ∀ y ∈ lg, y.2.wide ⊆ C ∧ y.2.short ⊆ C1 := fun y h => ⟨fun _ c => List.mem_append_right _ (List.mem_append_right _
  (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, h, c⟩)))),
  fun _ c => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, h, c⟩))⟩
theorem apart : (rq 0 2200).as ≠ (rq 1 6296).as := by decide +kernel
theorem few (S : Finset ℕ) (h : ∀ q ∈ S, q < ψ.N ∧ ¬ (ψ.raw q = none ∧ ψ.Y q = 14)) : S.card < ψ.t := by
  rw [Finset.eq_empty_of_forall_notMem fun q m => (h q m).2 ⟨rfl, rfl⟩]; decide
theorem blank : ∀ e ∈ es, e.x.t < 6296 → ∀ o iv w sr, ¬ A.Pass0 () ψ.kd (7 : ℕ) e.x.f o iv w sr := both (by
  rintro - o iv w sr ⟨_, _, ⟨⟩, ⟨⟩, -, ⟨⟩, rfl, -, -, rfl, h⟩
  revert h; cases iv; decide +kernel) fun h => absurd h (by decide)
/-- All premises of once, kind near, hold at h* = 152 and l0 = 6296, with one chain for all views, except Guarded.one: the held key has also
logged another request for p's ring. That ring is mined beside q's, and the scan of all blocks below 6296 shows nothing. -/
theorem needs_one : Ctx 6297 es ms C C1 ∧ 152 + 2048 + R.Λ ≤ 6296 ∧ tree ch ms 6296 ⊆ C ∧
    Only es ms (rq 1 6296) (fun l rt => l = 6296 ∧ rt = root ch ms 6296) ∧ p.Ok ∧ A.Kept () ψ.kd (7 : ℕ) p () true ∧
    (p.kd = p.file.kd ∧ p.file.calls ⊆ C ∧ (∀ S : Finset ℕ, (∀ q ∈ S, q < p.file.N ∧ ¬ (p.file.raw q = none ∧ p.file.Y q = 14)) → S.card < p.file.t) ∧
      ∀ y ∈ lg, y.2.wide ⊆ C ∧ y.2.short ⊆ C1) ∧ (14, p) ∈ lg ∧ NoFg es (· = 14) lg ∧ p.lmax ≤ 152 + 2048 ∧
    ((14, rq 0 2200) ∈ lg ∧ (rq 0 2200).as = p.as ∧ (rq 0 2200).sd ≠ p.sd) ∧ e1.x.f.sd.as = (rq 1 6296).as ∧ e0.x.f.sd.as = p.as ∧
    ∀ e ∈ es, e.x.t < 6296 → ∀ o iv w sr, ¬ A.Pass0 () ψ.kd (7 : ℕ) e.x.f o iv w sr :=
  ⟨ctx, le_rfl, fun _ c => ctx.vsub e1 (.tail _ (.head _)) (List.mem_append_left _ c), both (fun e => absurd e apart) fun _ => ⟨rfl, rfl, rfl⟩,
    {okq 0 2200 (by decide) with}, ⟨rfl, rfl⟩,
    ⟨rfl, fun _ c => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ c)), few, logged⟩, by simp [lg],
    both (fun _ _ _ _ _ e _ => ⟨_, e ▸ .head _, rfl⟩) fun _ _ _ _ _ e _ => ⟨_, e ▸ .tail _ (.head _), rfl⟩, le_rfl,
    ⟨.head _, rfl, fun e => absurd (congrArg (·.lams) e) (by decide +kernel)⟩, rfl, rfl, blank⟩
end WitnessLedger.BlankRecord
#print axioms WitnessLedger.BlankRecord.needs_one
