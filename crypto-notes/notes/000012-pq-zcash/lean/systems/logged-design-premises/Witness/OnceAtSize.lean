import Wallet.CompressingInstances
/-! once at the design's timing (E = 2^15, lag 512, life 4096, trees of depth 25 + 15, mints after 100 blocks), with the injective toy h.
p is mined in the last block it can reach, h* + 6143. The wait of 6144 shows it; one block less does not. -/
open TapeTheorems
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace WitnessLedger.AtSize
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
def rq (i lmax : ℕ) : R.Req := ⟨0, 2, 1, 0, [], [2 * (12 ^^^ 7), 9], ψ.kd, ψ, (60 + i + ·), 0, 1, 0, 7, 2, lmax,
  fun j => if j = 0 then some (note i) else none, fun j => if j = 0 then R.h (.ow 27 (R.pk ψ.kd 10 11)) else z (2 - j), fun j => if j = 1 then 3 else 0,
  fun g => if g = 0 then some 0 else none⟩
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
def lg : Log R := [(14, rq 0 2200), (14, rq 1 6296)]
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
/-- once at the design's timing, for any h* and near, with the wait shortened by d. -/
def OnceAt (d : ℕ) : Prop := ∀ {n n' es es' ms ms' C C1} (_ : Ctx (P := R) n es ms C C1) (_ : Ctx n' es' ms' C C1) (A : Wal R) {hs nr l0 : ℕ}
    (_ : hs + nr + R.Λ ≤ l0 + d) (scanned : A.Pr → Tm → A.Vr → Prop) (Shown : R.Rest → A.Sr → Prop)
    (_ : ∀ par kd vr, scanned par kd vr → ∀ e ∈ es', e.x.t < l0 → ∀ o iv w sr, A.Pass0 par kd vr e.x.f o iv w sr → Shown e.x.f.sd.rest sr)
    (_ : tree (chain es') ms' l0 ⊆ C) {q : R.Req} {Rq} (_ : Only es ms q Rq)
    (_ : ∀ l rt, Rq l rt → l0 ≤ l ∧ ∃ Y my, rt = root Y my l ∧ root Y my l0 = root (chain es') ms' l0 ∧ tree Y my l ⊆ C ∧ tree Y my l0 ⊆ C)
    {p : R.Req} (_ : p.Ok) (_ : p.wide ⊆ C) (_ : p.short ⊆ C1) {par kd vr iv sr} (_ : A.Kept par kd vr p iv sr)
    (_ : scanned par kd vr) (_ : Kind p hs nr es es' ms ms' C C1)
    {eq ep} (_ : eq ∈ es) (_ : eq.x.f.sd.as = q.as) (_ : ep ∈ es) (_ : ep.x.f.sd.as = p.as), Shown p.rest sr
theorem once0 : OnceAt 0 := fun Z X A _ _ _ w => once Z X A w
def scans : A.Pr → Tm → A.Vr → Prop := fun _ k vr => k = ψ.kd ∧ vr = (7 : ℕ)
def relq : ℕ → Tm → Prop := fun l rt => l = 6296 ∧ rt = root ch ms 6296
theorem tree_q : tree ch ms 6296 ⊆ C := fun _ c => ctx.vsub e1 (.tail _ (.head _)) (List.mem_append_left _ c)
/-- The hypotheses other than the wait, for a scan up to any l0 ≤ 6296 whose tree is listed. -/
theorem met {l0} (t0 : tree ch ms l0 ⊆ C) (le : l0 ≤ 6296) :
    OnceHyp 6297 6297 es es ms ms C C1 A 152 2048 l0 scans (Rows A scans es l0) (rq 1 6296) relq (rq 0 2200) () ψ.kd (7 : ℕ) () true e1 e0 :=
  have nf : NoFg es (· = 14) lg := both (fun _ _ _ _ _ e _ => ⟨_, e ▸ .head _, rfl⟩) fun _ _ _ _ _ e _ => ⟨_, e ▸ .tail _ (.head _), rfl⟩
  ⟨ctx, ctx, rows_rows _ _ _ _, t0, both (fun e => absurd e apart) fun _ => ⟨rfl, rfl, rfl⟩,
    by rintro _ _ ⟨rfl, rfl⟩; exact ⟨le, ch, ms, rfl, rfl, tree_q, t0⟩, okq 0 2200 (by decide), (logged _ (.head _)).1, (logged _ (.head _)).2,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, .near (· = 14) lg ⟨rfl, fun _ c => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ c)), few, logged,
      List.forall_mem_cons.mpr ⟨fun _ _ => rfl, List.forall_mem_singleton.mpr fun _ e => absurd e.symm apart⟩⟩ nf nf le_rfl,
    .tail _ (.head _), rfl, .head _, rfl⟩
/-- **Witness at the design's timing.** Every hypothesis of once, with h* = 152, a wait of 6144, and p mined at h* + 6143. -/
theorem once_at_size : OnceHyp 6297 6297 es es ms ms C C1 A 152 2048 (152 + 6144) scans (Rows A scans es (152 + 6144)) (rq 1 6296) relq (rq 0 2200)
      () ψ.kd (7 : ℕ) () true e1 e0 ∧
    152 + 2048 + R.Λ ≤ 152 + 6144 ∧ (rq 0 2200).as ≠ (rq 1 6296).as ∧ e0.x.t = 152 + 6143 ∧ e1.x.t = 152 + 6144 :=
  ⟨met tree_q le_rfl, le_rfl, apart, rfl, rfl⟩
/-- **Mutant fails.** A wait of 6143 blocks: both plans are mined and no row was due. -/
theorem not_once1 : ¬ OnceAt 1 := fun O => by
  have h := met (l0 := 6295) (fun _ c => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ c)))) (by decide)
  obtain ⟨_, _, _, -, e, m, lt, -⟩ := O h.Z h.X A (hs := 152) (nr := 2048) (l0 := 6295) le_rfl _ _ h.rows h.t4 h.priv h.rule h.ok h.h1 h.h2 h.k h.own h.kind h.hq h.mq h.hp h.mp
  exact both (p := fun e => ¬ e.x.t < 6295) (lt_irrefl 6295) (show ¬ 6296 < 6295 by decide) e m lt
/-- The one release of p: anchor 2200, with the chain's root there. -/
def relp : ℕ → Tm → Prop := fun l rt => l = 2200 ∧ rt = root ch ms 2200
/-- The premises of the kinds deposit (h* = 152, near 2048) and far (h* = 2200, with its wait) hold on the same chain, on which p is mined. -/
theorem kinds : Only es ms (rq 0 2200) relp ∧ (rq 0 2200).lmax ≤ 152 + 2048 ∧ (∀ l rt, relp l rt → l ≤ 2200) ∧ 2200 + 0 + R.Λ ≤ 6296 ∧
    e0 ∈ es ∧ e0.x.f.sd.as = (rq 0 2200).as :=
  ⟨both (fun _ => ⟨rfl, rfl, rfl⟩) fun e => absurd e.symm apart, le_rfl, fun _ _ h => h.1.le, le_rfl, .head _, rfl⟩
/-- A trial passes on p's change, with no collision among the opening's calls: the premises of one0, for this trial taken twice. -/
theorem one0_met : ∃ o, A.Pass0 () ψ.kd (7 : ℕ) e0.x.f o () 7 true ∧ NC R o.calls :=
  (credited A ctx (okq 0 2200 (by decide)) (logged _ (.head _)).1 (logged _ (.head _)).2 (par := ()) (kd := ψ.kd) (vr := (7 : ℕ)) (iv := ()) (sr := true)
    ⟨rfl, rfl⟩ (.head _) rfl).imp fun _ h => ⟨h, fun _ _ _ _ e => hh_inj e⟩
end WitnessLedger.AtSize
#print axioms WitnessLedger.AtSize.once_at_size
#print axioms WitnessLedger.AtSize.not_once1
