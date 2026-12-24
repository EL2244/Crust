import Ledger.LeakSecretValues
/-! What opens; repeats; guards. -/
namespace PrunedLedger
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ps : List (Entry U T)}
  {ω : K Tag Nat → Nat} {L ans} {n : T → T} {log : List (Ev U)}
local notation "E" => envT (U := U) S rs
theorem α_form (e : Entry U T) (y) : ∃ t c, t ∈ [Tag.nk, .mk, .sp, .out, .fee, .pub, .gap, .an, .nd, .hn, .msg] ∧
    αOf e E y = .h t [e.co E 1 y.2, c] := by
  rcases y with ⟨y | y, i⟩ <;> exact ⟨_, _, by decide, rfl⟩
theorem op_mk {N : Full T} : Opened n (N.mk' .h) ↔ Kn n N.nk ∧ Kn n N.ak ∧ Kn n N.rcm ∧ Kn n N.ψ := by
  simp [Full.mk', Opened]
theorem sm_mk {N N' : Full T} : Same n (N.mk' .h) (N'.mk' .h) ↔
    n N.nk = n N'.nk ∧ n N.ak = n N'.ak ∧ n N.rcm = n N'.rcm ∧ n N.ψ = n N'.ψ := by simp [Full.mk', Same]
variable (G : Log P (envT (U := U) S rs) ω L ans n ps log) (hP : P.Ok)
include G hP
theorem ζ_secret {e} (he : e ∈ ps) (j) : ¬ Kn n (e.co E 6 j) := fun k => by
  obtain ⟨_, _, h⟩ := kn_co G hP he (by decide) k; simp [CoBy] at h
theorem γ_shut {e} (he : e ∈ ps) (j) : ¬ Opened n (e.γ P E j) := fun o => ζ_secret G hP he j (op3.1 o).1
theorem γ_inj {e e' j j'} (he : e ∈ ps) (he' : e' ∈ ps) (h : n (e.γ P E j) = n (e'.γ P E j')) : e = e' ∧ j = j' :=
  (co_inj G hP he he' (sm3.1 (G.fix.inj id id (γ_shut G hP he j) (γ_shut G hP he' j') h)).2.1).imp_right
    fun _ => by omega
theorem kn_γ {e j} (he : e ∈ ps) (k : Kn n (e.γ P E j)) : .job e j ∈ log ∨ .jobS e j ∈ log := by
  obtain ⟨ev, m, y, r, s⟩ := handle_row G.toPre hP id (γ_shut G hP he j) k
  have ok := (G.shown ev m).1
  rows r s <;> obtain ⟨rfl, rfl⟩ := γ_inj G hP he ok.1 (G.fix.congr s)
  exacts [.inl m, .inr m]
theorem same_rk {e e' j j'} (he : e ∈ ps) (he' : e' ∈ ps) (s : Same n (e.op P E j).rk (e'.op P E j').rk) :
    e = e' ∧ j = j' := γ_inj G hP he he' (List.cons.inj s.2).1
theorem kn_rk {e j} (he : e ∈ ps) (k : Kn n (e.op P E j).rk) :
    .job e j ∈ log ∨ .jobS e j ∈ log ∨ ∃ j', .job e j' ∈ log ∧ j = e.pred P j' := by
  rcases known_cases G.toPre hP id k with o | ⟨ev, m, y, r, s⟩
  · exact (kn_γ G hP he (op_rk.1 o).1).imp_right .inl
  · have ok := (G.shown ev m).1
    rows r s
    obtain ⟨rfl, rfl⟩ := same_rk G hP he ok.1 s; exact .inr (.inr ⟨_, m, rfl⟩)
theorem A_open {e j} (he : e ∈ ps) : Opened n ((e.op P E j).desc .h) ↔
    .job e j ∈ log ∨ .jobS e j ∈ log ∨ ∃ j', .job e j' ∈ log ∧ j = e.pred P j' :=
  ⟨fun o => kn_rk G hP he (op2.1 o).1, fun h => h.elim (fun m => (jobbed G.toPre m).A) fun h => h.elim (fun m => (jobbedS G.toPre m).1)
    fun ⟨_, m, e⟩ => e ▸ (jobbed G.toPre m).prev⟩
theorem kn_θ {e j x i} (he : e ∈ ps) (h : (x, i) ∈ e.at P E j) (k : Kn n (e.co E 1 i)) : .job e j ∈ log := by
  obtain ⟨_, m, c⟩ := kn_co G hP he (by decide) k
  simp only [CoBy] at c
  rcases c with c | ⟨_, j', _, rfl, g⟩ | c | c | c | c | c <;> first | omega | exact at_unique g h ▸ m
theorem kn_α {e j y} (he : e ∈ ps) (h : y ∈ e.at P E j) (k : Kn n (αOf e E y)) : Kn n (e.co E 1 y.2) := by
  obtain ⟨t, c, ht, q⟩ := α_form (S := S) (rs := rs) e y
  rw [q] at k; exact (op2.1 (kn_unlisted G hP ht k)).1
theorem B_open {e j} (he : e ∈ ps) (hj : j < e.q.c P) :
    Opened n (e.op P E j).B ↔ ∀ y ∈ e.at P E j, Kn n (e.co E 1 y.2) := by
  refine ⟨fun o y h => kn_α G hP he h (((op_B G.fix).1 o).1 y h), fun h => ?_⟩
  obtain ⟨y, l, q⟩ := at_ne (S := S) (rs := rs) hP hj
  have m : y ∈ e.at P E j := q ▸ .head _
  exact (jobbed G.toPre (kn_θ G hP he m (h y m))).B
theorem kn_B {e j} (he : e ∈ ps) (hj : j < e.q.c P) (k : Kn n (e.op P E j).B) :
    .job e j ∈ log ∨ ∃ j', .job e j' ∈ log ∧ j = e.pred P j' := by
  obtain ⟨y, l, q⟩ := at_ne (S := S) (rs := rs) hP hj
  have my : y ∈ e.at P E j := q ▸ .head _
  by_cases a : Kn n (αOf e E y); · exact .inl (kn_θ G hP he my (kn_α G hP he my a))
  obtain ⟨ev, m, z, r, s⟩ := handle_row G.toPre hP id (fun o => a (((op_B G.fix).1 o).1 y my)) k
  have ok := (G.shown ev m).1
  rows r s
  rename_i e' j'
  obtain ⟨y', l', q'⟩ := at_ne (S := S) (rs := rs) (e := e') (j := e'.pred P j') hP (Nat.mod_lt _ (by have := ok.2; omega))
  rw [B_eq, B_eq, q, q'] at s
  have s := G.fix.inj' a (List.cons.inj s.2).1
  obtain ⟨_, _, _, u⟩ := α_form (S := S) (rs := rs) e y
  obtain ⟨_, _, _, u'⟩ := α_form (S := S) (rs := rs) e' y'
  rw [u, u'] at s
  obtain ⟨rfl, i⟩ := co_inj G hP he ok.1 (sm2.1 s).2.1
  have my' : (y'.1, y.2) ∈ e.at P E (e.pred P j') := by rw [q', show y.2 = y'.2 by omega]; exact .head _
  exact .inr ⟨j', m, at_unique my my'⟩
theorem rest_open {e j} (he : e ∈ ps) (hj : j < e.q.c P) :
    Opened n ((e.op P E j).rest .h) ↔ Kn n (e.op P E j).B :=
  (op_rest G.fix).trans (and_iff_left_of_imp fun k =>
    (kn_B G hP he hj k).elim (fun m => (jobbed G.toPre m).ρ) fun ⟨_, m, _⟩ => (jobbed G.toPre m).ρ)
theorem ρ_open {e} (he : e ∈ ps) : Opened n (e.ρ E) ↔ Kn n (e.co E 7 1) :=
  op2.trans (and_iff_left_of_imp fun k => by
    obtain ⟨_, m, c⟩ := kn_co G hP he (by decide) k
    simp only [CoBy] at c
    rcases c with c | c | c | c | c | ⟨_, _, rfl⟩ | c <;> try omega
    have := (jobbed G.toPre m).g; simp only [Entry.cell, pcell, if_true] at this; exact this)
theorem kn_s {e i} (he : e ∈ ps) (k : Kn n (e.co E 2 i)) : ∃ j x, .job e j ∈ log ∧ (.inr x, i) ∈ e.at P E j := by
  obtain ⟨_, m, c⟩ := kn_co G hP he (by decide) k
  simp only [CoBy] at c
  rcases c with c | c | ⟨_, j, x, rfl, h⟩ | c | c | c | c <;> first | omega | exact ⟨j, x, m, h⟩
theorem pad_open {e i} (he : e ∈ ps) : Opened n (e.pad E i) ↔ Kn n (e.co E 2 i) :=
  op2.trans (and_iff_right_of_imp fun k => have ⟨_, _, m, _⟩ := kn_s G hP he k; (jobbed G.toPre m).ρ)
omit hP in
theorem told_kn {ev N} (m : ev ∈ log) (t : Tells P E ev N) : Kn n N.pk ∧ Kn n N.ψ := by
  rcases t with rfl | ⟨e, j, k, i, rfl, h⟩
  · exact ⟨(G.shown _ m).2 _ (by simp [Ev.terms]), (G.shown _ m).2 _ (by simp [Ev.terms])⟩
  · exact ((jobbed G.toPre m).ins k N i h).imp_right (·.1)
theorem kn_rcm {e N} (he : e ∈ ps) (h : e.Makes P E N) (k : Kn n N.rcm) : Kn n N.pk ∧ Kn n N.ψ := by
  rcases h with ⟨i, x, a, rfl⟩ | ⟨fee, rfl⟩ <;> obtain ⟨_, m, c⟩ := kn_co G hP he (by decide) k <;> simp only [CoBy] at c
  · rcases c with c | c | c | ⟨_, x', a', t⟩ | c | c | c <;> try omega
    cases a.symm.trans a'; exact told_kn G m t
  · rcases c with c | c | c | c | c | c | ⟨_, _, _, t⟩ <;> try omega
    have := told_kn G m t; exact this
theorem κ_open {e N} (he : e ∈ ps) (h : e.Makes P E N) : Opened n (N.tri .h).κ ↔ Kn n N.rcm :=
  op2.trans (and_iff_left_of_imp fun k => (kn_rcm G hP he h k).1)
theorem cm_open {e N} (he : e ∈ ps) (h : e.Makes P E N) : Opened n ((N.tri .h).cm .h) ↔ Kn n (N.tri .h).κ :=
  (op_cm G.fix).trans (and_iff_left_of_imp fun k => by
    rcases known_cases G.toPre hP id k with o | ⟨ev, m, y, r, s⟩
    · exact (kn_rcm G hP he h (op2.1 o).1).2
    · have ok := (G.shown ev m).1
      rows r s <;> rcases h with ⟨i, x, a, rfl⟩ | ⟨fee, rfl⟩ <;>
        obtain ⟨rfl, q⟩ := co_inj G hP he ok.1 (sm2.1 s).2.1 <;> try omega
      · rename_i i' g; cases show i = i' by omega
        exact G.fix.known (extra_open G.toPre m (.pad _ _ _ _ g))
      · rename_i j g; cases show j = e.q.c P - 1 by omega
        exact G.fix.known (jobbed G.toPre m).A)
theorem pk_open {a k} : Opened n (pkOf E a k) ↔ Kn n (akOf E a (((E).K a).β k)) ∧ Kn n (((E).K a).nk k) :=
  op2.trans (and_congr_right' ⟨fun h => op1.1 (kn_unlisted G hP (by decide) h), fun h => G.fix.known (op1.2 h)⟩)
theorem nf_open {N : Full T} {f} : Opened n (N.nf .h f) ↔ Kn n N.nk ∧ Kn n N.ak ∧ Kn n N.rcm ∧ Kn n N.ψ :=
  op2.trans ((and_iff_left (G.fix.kw _)).trans
    ⟨fun h => op_mk.1 (kn_unlisted G hP (by decide) h), fun h => G.fix.known (op_mk.2 h)⟩)

/-! repeats -/
theorem sk_inj {a a'} (h : n ((E).sk a) = n ((E).sk a')) : a = a' := by
  have : 2 * a.1 = 2 * a'.1 := G.fix.inj id id id id h
  exact Fin.ext (by omega)
theorem key3_same {a a' c k c' k'} (ha : .corrupt a ∉ log)
    (s : Same n (.h .key [vr E a, .w c, .w k]) (.h .key [vr E a', .w c', .w k'])) : a = a' ∧ c = c' ∧ k = k' := by
  obtain ⟨-, h1, h2, h3⟩ := sm3.1 s
  exact ⟨sk_inj G hP (sm2.1 (G.fix.inj' (fun k => ha ((kn_vr G.toPre hP).1 k)) h1)).2.1, wi G.fix h2, wi G.fix h3⟩
theorem key3_inj {a a' c k c' k'} (ha : .corrupt a ∉ log) (ha' : .corrupt a' ∉ log)
    (h : n (.h .key [vr E a, .w c, .w k]) = n (.h .key [vr E a', .w c', .w k'])) : a = a' ∧ c = c' ∧ k = k' :=
  key3_same G hP ha (G.fix.inj id id (fun o => ha ((kn_vr G.toPre hP).1 (op3.1 o).1))
    (fun o => ha' ((kn_vr G.toPre hP).1 (op3.1 o).1)) h)
theorem key3_sec {a a' c k c' k'} (u : ¬ Kn n (.h .key [vr E a, .w c, .w k]))
    (h : n (.h .key [vr E a, .w c, .w k]) = n (.h .key [vr E a', .w c', .w k'])) : a = a' ∧ k = k' :=
  have := key3_same G hP (fun m => u (G.fix.known (op3.2 ⟨(kn_vr G.toPre hP).2 m, G.fix.kw _, G.fix.kw _⟩))) (G.fix.inj' u h)
  ⟨this.1, this.2.2⟩
theorem ak_same {a k a' k'} (o : ¬ Opened n (akOf E a (((E).K a).β k)))
    (s : Same n (akOf E a (((E).K a).β k)) (akOf E a' (((E).K a').β k'))) : a = a' ∧ k = k' :=
  key3_sec G hP (fun h => o ((op_ak G.fix).2 h)) (sm2.1 s).2.2
theorem pk_inj {a k a' k'} (o : ¬ Opened n (pkOf E a k)) (o' : ¬ Opened n (pkOf E a' k'))
    (h : n (pkOf E a k) = n (pkOf E a' k')) : a = a' ∧ k = k' := by
  obtain ⟨-, h1, h2⟩ := sm2.1 (G.fix.inj id id o o' h)
  by_cases u : Kn n (akOf E a (((E).K a).β k))
  · have v : ¬ Kn n (((E).K a).nk k) := fun v => o ((pk_open G hP).2 ⟨u, v⟩)
    exact key3_sec G hP v (sm1.1 (G.fix.inj' (fun w => v (op1.1 (kn_unlisted G hP (by decide) w))) h2)).2
  · exact ak_same G hP (fun w => u (G.fix.known w)) (G.fix.inj' u h1)
theorem A_inj {e j e' j'} (he : e ∈ ps) (he' : e' ∈ ps) (o : ¬ Opened n ((e.op P E j).desc .h))
    (s : Same n ((e.op P E j).desc .h) ((e'.op P E j').desc .h)) : e = e' ∧ j = j' :=
  same_rk G hP he he' (G.fix.inj' (fun k => o ((A_open G hP he).2 (kn_rk G hP he k))) (sm2.1 s).2.1)
theorem cm_same {e N N'} (he : e ∈ ps) (h : e.Makes P E N) (o : ¬ Opened n ((N.tri .h).cm .h))
    (s : Same n ((N.tri .h).cm .h) ((Note.tri .h N').cm .h)) : n N.rcm = n N'.rcm ∧ N.v = N'.v :=
  ⟨(sm2.1 (G.fix.inj' (fun k => o ((cm_open G hP he h).2 k)) (sm3.1 s).2.1)).2.1, wi G.fix (sm3.1 s).2.2.2⟩
theorem nf_iff {a k N f a' k' N' f'} (ha : .corrupt a ∉ log) (ha' : .corrupt a' ∉ log)
    (o : ¬ Opened n ((((E).K a).full .h k N).nf .h f)) (o' : ¬ Opened n ((((E).K a').full .h k' N').nf .h f')) :
    n ((((E).K a).full .h k N).nf .h f) = n ((((E).K a').full .h k' N').nf .h f') ↔
      a = a' ∧ k = k' ∧ n N.rcm = n N'.rcm ∧ n N.ψ = n N'.ψ ∧ f = f' := by
  constructor
  · intro h
    obtain ⟨-, h1, h2⟩ := sm2.1 (G.fix.inj id id o o' h)
    obtain ⟨g1, -, g2, g3⟩ := sm_mk.1 (G.fix.inj' (fun k => o (op2.2 ⟨k, G.fix.kw _⟩)) h1)
    have := key3_inj G hP ha ha' g1
    exact ⟨this.1, this.2.2, g2, g3, wi G.fix h2⟩
  · rintro ⟨rfl, rfl, h1, h2, rfl⟩
    exact G.fix.congr (sm2.2 ⟨rfl, G.fix.congr (sm_mk.2 ⟨rfl, rfl, h1, h2⟩), rfl⟩)
/-- the guard of ak: β becomes known only with r -/
theorem guard {e j b} (he : e ∈ ps) (hb : b ∈ e.βs P E j) (k : Kn n b) :
    .corrupt e.a ∈ log ∨ ∃ e' j', .jobS e' j' ∈ log ∧ e'.a = e.a := by
  have co : ∀ r i, r = 4 ∨ r = 5 → Kn n (e.co E r i) → ∃ e' j', .jobS e' j' ∈ log ∧ e'.a = e.a := fun r i h k => by
    obtain ⟨_, m, c⟩ := kn_co G hP he (by omega) k
    simp only [CoBy] at c
    rcases c with c | c | c | c | ⟨_, j, rfl, _⟩ | c | c <;> first | omega | exact ⟨_, _, m, rfl⟩
  rcases List.mem_append.1 (βs_eq e j ▸ hb) with g | g
  · obtain ⟨⟨y | y, i⟩, hy, rfl⟩ := List.mem_map.1 g
    · refine (em _).imp_right fun c => ?_
      obtain ⟨ev, m, z, r, s⟩ := handle_row G.toPre hP id (fun o => c ((kn_vr G.toPre hP).1 (op3.1 o).1)) k
      rows r s
      · exact absurd (congrArg List.length s.2) (by simp)
      · exact absurd (key3_same G hP c s).2.1 (by decide)
      · exact absurd (congrArg List.length s.2) (by simp)
      · exact ⟨_, _, m, (key3_same G hP c s).1.symm⟩
    · exact .inr (co _ _ (.inl rfl) k)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 g; exact .inr (co _ _ (.inr rfl) k)
end PrunedLedger
