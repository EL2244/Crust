import Ledger.EventListings
/-! What is shown, and what stays secret. -/
namespace PrunedLedger
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ps : List (Entry U T)}
  {ω : K Tag Nat → Nat} {L ans} {n : T → T} {log : List (Ev U)}
local notation "E" => envT (U := U) S rs
theorem op1 {t x} : Opened n (.h t [x]) ↔ Kn n x := by simp [Opened]
theorem op2 {t x y} : Opened n (.h t [x, y]) ↔ Kn n x ∧ Kn n y := by simp [Opened]
theorem op3 {t x y z} : Opened n (.h t [x, y, z]) ↔ Kn n x ∧ Kn n y ∧ Kn n z := by simp [Opened]
theorem sm1 {t t' x x'} : Same n (.h t [x]) (.h t' [x']) ↔ t = t' ∧ n x = n x' := by simp [Same]
theorem sm2 {t t' x y x' y'} : Same n (.h t [x, y]) (.h t' [x', y']) ↔ t = t' ∧ n x = n x' ∧ n y = n y' := by simp [Same]
theorem sm3 {t t' x y z x' y' z'} : Same n (.h t [x, y, z]) (.h t' [x', y', z']) ↔
    t = t' ∧ n x = n x' ∧ n y = n y' ∧ n z = n z' := by simp [Same]
theorem op_rk {e : Entry U T} {j} : Opened n (e.op P E j).rk ↔
    Kn n (e.γ P E j) ∧ ∀ b ∈ e.βs P E j, Kn n (akOf E e.a b) := by rw [rk_eq]; simp [Opened]
section
variable (F : Fix ω L ans n)
include F
theorem wi {a b : Nat} (h : n (.w a) = n (.w b)) : a = b := by rw [F.w, F.w] at h; exact Tm.w.inj h
theorem op_rest {e : Entry U T} {j} : Opened n ((e.op P E j).rest .h) ↔ Kn n (e.op P E j).B ∧ Kn n (e.ρ E) := by
  show Opened n (.h _ [_, e.ρ E, .w _, .w _, .w _]) ↔ _; simp [Opened, F.kw]
theorem op_cm {t : Tri T} : Opened n (t.cm .h) ↔ Kn n t.κ ∧ Kn n t.ψ := op3.trans (by simp [show Kn n (t.v : T) from F.kw _])
theorem op_ak {a b} : Opened n (akOf E a b) ↔ Kn n b := op2.trans (and_iff_right (F.kw _))
theorem op_B {e : Entry U T} {j} : Opened n (e.op P E j).B ↔ (∀ y ∈ e.at P E j, Kn n (αOf e E y)) ∧
    (j + 1 = e.q.c P → Kn n (.h .fee [((e.chg P E 0).tri .h).κ, .w e.q.w, .w e.q.cap])) := by
  rw [B_eq]
  simp only [Opened, bArgs, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
  refine ⟨fun h => ⟨h.1.1, fun l => by simpa [l] using h.2⟩, fun h => ⟨⟨h.1, fun x hx => ?_⟩, ?_⟩⟩
  · rw [List.eq_of_mem_replicate hx]; exact F.kw _
  · split; exacts [h.2 ‹_›, F.kw _]
theorem op_tx {x : Eff T} : Opened n (x.tx .h) ↔ ∀ a ∈ x.A, Kn n a := by
  simp [Eff.tx, Eff.args, nats, Opened, or_imp, forall_and, show ∀ v : Nat, (n (v : T)).IsW from F.kw]
theorem kn_tree (t) : ∀ d (l : List T), (∀ x ∈ l, Kn n x) → Kn n (treeT t d l)
  | 0, [], _ | _ + 1, [], _ => F.kw _
  | 0, x :: _, h => h x (by simp)
  | d + 1, x :: l, h => F.known (op2.2 ⟨kn_tree t d _ fun y m => h y (List.mem_of_mem_take m),
      kn_tree t d _ fun y m => h y (List.mem_of_mem_drop m)⟩)
theorem op_an (ch) : Opened n (anchorT P ch) := by
  refine op3.2 ⟨F.kw _, kn_tree F _ _ _ ?_, kn_tree F _ _ _ ?_⟩ <;> simp only [List.forall_mem_map] <;>
    intro b _ <;> apply kn_tree F <;> simp only [List.forall_mem_map] <;> intro x _
  exacts [F.kw _, F.known (op2.2 ⟨F.kw _, F.kw _⟩)]
theorem same_co {e e' : Entry U T} {r i r' i'} (h : Same n (e.co E r i) (e'.co E r' i')) :
    Same n (e.co E 0 0) (e'.co E 0 0) ∧ 8 * i + r = 8 * i' + r' := by
  have h : (_ ++ [Tm.w _]).map n = (_ ++ [Tm.w _]).map n := h.2
  rw [List.map_append, List.map_append] at h
  obtain ⟨a, b⟩ := List.append_inj' h rfl
  refine ⟨⟨rfl, ?_⟩, wi F (List.cons.inj b).1⟩
  show (_ ++ [Tm.w _]).map n = (_ ++ [Tm.w _]).map n
  rw [List.map_append, List.map_append, a]
end

section
variable (G : Pre P (envT (U := U) S rs) ω L ans n ps log)
include G
/-- what is known after a Job -/
structure Jobbed (P : Params) (E' : Env U T) (n : T → T) (e : Entry U T) (j : Nat) : Prop where
  ρ : Kn n (e.ρ E')
  prevB : Kn n (e.op P E' (e.pred P j)).B
  prev : Opened n ((e.op P E' (e.pred P j)).desc .h)
  B : Opened n (e.op P E' j).B
  A : Opened n ((e.op P E' j).desc .h)
  g : Kn n (e.cell P E' j).g
  ins : ∀ k N i, (.inl (k, N), i) ∈ e.at P E' j → Kn n N.pk ∧ Kn n N.ψ ∧ Kn n N.rcm
  outs : ∀ x i, (.inr x, i) ∈ e.at P E' j → Kn n (e.co E' 2 i) ∧ Kn n ((e.note E' i x).tri .h).κ
theorem jobbed {e j} (m : .job e j ∈ log) : Jobbed P E n e j := by
  have F := G.fix
  obtain ⟨⟨he, hj⟩, k⟩ := G.shown _ m
  replace k := fun x h => k x ((mem_job hj).2 h)
  have ser := fun y hy x hx => k x (.inr (.inl ⟨y, hy, hx⟩))
  have ρ : Kn n (e.ρ E) := k _ (.inl (by simp))
  have pB : Kn n (e.op P E (e.pred P j)).B := k _ (.inl (by simp))
  have ins : ∀ k N i, (.inl (k, N), i) ∈ e.at P E j → Kn n N.pk ∧ Kn n N.ψ ∧ Kn n N.rcm := fun k N i h => by
    have s := ser _ h
    simp only [actOf, Act.ser, List.forall_mem_cons] at s
    refine ⟨?_, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1⟩
    rw [Kn, ((G.ins e he).2 _ (at_ins h)).2]
    exact F.known (op2.2 ⟨s.2.2.2.1, F.known (op1.2 s.2.2.2.2.1)⟩)
  have B : Opened n (e.op P E j).B := by
    refine (op_B F).2 ⟨?_, fun l => F.known (op3.2 ⟨?_, F.kw _, F.kw _⟩)⟩
    · rintro ⟨y | y, i⟩ h
      · obtain ⟨a, b, c⟩ := ins _ _ i h
        exact F.known (op2.2 ⟨ser _ h _ (by simp [actOf, Act.ser]), F.known ((op_cm F).2 ⟨F.known (op2.2 ⟨c, a⟩), b⟩)⟩)
      · exact F.known (op2.2 ⟨ser _ h _ (by simp [actOf, Act.ser]), k _ (.inr (.inr (.inr ⟨y, i, h, .inr rfl⟩)))⟩)
    · have := k (e.cell P E j).κs (.inl (by simp))
      simp only [Entry.cell, pcell, if_pos l] at this; exact this
  refine ⟨ρ, pB, op2.2 ⟨k _ (.inl (by simp)), F.known ((op_rest F).2 ⟨pB, ρ⟩)⟩, B,
    op2.2 ⟨F.known (op_rk.2 ⟨k _ (.inl (by simp)), fun b hb => ?_⟩), F.known ((op_rest F).2 ⟨F.known B, ρ⟩)⟩,
    k _ (.inl (by simp)), ins, fun x i h => ⟨ser _ h _ (by simp [actOf, Act.ser]), ser _ h _ (by simp [actOf, Act.ser])⟩⟩
  rcases List.mem_append.1 (βs_eq e j ▸ hb) with g | g
  · obtain ⟨⟨y | y, i⟩, hy, rfl⟩ := List.mem_map.1 g
    · exact ser _ hy _ (.tail _ (.tail _ (.tail _ (.head _))))
    · exact ser _ hy _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact k _ (.inr (.inr (.inl (cell_vacant e j ▸ List.mem_map_of_mem g))))
theorem jobbedS {e j} (m : .jobS e j ∈ log) : Opened n ((e.op P E j).desc .h) ∧ Kn n ((e.eff P E).tx .h) := by
  have F := G.fix
  have k := (G.shown _ m).2
  simp only [Ev.terms, Entry.jobS, List.forall_mem_append, List.forall_mem_cons] at k
  exact ⟨op2.2 ⟨F.known (op_rk.2 ⟨k.1.1.1.2.2.2.2.2.1, fun b hb => F.known ((op_ak F).2 (k.1.1.2 b hb))⟩),
    k.1.1.1.2.2.2.2.2.2.1⟩, k.1.2.2.1⟩
theorem extra_open {ev x} (m : ev ∈ log) (h : Extra P E ev x) : Opened n x := by
  have F := G.fix
  cases h with
  | prev => exact (jobbed G m).prev
  | A => exact (jobbed G m).A
  | pad e j x i h => exact op2.2 ⟨(jobbed G m).ρ, ((jobbed G m).outs x i h).1⟩
  | cm e j x i h =>
    exact (op_cm F).2 ⟨((jobbed G m).outs x i h).2, F.known (op2.2 ⟨(jobbed G m).ρ, ((jobbed G m).outs x i h).1⟩)⟩
  | u => exact op1.2 (F.kw _)
  | g e j k N i h => obtain ⟨a, b, c⟩ := (jobbed G m).ins k N i h; exact (op_cm F).2 ⟨F.known (op2.2 ⟨c, a⟩), b⟩
  | AS => exact (jobbedS G m).1
  | msg => exact op3.2 ⟨(jobbedS G m).2, F.kw _, F.kw _⟩
  | an => exact op_an F _
  | tx => exact (op_tx F).2 fun a ha => (G.shown _ m).2 a (by simp [Ev.terms, ha])
  | r a => exact op2.2 ⟨(G.shown _ m).2 _ (by simp [Ev.terms]), F.kw _⟩
variable (hP : P.Ok)
include hP
/-- a known node that is not open was shown (or decoded) by a row of the table -/
theorem handle_row {x} (w : ¬ x.IsW) (o : ¬ Opened n x) (k : Kn n x) :
    ∃ ev ∈ log, ∃ y, Row P E ps ev y ∧ Same n x y := by
  obtain ⟨d, m, s⟩ := G.fix.handle w o k
  obtain ⟨ev, m, t⟩ := G.drawn d m
  rcases listed_row hP (G.shown ev m).1 (fun e he => ⟨(G.ins e he).1, fun x hx => ((G.ins e he).2 x hx).1⟩) t with h | h | h
  · obtain ⟨v, e⟩ := isW_iff.1 h; rw [e] at s; cases x <;> exact s.elim
  · exact ⟨ev, m, _, h, s⟩
  · exact (o (s.symm'.opened (extra_open G m h))).elim
theorem known_cases {x} (w : ¬ x.IsW) (k : Kn n x) :
    Opened n x ∨ ∃ ev ∈ log, ∃ y, Row P E ps ev y ∧ Same n x y :=
  (em _).imp_right fun o => handle_row G hP w o k
/-- close the rows whose head differs -/
macro "rows " r:ident s:ident : tactic => `(tactic| (cases $r:ident <;>
  first | exact False.elim $s | exact absurd (And.left $s) (by decide) | skip))

theorem kn_atom {i} (k : Kn n (.atom i)) : ∃ a : Fin U, .corrupt a ∈ log ∧ i = 2 * a := by
  obtain ⟨ev, m, y, r, s⟩ := handle_row G hP id id k
  rows r s
  exact ⟨_, m, s⟩
theorem kn_sk {a} : Kn n ((E).sk a) ↔ .corrupt a ∈ log :=
  ⟨fun k => by obtain ⟨b, m, e⟩ := kn_atom G hP k; rwa [show a = b from Fin.ext (by omega)],
    fun m => (G.shown _ m).2 _ (by simp [Ev.terms])⟩
theorem kn_key2 {x c} (hc : c ≠ 5) (k : Kn n (.h .key [x, .w c])) : Kn n x := by
  rcases known_cases G hP id k with o | ⟨ev, m, y, r, s⟩
  · exact (op2.1 o).1
  · rows r s
    · exact (hc (wi G.fix (sm2.1 s).2.2)).elim
    · exact absurd (congrArg List.length s.2) (by simp)
    · exact (hc (wi G.fix (sm2.1 s).2.2)).elim
    · exact absurd (congrArg List.length s.2) (by simp)
theorem kn_vr {a} : Kn n (vr E a) ↔ .corrupt a ∈ log :=
  ⟨fun k => (kn_sk G hP).1 (kn_key2 G hP (by decide) k), fun m => G.fix.known (op2.2 ⟨(kn_sk G hP).2 m, G.fix.kw _⟩)⟩
/-- coins never open -/
theorem co_shut {e} (he : e ∈ ps) (r i) : ¬ Opened n (e.co E r i) := fun o => by
  rcases G.z e he with ⟨j, h⟩ | h
  · obtain ⟨a, _, q⟩ := kn_atom G hP (h ▸ o e.z (.tail _ (.head _))); omega
  · exact h ((kn_vr G hP).1 (kn_key2 G hP (c := 3) (by decide) (o _ (.head _))))
end
variable (G : Log P (envT (U := U) S rs) ω L ans n ps log) (hP : P.Ok)
include G hP
theorem co_inj {e e'} (he : e ∈ ps) (he' : e' ∈ ps) {r i r' i'} (h : n (e.co E r i) = n (e'.co E r' i')) :
    e = e' ∧ 8 * i + r = 8 * i' + r' :=
  (same_co G.fix (G.fix.inj id id (co_shut G.toPre hP he _ _) (co_shut G.toPre hP he' _ _) h)).imp_left (G.one e he e' he')
/-- which events show a coin, by role -/
def CoBy (P : Params) (E' : Env U T) (e : Entry U T) (r i : Nat) (ev : Ev U) : Prop :=
  (r = 0 ∨ r = 7 ∧ i = 0) ∨ (r = 1 ∧ ∃ j x, ev = .job e j ∧ (x, i) ∈ e.at P E' j) ∨
  (r = 2 ∧ ∃ j x, ev = .job e j ∧ (.inr x, i) ∈ e.at P E' j) ∨
  (r = 3 ∧ ∃ x, e.q.acts[i]? = some (.inr x) ∧ Tells P E' ev (e.note E' i x)) ∨
  ((r = 4 ∨ r = 5) ∧ ∃ j, ev = .jobS e j ∧ e.co E' r i ∈ e.βs P E' j) ∨
  (r = 7 ∧ i = 1 ∧ ev = .job e (clearAt P E'.H (E'.K e.a) e.q e.z e.dec)) ∨
  (r = 7 ∧ i = 2 ∧ ∃ fee, Tells P E' ev (e.chg P E' fee))
theorem kn_co {e} (he : e ∈ ps) {r i} (hr : r < 8) (k : Kn n (e.co E r i)) : ∃ ev ∈ log, CoBy P E e r i ev := by
  obtain ⟨ev, m, y, ro, s⟩ := handle_row G.toPre hP id (co_shut G.toPre hP he r i) k
  have ok := (G.shown ev m).1
  refine ⟨ev, m, ?_⟩
  have key : ∀ {e' r' i'}, e' ∈ ps → r' < 8 → Same n (e.co E r i) (e'.co E r' i') → e = e' ∧ r = r' ∧ i = i' :=
    fun h l s => (co_inj G hP he h (G.fix.congr s)).imp_right fun _ => by omega
  rows ro s
  case mask => obtain ⟨rfl, rfl, rfl⟩ := key ok (by decide) s; exact .inl (.inr ⟨rfl, rfl⟩)
  case ord => obtain ⟨rfl, rfl, rfl⟩ := key ok (by decide) s; exact .inl (.inl rfl)
  case s h => obtain ⟨rfl, rfl, rfl⟩ := key ok.1 (by decide) s; exact .inr (.inr (.inl ⟨rfl, _, _, rfl, h⟩))
  case rcm h a t => obtain ⟨rfl, rfl, rfl⟩ := key h (by decide) s; exact .inr (.inr (.inr (.inl ⟨rfl, _, a, t⟩)))
  case rcmC h t =>
    obtain ⟨rfl, rfl, rfl⟩ := key h (by decide) s; exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, _, t⟩)))))
  case β4 h =>
    obtain ⟨rfl, rfl, rfl⟩ := key ok.1 (by decide) s
    exact .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, _, rfl, βs_eq e _ ▸ List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)⟩))))
  case β5 h => obtain ⟨rfl, rfl, rfl⟩ := key ok.1 (by decide) s; exact .inr (.inr (.inr (.inr (.inl ⟨.inr rfl, _, rfl, h⟩))))
  case θ h => obtain ⟨rfl, rfl, rfl⟩ := key ok.1 (by decide) s; exact .inr (.inl ⟨rfl, _, _, rfl, h⟩)
  case τ => obtain ⟨rfl, rfl, rfl⟩ := key ok.1 (by decide) s; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
/-- nodes under these tags are never shown before they are open -/
theorem kn_unlisted {t a} (ht : t ∈ [Tag.nk, .mk, .sp, .out, .fee, .pub, .gap, .an, .nd, .hn, .msg])
    (k : Kn n (.h t a)) : Opened n (.h t a) := by
  refine (known_cases G.toPre hP id k).resolve_right ?_
  rintro ⟨ev, m, y, r, s⟩
  cases r <;> first | exact False.elim s | exact absurd (s.1 ▸ ht) (by decide)
end PrunedLedger
