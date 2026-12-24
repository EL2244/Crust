import Isa.Reloc
import Isa.Sym.EvalSound
/-! # Soundness of relocation -/
namespace Isa
open Core X86 Sym
set_option linter.deprecated false

namespace Reloc
variable {L : Reloc}

theorem expr_eval {sym : Sym → W} {nx nx' reg ld} : ∀ {e : E}, (nx = nx' ∨ noNextE e = true) →
    (L.expr e).eval sym nx reg ld = e.eval (fun s => sym (L.sym s)) nx' reg ld
  | .src _, _ | .sym _, _ => rfl
  | .next, h => by
    rcases h with h | h
    · exact h
    · cases h
  | .op o a b c, h => by
    simp only [noNextE, Bool.and_eq_true] at h
    simp only [expr, E.eval]
    rw [expr_eval (e := a) (h.imp id (·.1.1)), expr_eval (e := b) (h.imp id (·.1.2)), expr_eval (e := c) (h.imp id (·.2))]
  | .sel x alts, h => by
    simp only [expr, E.eval]
    rw [expr_eval (e := x) h]

theorem map_eval {sym : Sym → W} {nx nx' reg ld} {l : List E} (h : nx = nx' ∨ l.all noNextE = true) :
    (l.map L.expr).map (E.eval sym nx reg ld) = l.map (E.eval (fun s => sym (L.sym s)) nx' reg ld) := by
  rw [List.map_map]
  exact List.map_congr_left fun e he => expr_eval (h.imp id fun h => List.all_eq_true.1 h e he)

theorem micro_step {sym : Sym → W} {nx nx' u s} {μ : Micro} (h : nx = nx' ∨ noNext μ = true) :
    (L.micro μ).step sym nx u s = μ.step (fun s => sym (L.sym s)) nx' u s := by
  obtain ⟨acc, sets, undef, leaks, req, nxt⟩ := μ
  simp only [noNext, Bool.and_eq_true] at h
  have hs : ∀ ld, (sets.map fun p => (p.1, L.expr p.2)).map (fun p => (p.1, E.eval sym nx s.reg ld p.2)) =
      sets.map fun p => (p.1, E.eval (fun s => sym (L.sym s)) nx' s.reg ld p.2) := fun ld => by
    rw [List.map_map]
    exact List.map_congr_left fun e he => congrArg (Prod.mk e.1)
      (expr_eval (h.imp id fun h => List.all_eq_true.1 h.1.1.1.2 e he))
  have hl := fun ld => @map_eval L sym nx nx' s.reg ld leaks (h.imp id (·.1.1.2))
  have hr := fun ld => @map_eval L sym nx nx' s.reg ld req (h.imp id (·.1.2))
  have hn : nx = nx' ∨ ∃ t, nxt = .jump t ∧ noNextE t = true := h.imp id fun h => by
    cases nxt with
    | jump t => exact ⟨t, rfl, h.2⟩
    | _ => simp at h
  cases acc with
  | none =>
    rcases hn with rfl | ⟨t, rfl, hn⟩
    · cases nxt <;> simp only [Micro.step, micro, Option.map_none, hs, hl, hr, next, expr_eval (Or.inl rfl)]
    · simp only [Micro.step, micro, Option.map_none, hs, hl, hr, next, expr_eval (nx' := nx') (Or.inr hn)]
  | some x =>
    have ha := fun ld => @expr_eval L sym nx nx' s.reg ld x.addr
      (h.imp id fun h => by have := h.1.1.1.1; simp only [Bool.and_eq_true] at this; exact this.1)
    have ht := fun ld => @map_eval L sym nx nx' s.reg ld x.store
      (h.imp id fun h => by have := h.1.1.1.1; simp only [Bool.and_eq_true] at this; exact this.2)
    rcases hn with rfl | ⟨t, rfl, hn⟩
    · cases nxt <;> simp only [Micro.step, micro, Option.map_some, access, hs, hl, hr, ht, List.isEmpty_map, next,
        expr_eval (Or.inl rfl)]
    · simp only [Micro.step, micro, Option.map_some, access, hs, hl, hr, ha, ht, List.isEmpty_map, next,
        expr_eval (nx' := nx') (Or.inr hn)]

theorem differ_ne {env : Env} {P : Program} (hl : Loaded env P) : ∀ {n a b},
    differ (Trie.ofList P.code) n a b = true → env.sym (.code a) ≠ env.sym (.code b)
  | 0, _, _, h => by cases h
  | n + 1, a, b, h => by
    intro e
    simp only [differ, Trie.get_ofList] at h
    split at h
    · rename_i x y hx hy
      have h1 := hl a x hx
      rw [e, hl b y hy] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact h h1.1.symm
      · exact differ_ne hl h h1.2.symm
    · cases h

theorem codeOk_at {T} : ∀ {l : List Instr} {k}, L.codeOk T k l = true → ∀ i ins, l[i]? = some ins →
    L.instrOk T (k + i) ins = true
  | [], _, _, _, _, h => by simp at h
  | x :: l, k, h, i, ins, hi => by
    simp only [codeOk, Bool.and_eq_true] at h
    cases i with
    | zero => simp at hi; subst hi; exact h.1
    | succ i =>
      have := codeOk_at h.2 i ins (by simpa using hi)
      rwa [show k + 1 + i = k + (i + 1) by omega] at this

open Classical in
/-- The environment as the small program sees it. -/
noncomputable def env (L : Reloc) (p : Program) (env : Env) : Env where
  sym := fun s => env.sym (L.sym s)
  code := fun a =>
    if h : ∃ i, i < p.code.length ∧ a = env.sym (.code (shiftBy L.code i)) then
      (p.code[choose h]?).map fun ins => (ins, env.sym (.code (shiftBy L.code (choose h + 1))))
    else none

variable {p P : Program} {e : Env}

theorem ok_at (h : L.ok p P = true) {i ins} (hi : p.code[i]? = some ins) :
    ∃ big, P.code[shiftBy L.code i]? = some big ∧ L.uninstr big = ins ∧
      (∀ μ, sem ins = some μ → sem big = some (L.micro μ) ∧ (i ∈ L.ends → noNext μ = true)) ∧
      (i ∉ L.ends → shiftBy L.code (i + 1) = shiftBy L.code i + 1) ∧
      ∀ k ∈ L.ends, k = i ∨ differ (Trie.ofList P.code) 4096 (shiftBy L.code k) (shiftBy L.code i) = true := by
  simp only [ok, Bool.and_eq_true] at h
  have := codeOk_at h.2 i ins hi
  rw [Nat.zero_add, instrOk, Trie.get_ofList] at this
  split at this
  · cases this
  · rename_i big hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq,
      List.all_eq_true] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    refine ⟨big, hb, h1, fun μ hμ => ?_, fun hn => h3.resolve_left hn, h4⟩
    rw [hμ] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
    exact ⟨h2.1, fun hm => h2.2.resolve_left (by simp [hm])⟩

theorem loaded (hl : Loaded e P) (h : L.ok p P = true) : Loaded (L.env p e) p := by
  intro i ins hi
  have ex : ∃ k, k < p.code.length ∧ e.sym (.code (shiftBy L.code i)) = e.sym (.code (shiftBy L.code k)) :=
    ⟨i, (List.getElem?_eq_some_iff.1 hi).1, rfl⟩
  obtain ⟨k, hk, ek, hc⟩ : ∃ k, k < p.code.length ∧ e.sym (.code (shiftBy L.code i)) = e.sym (.code (shiftBy L.code k)) ∧
      (L.env p e).code (e.sym (.code (shiftBy L.code i))) =
        (p.code[k]?).map fun ins => (ins, e.sym (.code (shiftBy L.code (k + 1)))) :=
    ⟨_, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2, dif_pos ex⟩
  refine hc.trans ?_
  show _ = some (ins, e.sym (.code (shiftBy L.code (i + 1))))
  by_cases c : k = i
  · subst c; rw [hi]; rfl
  obtain ⟨b1, a1, a2, _, a4, a5⟩ := ok_at h hi
  obtain ⟨b2, c1, c2, _, c4, c5⟩ := ok_at h (List.getElem?_eq_getElem hk)
  have hi' : i ∉ L.ends := fun m => differ_ne hl ((c5 i m).resolve_left (Ne.symm c)) ek
  have hk' : k ∉ L.ends := fun m => differ_ne hl ((a5 k m).resolve_left c) ek.symm
  have := hl _ _ a1
  rw [ek, hl _ _ c1] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  rw [List.getElem?_eq_getElem hk, ← c2, this.1, a2, a4 hi', c4 hk', Option.map_some, this.2]

theorem step_eq (hl : Loaded e P) (h : L.ok p P = true) {u s r} (hs : step (L.env p e) u s = some r) :
    step e u s = some r := by
  unfold step at hs ⊢
  simp only [env] at hs
  split at hs
  · cases hs
  rename_i ins nx hc
  split at hc
  case isFalse => cases hc
  rename_i ex
  obtain ⟨hk, ek⟩ := Classical.choose_spec ex
  generalize Classical.choose ex = k at *
  rw [List.getElem?_eq_getElem hk] at hc
  cases hc
  obtain ⟨big, c1, _, c3, c4, _⟩ := ok_at h (List.getElem?_eq_getElem hk)
  split at hs
  · cases hs
  rename_i μ hμ
  obtain ⟨d1, d2⟩ := c3 μ hμ
  rw [ek, hl _ _ c1]
  simp only [d1]
  rw [micro_step, hs]
  by_cases m : k ∈ L.ends
  · exact Or.inr (d2 m)
  · exact Or.inl (by rw [c4 m])

theorem run_eq (hl : Loaded e P) (h : L.ok p P = true) : ∀ {n u s r}, run (L.env p e) n u s = some r →
    run e n u s = some r
  | 0, _, _, _, hs => hs
  | n + 1, u, s, r, hs => by
    simp only [run] at hs ⊢
    split at hs
    · cases hs
    rename_i s1 ev h1
    rw [step_eq hl h h1]
    split at hs
    · cases hs
    rename_i s2 es h2
    simp only [run_eq hl h h2]
    exact hs

theorem data_len (h : L.ok p P = true) : L.data.length = p.data.length := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa using congrArg List.length h.1.1.2

theorem data_at (h : L.ok p P = true) {j} (hj : j < p.data.length) : P.data[L.base j]? = p.data[j]? := by
  have hlen := data_len h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have := congrArg (·[j]?) h.1.1.2
  have hj' : j < L.data.length := by omega
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some,
    Option.some.injEq] at this
  simp only [base, hj', if_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, this,
    List.getElem?_eq_getElem hj]

theorem base_lt (h : L.ok p P = true) {b} : L.base b < P.data.length ↔ b < p.data.length := by
  constructor
  · intro hb
    have hlen := data_len h
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
    unfold base at hb
    split at hb <;> omega
  · intro hb
    have := data_at h hb
    rw [List.getElem?_eq_getElem hb] at this
    exact (List.getElem?_eq_some_iff.1 this).1

theorem base_inj (h : L.ok p P = true) {a b} (e : L.base a = L.base b) : a = b := by
  have hlen := data_len h
  have ha := @base_lt L p P h a
  have hb := @base_lt L p P h b
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases c : a < L.data.length
  · have c' : b < L.data.length := by rw [e] at ha; omega
    simp only [base, c, c', if_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some] at e
    exact (List.getElem_inj h.1.2).1 e
  · have c' : ¬ b < L.data.length := by rw [e] at ha; omega
    simp only [base, c, c', if_false] at e
    omega

theorem region_mem (h : L.ok p P = true) {c : Contract} {r} (hr : r ∈ c.all p) :
    L.region r ∈ (L.contract c).all P := by
  rcases List.mem_append.1 hr with h1 | h1
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem h1
    rw [← data_at h (List.getElem?_eq_some_iff.1 hd).1] at hd
    have := @mem_dataRegions P.data 0 _ d hd
    exact List.mem_append_left _ (by simpa [region] using this)
  · exact List.mem_append_right _ (List.mem_map_of_mem h1)

theorem region_back (h : L.ok p P = true) {c : Contract} {r b} (hr : r ∈ (L.contract c).all P)
    (hb : r.base = L.base b) : ∃ r' ∈ c.all p, r = L.region r' ∧ r'.base = b := by
  rcases List.mem_append.1 hr with h1 | h1
  · obtain ⟨j, d, hd, rfl⟩ := dataRegions_mem h1
    simp only [Nat.zero_add] at hb
    subst hb
    have hlt := (base_lt h).1 (List.getElem?_eq_some_iff.1 hd).1
    rw [data_at h hlt] at hd
    have := @mem_dataRegions p.data 0 _ d hd
    exact ⟨_, List.mem_append_left _ this, by simp [region], by simp⟩
  · obtain ⟨r', h2, rfl⟩ := List.mem_map.1 h1
    exact ⟨r', List.mem_append_right _ h2, rfl, base_inj h hb⟩

theorem val_is {β x y v w} : (L.val v).Is e β x y w ↔ v.Is (L.env p e) (fun b => β (L.base b)) x y w := by
  cases v <;> exact Iff.rfl

theorem place_is (h : L.ok p P = true) {c : Contract} {β x y s} {en : Place × Val} :
    Place.Is e β ((L.contract c).all P) x y s (L.entry en) ↔
      Place.Is (L.env p e) (fun b => β (L.base b)) (c.all p) x y s en := by
  obtain ⟨pl, v⟩ := en
  cases pl with
  | reg l => exact val_is
  | cell b k =>
    refine exists_congr fun w => and_congr val_is ⟨fun H r hr j hj hh => ?_, fun H r hr j hj hh => ?_⟩
    · exact H _ (region_mem h hr) j hj ⟨congrArg L.base hh.1, hh.2⟩
    · obtain ⟨r', h1, rfl, h2⟩ := region_back h hr hh.1
      exact H r' h1 j hj ⟨h2, hh.2⟩

theorem valid (hl : Loaded e P) (h : L.ok p P = true) {c f Q} (hv : Valid (L.env p e) p c f Q) :
    Valid e P (L.contract c) f Q := by
  obtain ⟨T, hT⟩ := hv
  refine ⟨fun β => T fun b => β (L.base b), fun β x s u lay pre hq => ?_⟩
  have dat : ∀ {j d}, p.data[j]? = some d → P.data[L.base j]? = some d := fun hd =>
    (data_at h (List.getElem?_eq_some_iff.1 hd).1).trans hd
  obtain ⟨n, s', h1, h2, h3⟩ := hT (fun b => β (L.base b)) x s u
    ⟨fun j d hd => lay.data _ d (dat hd), fun r hr => lay.nowrap _ (region_mem h hr),
      fun a ha => lay.align _ (List.mem_map_of_mem (f := fun a => (L.base a.1, a.2)) ha),
      fun r hr r' hr' hw hne => lay.sep _ (region_mem h hr) _ (region_mem h hr') hw fun q => hne (base_inj h q)⟩
    ⟨pre.rip, fun j d hd => pre.data _ d (dat hd), fun en he => (place_is h).1 (pre.places _ (List.mem_map_of_mem he))⟩ hq
  refine ⟨n, s', run_eq hl h h1, ⟨val_is.2 h2.rip, fun en he => ?_, fun l hn => h2.regs l fun v hv => ?_, fun a => ?_⟩,
    fun ev he => ?_⟩
  · obtain ⟨en', h4, rfl⟩ := List.mem_map.1 he
    exact (place_is h).2 (h2.places _ h4)
  · exact hn _ (List.mem_map_of_mem (f := L.entry) hv)
  · rcases h2.mem a with h4 | ⟨r, hr, hw, o, hh, ea, v, hv⟩
    · exact Or.inl h4
    · exact Or.inr ⟨_, List.mem_map_of_mem (f := L.region) hr, hw, o, ⟨rfl, hh.2⟩, ea, _,
        List.mem_map_of_mem (f := L.entry) hv⟩
  · rcases h3 ev he with h4 | ⟨r, hr, o, a1, a2, a3, a4⟩
    · exact Or.inl h4
    · exact Or.inr ⟨_, region_mem h hr, o, a1, a2, a3, a4⟩

end Reloc

/-- The contract `c` of the program `p` is valid wherever `p` is loaded, for function number `f` of the
first `k` inputs. -/
def Extern (p : Program) (c : Contract) (k : Nat) (F : Calls) (f : Nat) : Prop :=
  ∀ env, Loaded env p → Valid env p c (fun x => F.fn f (x.take k)) (fun x => F.pre f (x.take k))

/-- A contract that is valid for a program is valid, with its numbers changed, in every larger program that
contains its instructions and data. -/
theorem Extern.use {env : Env} {p P : Program} {L : Reloc} {c c' : Contract} {F : Calls} {f k n : Nat}
    (hl : Loaded env P) (h : L.ok p P = true) (hc : c' = L.contract c) (hv : Extern p c k F f) :
    Use.Valid env P F ⟨f, c', k, n⟩ := by
  rw [hc]
  exact Reloc.valid hl h (hv _ (Reloc.loaded hl h))

/-- From a contract for the function number `g` of another table `G`. -/
theorem Extern.of_use {p : Program} {c : Contract} {F G : Calls} {f g k n : Nat}
    (hv : ∀ env, Loaded env p → Use.Valid env p G ⟨g, c, k, n⟩)
    (hf : ∀ x, F.fn f x = G.fn g x) (hp : ∀ x, F.pre f x → G.pre g x) : Extern p c k F f := by
  intro env hl
  obtain ⟨T, hT⟩ := hv env hl
  refine ⟨T, fun β x s u lay pre hq => ?_⟩
  simp only [hf]
  exact hT β x s u lay pre (hp _ hq)

end Isa
