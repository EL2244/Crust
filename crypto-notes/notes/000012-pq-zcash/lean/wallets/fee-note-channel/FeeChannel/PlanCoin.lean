import FeeChannel.OpaqueMemo
/-! A and each output's pad name the plan's coin z (one plan; z hashes the whole input by a premise). Free terms. -/
namespace LedgerRules.ChainCircuits.FeePay
open LedgerRules.Priv List PS
variable {o : Ops Term} {X : FeePay Term} {P : Par} {Au : Auth}
theorem mk_cells {co rho x1 fee} : ∀ {ls : List (List (Act Term × Term × HX Term))} {j s ow}, ∀ c ∈ mkCells P co rho x1 fee j s ow ls, c.rho = rho ∧ ∃ l ∈ ls, c.acts = l.map (·.1)
  | [], _, _, _, _, m => nomatch m
  | l :: _, _, _, _, _, m => by
    rcases mem_cons.1 m with rfl | m
    · exact ⟨rfl, l, .head _, rfl⟩
    · exact let ⟨a, l, b, c⟩ := mk_cells _ m; ⟨a, l, .tail _ b, c⟩
theorem mem_chunks {α} {k} {x : α} : ∀ {n l c}, c ∈ chunks k n l → x ∈ c → x ∈ l
  | 0, _, _, m, _ => by simp [chunks] at m
  | n + 1, l, c, m, h => by
    simp only [chunks, mem_cons] at m
    rcases m with rfl | m
    · exact mem_of_mem_take h
    · exact mem_of_mem_drop (mem_chunks m h)
variable (o) in
def Rho (z t : Term) : Prop := ∃ hk v n gr, t = o.H DomainTagNumber.r [o.H DomainTagNumber.co [o.H DomainTagNumber.ck [hk, z, v], n], gr]
theorem draft_rho (on : ∀ c, P.off c = false) {live ks x q z lane d} (h : draft o P live ks x q z [] none lane = some d) :
    Rho o z d.rho ∧ ∀ a, some a ∈ d.acts → a.1.sp = false → ∃ s, a.1.nt.psi = o.H DomainTagNumber.pad [d.rho, s] := by
  simp only [draft, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none, u, on] at h
  obtain ⟨_, _, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h <;> obtain ⟨gr, _, rfl⟩ := h <;>
    refine ⟨⟨_, _, _, _, rfl⟩, fun a m e => ?_⟩ <;> simp only [map_nil, append_nil, mem_append, mem_map] at m <;>
    rcases m with ⟨_, _, m⟩ | ⟨_, _, m⟩ <;> first | (cases m; cases e) | (split at m <;> cases m; exact ⟨_, rfl⟩)
theorem plan_rho (on : ∀ c, P.off c = false) {low live au vr x r p} (h : X.plan o P Au low live au vr x r = some p) :
    ∃ t, Rho o r.z t ∧ (∃ rk b n, p.q.hd.A o = o.H DomainTagNumber.A [rk, o.H DomainTagNumber.L [b, t, n]]) ∧ ∀ c ∈ p.q.cells, ∀ a ∈ c.acts, a.sp = false → ∃ s, a.nt.psi = o.H DomainTagNumber.pad [t, s] := by
  obtain ⟨d0, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p0, c, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := Option.some.inj h
  obtain ⟨R, S⟩ := draft_rho on a
  simp only [Draft.close, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at c
  obtain ⟨_, _, lk, ne, rfl⟩ := c
  generalize e : mkCells P _ _ _ _ _ _ _ _ = cs at ne ⊢
  have M : ∀ c ∈ cs, c.rho = d.rho ∧ ∀ a ∈ c.acts, a.sp = false → ∃ s, a.nt.psi = o.H DomainTagNumber.pad [d.rho, s] := fun c m => by
    obtain ⟨u, l, ml, v⟩ := mk_cells c (e ▸ m)
    refine ⟨u, fun a ma f => ?_⟩
    obtain ⟨y, my, rfl⟩ := mem_map.1 (v ▸ ma)
    obtain ⟨i, _, w⟩ := mem_filterMap.1 (mem_chunks ml my)
    simp only [fill, getElem?_mapIdx, Option.join_eq_some_iff, Option.map_eq_some_iff] at w
    obtain ⟨_, g, b, rfl, rfl⟩ := w
    have := S b (mem_of_getElem? g)
    split at f <;> split <;> simp_all
  have M' : ∀ {f : Nat → Cell Term → Cell Term}, (∀ j c, (f j c).rho = c.rho ∧ (f j c).acts = c.acts) → ∀ c ∈ cs.mapIdx f,
      c.rho = d.rho ∧ ∀ a ∈ c.acts, a.sp = false → ∃ s, a.nt.psi = o.H DomainTagNumber.pad [d.rho, s] := fun g c m => by
    obtain ⟨i, l, rfl⟩ := mem_mapIdx.1 m; rw [(g _ _).1, (g _ _).2]; exact M _ (getElem_mem l)
  have N := M' (f := fun j c => if j + 1 < cs.length then c else { c with z := X.coin o vr (rest o P au ⟨⟨0, [], 0, 0, 0, 0, au, []⟩, 0, cs, [], none⟩) 0, blinds := c.blinds.mapIdx fun i b => if c.acts[i]?.any (·.sp) then b else X.coin o vr (rest o P au ⟨⟨0, [], 0, 0, 0, 0, au, []⟩, 0, cs, [], none⟩) (i + 1) })
    fun j c => by split <;> exact ⟨rfl, rfl⟩
  refine ⟨_, R, ?_, fun c m => (N c m).2⟩
  have l : 0 < cs.length := by cases cs <;> simp at ne ⊢
  simp only [recoin, relink, Plan.shut, Hd.A, length_map, length_mapIdx, getD_eq_getElem?_getD, getElem?_map, getElem?_mapIdx, getElem?_eq_getElem (show cs.length - 1 < cs.length by omega),
    Option.map_some, Option.getD_some, Link.cell, Link.rest, cellOf, Cell.link, u, on, val]
  rw [← (M _ (getElem_mem (show cs.length - 1 < cs.length by omega))).1]
  split <;> exact ⟨_, _, _, rfl⟩
theorem Rho.inj (I : Ideal o X.toPS) {z z' t} (a : Rho o z t) (b : Rho o z' t) : z = z' := by
  obtain ⟨_, _, _, _, rfl⟩ := a; obtain ⟨_, _, _, _, e⟩ := b
  simp only [I.H, H_inj, cons.injEq, true_and, and_true] at e; exact e.1.1.2.1
/-- two plans, any keys and asks: equal A, or one pad on two outputs, give equal z -/
theorem one_plan (I : Ideal o X.toPS) (on : ∀ c, P.off c = false) {low live au vr x r p low' live' au' vr' x' r' p'}
    (h : X.plan o P Au low live au vr x r = some p) (h' : X.plan o P Au low' live' au' vr' x' r' = some p')
    (e : p.q.hd.A o = p'.q.hd.A o ∨ ∃ c ∈ p.q.cells, ∃ c' ∈ p'.q.cells, ∃ a ∈ c.acts, ∃ a' ∈ c'.acts, a.sp = false ∧ a'.sp = false ∧ a.nt.psi = a'.nt.psi) : r.z = r'.z := by
  obtain ⟨t, R, ⟨_, _, _, A⟩, S⟩ := plan_rho on h; obtain ⟨t', R', ⟨_, _, _, A'⟩, S'⟩ := plan_rho on h'
  suffices t = t' from R.inj I (this ▸ R')
  rcases e with e | ⟨c, m, c', m', a, n, a', n', f, f', e⟩
  · rw [A, A'] at e; simp only [I.H, H_inj, cons.injEq, true_and, and_true] at e; exact e.2.2.1
  · obtain ⟨_, u⟩ := S c m a n f; obtain ⟨_, v⟩ := S' c' m' a' n' f'
    rw [u, v] at e; simp only [I.H, H_inj, cons.injEq, true_and, and_true] at e; exact e.1
#print axioms one_plan
end LedgerRules.ChainCircuits.FeePay
