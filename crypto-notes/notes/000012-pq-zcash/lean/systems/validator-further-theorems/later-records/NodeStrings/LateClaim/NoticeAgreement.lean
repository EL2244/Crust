import Validator.FirmFiles
/-! Side reading: nets of one set of genesis numbers that take one chain agree on the stop and on names, notice blocks past each block. -/
namespace ByteValidator
variable {c : Cfg} {B : List Br} {p : ℕ}
/-- Column 11 past the signatures. -/
def tail11 (c : Cfg) (t : ℕ) (b : Str) : Option Str := (cols b).bind fun u => ((moves c b t).run' u).map fun z => u[11]!.drop (17088 * z.1.countP (·.2.tp.head? = some 2))
theorem heard (bs : List Str) : ∀ e ∈ bs.foldlM (announce c) 0, e = bs.length ∧ ∀ z ∈ bs.zipIdx, tail11 c z.2 z.1 = c.word z.2 := by
  induction bs using List.reverseRecOn with
  | nil => rintro _ ⟨⟩; exact ⟨rfl, nofun⟩
  | append_singleton bs b ih =>
    intro e h
    have B := @Option.bind_eq_some_iff
    obtain ⟨s, a, w⟩ := B.1 (List.foldlM_append.symm.trans h)
    obtain ⟨_, w, ⟨⟩⟩ := B.1 (List.foldlM_cons.symm.trans w)
    obtain ⟨n, ih⟩ := ih s a
    obtain ⟨_, x, w⟩ := B.1 w; obtain ⟨_, q, w⟩ := B.1 w
    obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 w
    rw [n, ← Nat.zero_add bs.length] at q k
    exact ⟨by simp [n], List.zipIdx_append ▸ List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 (B.2 ⟨_, x, Option.map_eq_some_iff.2 ⟨_, q, k⟩⟩)⟩⟩
theorem tail_eq (t b) : tail11 {c with brs := B, stop := p} t b = tail11 c t b := by
  have f : ∀ n, forms {c with brs := B, stop := p} t n = forms c t n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => unfold forms; rw [ih]; rfl
  have g : ∀ (c : Cfg) (l : List Form), (fun r => (l.zip (r.map Prod.fst)).countP (·.2.tp.head? = some 2)) <$> l.mapM (·.clear c) =
      List.countP (·.head? = some 2) <$> l.mapM fun f => (·.1.tp) <$> f.clear default := fun c l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, List.mapM_cons, show (·.1.tp) <$> a.clear default = (·.1.tp) <$> a.clear c by simp only [Form.clear, map_bind, map_pure]]
      simp only [map_bind, map_pure, bind_map_left, List.map_cons, List.zip_cons_cons, List.countP_cons]
      exact bind_congr fun x => by simpa only [bind_pure_comp, Functor.map_map, decide_eq_true_eq] using congrArg ((· + if x.1.tp.head? = some 2 then 1 else 0) <$> ·) ih
  have k : ∀ c : Cfg, (·.1.countP (·.2.tp.head? = some 2)) <$> moves c b t = _ := fun c => by
    simp only [moves, map_bind, bind_pure_comp, Functor.map_map, g]; rfl
  refine Option.bind_congr fun u _ => ?_
  have := congrArg (fun x : Rd ℕ => (x.run' u).map fun n => u[11]!.drop (17088 * n)) ((k {c with brs := B, stop := p}).trans (f _ ▸ (k c).symm))
  simpa only [StateT.run'_eq, StateT.run_map, Option.map_eq_map, Option.map_map, Function.comp_def] using this
theorem told {V : Validator} (a : Always V) {f r g f' r' g' bs} (h : V.run c f r g bs ≠ none) (h' : V.run {c with brs := B, stop := p} f' r' g' bs ≠ none)
    (n : 0 < c.notice) : ∀ i < bs.length, let u := i + c.notice
    (u = p ↔ u = c.stop) ∧ (u ≠ p → (B.find? (·.t0 = u)).map (·.bd) = (c.brs.find? (·.t0 = u)).map (·.bd)) := fun i m => by
  obtain ⟨_, h⟩ := Option.ne_none_iff_exists'.1 h; obtain ⟨_, h'⟩ := Option.ne_none_iff_exists'.1 h'
  obtain ⟨-, _, -, ⟨-, -, _, -, e, -⟩, -⟩ := a _ _ _ _ _ _ h
  obtain ⟨-, _, -, ⟨-, -, _, -, e', -⟩, -⟩ := a _ _ _ _ _ _ h'
  have z : (bs[i], i) ∈ bs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem m)
  obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 e; obtain ⟨_, e'⟩ := Option.ne_none_iff_exists'.1 e'
  have := Option.some.inj (((heard _ _ e).2 _ z).symm.trans ((tail_eq ..).symm.trans ((heard _ _ e').2 _ z)))
  simp only [Cfg.word, n.ne', ite_false] at this ⊢
  generalize c.brs.find? _ = v, B.find? _ = v' at *
  split_ifs at this with j k k; exact ⟨iff_of_true k j, (absurd k ·)⟩
  all_goals cases v <;> cases v' <;> simp [j, k] at this ⊢
  exact this.symm
end ByteValidator
#print axioms ByteValidator.told
