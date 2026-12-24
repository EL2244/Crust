import Acceptance.AcceptanceProofs.PaymentTaken
/-! Column 0 with mints: V's purse takes them. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
variable {c : Cfg} {net : Net} {g : Log} {s : LS} {es : List Str}
theorem br_mem (t) : c.br t ∈ c.b0 :: c.brs := List.mem_cons.2 ((List.mem_cons.1 (List.getLastD_mem_cons ..)).imp_right fun m => (List.mem_filter.1 m).1)
def Raw (es : List Str) : Prop := es.length ≤ 1024 ∧ ∀ x ∈ es, x.length = 83 ∧ val (x.drop 76) < 2 ^ 51
def worth (l : List Str) : ℕ := (l.map fun x => val (x.drop 76)).sum
theorem mints_ok (r : Raw es) {t} (l : t < 2 ^ 25) : let ms := mintsOf t es; ((∀ m ∈ ms, m.t = t ∧ m.t < 2 ^ 25 ∧ m.i < 1024 ∧ m.v < 2 ^ 51 ∧ m.ow.length = 64) ∧
    ms.map (·.i) = List.range ms.length) ∧ (ms.map (·.v)).sum = worth es ∧ ms.length = es.length ∧ (col0 es).length = 1 + (lebE 5 es.length).length + 83 * es.length ∧ (col0 es).length ≤ 85000 := by
  have a : (col0 es).length = 1 + (lebE 5 es.length).length + 83 * es.length := by
    have : es.map List.length = .replicate es.length 83 := List.eq_replicate_iff.2 ⟨by simp, List.forall_mem_map.2 fun x m => (r.2 x m).1⟩
    simp [col0, this, show (lebE 5 0).length = 1 from rfl]; omega
  have := r.1; have := leb_len 5 1 es.length (by omega)
  refine ⟨⟨List.forall_mem_map.2 fun z m => ?_, by simp [mintsOf, Function.comp_def, List.range_eq_range', ← List.zipIdx_map_snd]⟩, ?_, by simp [mintsOf], a, by omega⟩
  · have a := r.2 _ (List.fst_mem_of_mem_zipIdx m); have := List.mem_zipIdx m
    exact ⟨rfl, l, by dsimp only; omega, a.2, by simp [a]⟩
  · conv_rhs => rw [← List.zipIdx_map_fst 0 es]
    simp only [mintsOf, worth, List.map_map, Function.comp_def]
theorem due_eq (d : 0 < c.delay) : (s.ms ++ mintsOf s.len es).filter (·.t + c.delay = s.len) = s.ms.filter (·.t + c.delay = s.len) := by
  rw [List.filter_append, List.filter_eq_nil_iff (l := mintsOf _ _) |>.2 (List.forall_mem_map.2 fun _ _ => by simp; omega), List.append_nil]
theorem nx_eq (d : 0 < c.delay) (an fo) : nx c g s an (mintsOf s.len es) fo = nx c g s an [] fo := by simp only [nx, LS.born, due_eq d, List.append_nil]
theorem word_len (h : ∀ z ∈ c.brs, z.bd.length = 32) (t) : (c.word t).length ≤ 33 := by
  simp only [Cfg.word]
  split_ifs; decide; decide
  cases e : c.brs.find? _; decide
  simp [h _ (List.mem_of_find?_eq_some e)]
theorem spend_ok {y l fs} (hy : y = c.word s.len) (r : Raw es) (t : s.len < 2 ^ 25 ∧ s.len + 1 < 2 ^ 32)
    (mv : ∀ m ∈ l, m.1 = s.len + 1 ∧ m.2.ids = [] ∧ m.2.out = []) (ti : InTime c s.len (mintsOf s.len es) fs) {d : ℕ}
    (hd : (fs.map fun x => x.vbal + (x.fee : ℤ)).sum = d) (p : d ≤ s.pool ∧ worth es ≤ (c.br s.len).sub) :
    spend c s y l (mintsOf s.len es) fs = some (s.purse, s.pool + ((worth es : ℕ) - d)) := by
  have a : l.foldlM move1 s.purse = some s.purse ∧ made l = [] := by
    clear * - mv
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons m l ih => have := ih fun x u => mv x (.tail _ u); have := mv m (.head _); simp [move1, made, Move.coins, *]; simpa [made, Move.coins] using ‹_ ∧ made l = []›.2
  simp only [spend, gain, a, hd, (mints_ok r t.1).2.1, bind, pure, Option.bind_some, List.foldlM_nil, test, if_pos ti,
    if_pos (And.intro hy (by omega : 0 ≤ s.pool + ((worth es : ℕ) - (d : ℤ))))]
  rw [if_pos ⟨t.2, fun m x => ⟨(mv m x).1, (absurd (mv m x).2.1 ·)⟩⟩, if_pos (by omega)]; rfl
end ByteValidator.LedgerBytes
