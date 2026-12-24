import NextBlock.Proofs.SealRounds
import NextBlock.Proofs.ListCalls
/-! On files that pass coversBoth, every seal that V takes has at most 172,000 bytes. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
open SealLevels
namespace XP
variable {α β : Type}
/-- Every path reads at most m bytes (67 of nonce a round) and ends in P. -/
def Lp (P : α → Prop) : XP α → ℕ → Prop
  | pure a, _ => P a
  | fail, _ => True
  | send n _ k, m => ∃ r, 16 * n + r ≤ m ∧ ∀ w, Lp P (k w) r
  | round _ _ _ _ k, m => ∃ r, 67 + r ≤ m ∧ ∀ c, Lp P (k c) r
  | root _ _ k, m => ∃ r, 32 + r ≤ m ∧ Lp P (k ()) r
  | cols _ _ nb N qs k, m => ∃ r, qs.length * (nb + 32 * lg N) + r ≤ m ∧ ∀ cs, Lp P (k cs) r
variable {P : α → Prop} {Q : β → Prop} {e : XP α} {n m : ℕ}
theorem Lp.le (x : e.Lp P n) (l : n ≤ m) : e.Lp P m := by
  cases e
  exacts [x, x, x.imp fun _ => .imp_left (·.trans l), x.imp fun _ => .imp_left (·.trans l), x.imp fun _ => .imp_left (·.trans l), x.imp fun _ => .imp_left (·.trans l)]
theorem Lp.bind0 {f : α → XP β} (t : ∀ a, P a → (f a).Lp Q m) : ∀ {n}, e.Lp P n → (e.bind f).Lp Q (n + m) := by
  induction e with
  | pure => exact fun x => (t _ x).le (Nat.le_add_left _ _)
  | fail => exact id
  | send _ _ _ ih | cols _ _ _ _ _ _ ih | round _ _ _ _ _ ih => exact fun ⟨r, a, x⟩ => ⟨r + m, by omega, fun w => ih _ (x w)⟩
  | root _ _ _ ih => exact fun ⟨r, a, x⟩ => ⟨r + m, by omega, ih _ x⟩
theorem Lp.bind {f : α → XP β} (x : e.Lp P n) (t : ∀ a, P a → (f a).Lp Q m) : (e.bind f).Lp Q (n + m) := bind0 t x
theorem Lp.test {c : Bool} {k} (x : c → (k ()).Lp P n) : (test c k).Lp P n := by unfold XP.test; split; exacts [x ‹_›, trivial]
theorem Lp.snd {c k} (x : ∀ c, Lp P (k c) n) : Lp P (send m c k) (16 * m + n) := ⟨_, le_rfl, x⟩
theorem Lp.rnd {b s f0 f1 k} (x : ∀ c, Lp P (k c) n) : Lp P (round b s f0 f1 k) (67 + n) := ⟨_, le_rfl, x⟩
theorem Lp.rt {l s k} (x : Lp P (k ()) n) : Lp P (root l s k) (32 + n) := ⟨_, le_rfl, x⟩
theorem Lp.col {j l nb N a o t k} (x : ∀ c, Lp P (k c) n) : Lp P (cols j l nb N (pts a o t N) k) (t * (nb + 32 * lg N) + n) := ⟨_, by simp [pts], x⟩
abbrev Ln (e : XP α) := e.Lp fun _ => True
theorem Ln.fin (x : e.Ln n) (f : α → β) : (e.bind fun a => .pure (f a)).Ln n := x.bind (m := 0) fun _ _ => trivial
theorem ln_sumr (io v) : (sumr io v).Ln 99 := .snd (n := 67) fun _ => .rnd (n := 0) fun _ => trivial
theorem ln_eqr (io r v) : (eqr io r v).Ln 99 := .snd (n := 67) fun _ => .rnd (n := 0) fun _ => trivial
theorem ln_rounds {f} (h : ∀ i v, Ln (f i v) 99) : ∀ n i v, (rounds f n i v).Ln (99 * n)
  | 0, _, _ => trivial
  | n + 1, _, _ => ((h _ _).bind fun _ _ => (ln_rounds h n _ _).fin _).le (by omega)
variable {g : Log} {sid : Str} {l : ℕ}
theorem ones_len : ∀ {b r}, ones b = some r → b.length = r.1 + 1 + r.2.length
  | false :: _, _, rfl => by simp [Nat.add_comm]
  | true :: _, _, e => by obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 e; have := ones_len u; simp; omega
theorem read_len {nb} : ∀ {d s r}, readCols g sid l nb d s = some r → s.length ≤ d.length * nb + r.2.length ∧ r.1.length = d.length
  | [], _, _, rfl => by simp
  | _ :: _, _, _, e => by
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 e
    have := read_len u
    simp [Nat.succ_mul] at this ⊢; omega
theorem alone_len {ht w x h s r} (e : alone g sid l ht w x h s = some r) : s.length ≤ 32 + r.2.length := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
  dsimp only; split <;> simp; omega
theorem climb1_len {ht w} : ∀ {d s r}, climb1 g sid l ht w d s = some r → s.length ≤ 32 * d.length + r.2.length ∧ r.1.length ≤ d.length
  | [], _, _, e => by rw [climb1] at e; cases e; simp
  | [(_, _)], _, _, e => by rw [climb1] at e; obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨alone_len u, le_rfl⟩
  | (_, _) :: (y, h) :: d, _, _, e => by
    rw [climb1] at e
    split at e <;> obtain ⟨_, v, e⟩ := Option.bind_eq_some_iff.1 e <;> obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 e
    · have := climb1_len (d := d) u; simp; omega
    · have := climb1_len (d := (y, h) :: d) u; have := alone_len v; simp at *; omega
theorem climb_len : ∀ {n ht w d s r}, SealLevels.climb g sid l n ht w d s = some r → s.length ≤ 32 * d.length * n + r.2.length
  | 0, _, _, _, _, _, rfl => by simp
  | n + 1, _, _, _, _, _, e => by
    obtain ⟨_, u, e⟩ := Option.bind_eq_some_iff.1 e
    have a := climb1_len u
    have := climb_len e
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 32 a.2)
    rw [Nat.mul_succ]; omega
theorem run_len (e : XP α) : ∀ c r m, e.run g sid c = some r → e.Ln m → 8 * c.s.length + c.nb.length ≤ 8 * m + 7 := by
  induction e with
  | pure => intro c r m e _; obtain ⟨⟨a, -, -, b, -⟩, -⟩ := Option.ite_none_right_eq_some.1 e; rw [List.isEmpty_iff.1 a]; simp; omega
  | fail => exact nofun
  | send _ _ _ ih =>
    rintro c r m e ⟨_, a, x⟩
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
    have := ih _ _ _ _ e (x _); simp at this; omega
  | round _ _ _ _ _ ih =>
    rintro c r m e ⟨_, a, x⟩
    obtain ⟨b, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨_, u, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, v, u⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨w, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 u
    have := ih _ _ _ _ e (x _); have := ones_len v; simp at *; omega
  | root _ _ _ ih =>
    rintro c r m e ⟨_, a, x⟩
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    have := ih _ _ _ _ e x; simp at this; omega
  | cols _ _ nb N qs _ ih =>
    rintro c r m e ⟨_, a, x⟩
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, u, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, v, u⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨_, w, u⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 u).2
    have b := read_len v
    have d := climb_len w
    have := ih _ _ _ _ e (x _)
    have := Nat.mul_le_mul_right (nb + 32 * lg N) (SealLevels.sort_ok qs).1
    rw [List.length_map, b.2, Nat.mul_comm 32, Nat.mul_assoc] at d
    rw [Nat.mul_add] at this
    dsimp only at *; omega
theorem verify_len {s r} (v : e.verify g sid s = some r) (x : e.Ln m) : s.length ≤ m + 2 := by
  obtain ⟨⟨-, a, -⟩, v⟩ := Option.ite_none_right_eq_some.1 v
  obtain ⟨_, u, -⟩ := Option.map_eq_some_iff.1 v
  have := run_len e _ _ _ u x
  simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, a, List.length_drop] at this
  omega
end XP
open XP
namespace SealFront
variable {ι : Type}
theorem lp_eqs : ∀ r v, (eqs r v).Lp (·.1.length = r.length) (99 * r.length)
  | [], _ => rfl
  | _ :: r, _ => Lp.le (n := 99 + (99 * r.length + 0)) ((ln_eqr _ _ _).bind fun _ _ => (lp_eqs r _).bind fun _ e => by exact congrArg (· + 1) e) (by simp; omega)
theorem ln_cross : ∀ k n p v, (cross k n p v).Ln (99 * k + 16 * halve k n + 67)
  | 0, _, _, _ => Lp.le (.snd fun _ => .rnd (n := 0) fun _ => trivial) (by simp [halve])
  | k + 1, _, _, _ => Lp.le (.snd fun _ => .rnd fun _ => (ln_cross k _ _ _).fin _) (by rw [halve]; omega)
theorem take_size (G : Prog) (al) : ∀ l o t, (G.take al l o t).2.size = t.size + l.length
  | [], _, _ => rfl
  | _ :: l, _, _ => (take_size G al l _ _).trans (by simp; omega)
def key (d : ℕ) (l l' : List (Dy ι)) : Prop := (len l' = len l ∧ l'.map (·.u.md) = l.map (·.u.md)) ∧ ∀ x ∈ l', x.T.size = x.u.md.ents[d]!.length
theorem lp_downs (d) : ∀ (l : List (Dy ι)) v, (downs d l v).Lp (key d l ·.1) (99 * len l)
  | [], _ => ⟨⟨rfl, rfl⟩, nofun⟩
  | ⟨u, o, r, T, f⟩ :: l, v => Lp.le (Lp.bind (P := fun s => (s.1.r.length = r.length ∧ s.1.u = u) ∧ s.1.T.size = u.md.ents[d]!.length) (n := 99 * r.length) (by
      rw [down1]; split
      exacts [⟨⟨rfl, rfl⟩, (take_size ..).trans (Nat.zero_add _)⟩, (lp_eqs r _).bind (m := 0) fun _ e => ⟨⟨e, rfl⟩, (take_size ..).trans (Nat.zero_add _)⟩])
    fun _ e => (lp_downs d l _).bind (m := 0) fun _ x => ⟨⟨congrArg₂ (· + ·) e.1.1 x.1.1, congrArg₂ List.cons (congrArg Un.md e.1.2) x.1.2⟩,
      List.forall_mem_cons.2 ⟨e.1.2 ▸ e.2, x.2⟩⟩) (by simp [len]; omega)
theorem lp_level (d) (l : List (Dy ι)) (v) (pl : placed ((l.map (·.u.md)).map fun m => (d == 1 && m.fold, m.ents[d]!.length))) :
    (level d l v).Lp (fun s => len s.1 = len l ∧ s.1.map (·.u.md) = l.map (·.u.md)) (99 * len l + 2507) := (lp_downs d l v).bind fun s e => .test fun _ => by
  have k : ∀ p : List ℕ, let u := s.1.zipIdx.map fun z => ({z.1 with off := p[z.2]!} : Dy ι); len u = len l ∧ u.map (·.u.md) = l.map (·.u.md) := fun p => by
    refine ⟨?_, ?_⟩
    · rw [← e.1.1, len, len, List.map_map, ← List.zipIdx_map_fst 0 s.1, List.map_map, List.zipIdx_map_fst]; rfl
    · rw [← e.1.2, List.map_map, ← List.zipIdx_map_fst 0 s.1, List.map_map, List.zipIdx_map_fst]; rfl
  rw [← e.1.2, List.map_map, ← List.map_congr_left (f := fun x => (d == 1 && x.u.md.fold, x.T.size)) fun x m => by rw [e.2 x m]; rfl] at pl
  have pl := (of_decide_eq_true pl).2.2
  split
  exacts [k _, ((ln_cross _ _ _ _).le (by omega)).bind (m := 0) fun _ _ => ⟨(by rw [len, List.map_map]; rfl : len _ = _).trans (k _).1, (List.map_map ..).trans (k _).2⟩]
theorem ln_levels : ∀ d (l : List (Dy ι)) v, (∀ e < d, placed ((l.map (·.u.md)).map fun m => (e == 1 && m.fold, m.ents[e]!.length))) → (levels d l v).Ln (d * (99 * len l + 2507))
  | 0, _, _, _ => trivial
  | d + 1, l, v, p => ((lp_level d l v (p d d.lt_succ_self)).bind fun s e => e.1 ▸ ln_levels d s.1 s.2 fun j u => e.2 ▸ p j (by omega)).le (by rw [Nat.succ_mul d]; omega)
theorem ln_front (wd) {gs : List (Grp ι)} (h : gs.length ≤ 4) (n : ∀ g ∈ gs, g.its.size ≤ 2 ^ 13) (sh : shape (gs.flatMap fun g => g.G.mods g.its.size)) (L) :
    (front wd gs L).Ln (67 + (38275 + 99 * L)) := by
  unfold front
  refine .test fun c => .rnd fun co => Lp.bind ((ln_levels _ _ _ fun d m => ?_).le ?_) fun _ _ => .test fun _ => (ln_rounds (fun _ _ => ln_sumr _ _) _ _ _).fin _
  · refine (congrArg (fun l => placed (List.map _ l) = true) ?_).mp (List.all_eq_true.1 sh d (List.mem_range.2 m))
    rw [List.map_flatMap, ← List.zipIdx_map_fst 0 gs, List.flatMap_map, List.zipIdx_map_fst]
    refine List.flatMap_congr fun z _ => ?_
    simp only [Grp.units, Prog.mods, Grp.bat, decide_eq_true_eq]
    split <;> simp [Grp.mk1, Un.md, Grp.bat, Function.comp_def, *]
  refine Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.mul_le_mul_left 99 (?_ : _ ≤ 52)) 2507)
  rw [len, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  refine (List.sum_le_card_nsmul _ 13 (List.forall_mem_map.2 fun z y => ?_)).trans (by simp; omega)
  have := lg_le' (n _ (List.fst_mem_of_mem_zipIdx y))
  simp only [Function.comp, Grp.units]
  split <;> simp [Grp.mk1, Function.comp_def]; omega
end SealFront
namespace SealLevels
theorem ln_tower (l) : ∀ d a, (tower l d a).Ln (d * (198 * l + 2044))
  | 0, _ => trivial
  | d + 1, _ => have s : ∀ r v, (stage l r v).Ln (99 * l + (99 * 9 + (16 * 4 + (67 + 0)))) := fun _ _ => (ln_rounds (fun _ _ => ln_eqr _ _ _) _ _ _).bind fun _ _ =>
      (ln_rounds (fun _ _ => ln_sumr _ _) _ _ _).bind fun _ _ => .snd fun _ => .rnd fun _ => trivial
    ((s _ _).bind fun _ _ => (s _ _).bind fun _ _ => ln_tower l d _).le (by rw [Nat.succ_mul d]; omega)
theorem ln_switch : ∀ m e v, (switch m e v).Ln (83 * m)
  | 0, _, _ => trivial
  | m + 1, _, _ => Lp.le (.snd fun _ => .rnd fun _ => (ln_switch m _ _).fin _) (by omega)
theorem ln_sums (n v) : (XL.sums n v).Ln (99 * n) := (ln_rounds (fun _ _ => ln_sumr _ _) _ _ _).fin _
theorem ln_folds (L : XL) (co) : ∀ h i m a b v, (L.folds co h i m a b v).Ln (67 + 211 * h)
  | 0, _, _, _, _, _ => .rnd fun _ => trivial
  | h + 1, _, _, _, _, _ => .rnd fun _ => Lp.le (.snd fun _ => .snd fun _ => (ln_folds L co h _ _ _ _ _).fin _) (by omega)
def lvB (top : XL) : List XL → ℕ
  | [] => 300 + 16 * (top.np + top.H + 2 ^ top.lm + top.k / 4) + 99 * (lg top.w + top.lm) + top.t * (16 * top.w + 32 * lg top.N)
  | L :: l => 1422 + 16 * (4 * L.t3 + L.H) + 99 * L.lm + L.t * (16 * L.w + 32 * lg L.N) + lvB top l
theorem ln_levels {top : XL} : ∀ (l : List XL) j cl m, Ln cl m → (XL.levels top l j cl).Ln (m + lvB top l)
  | [], _, _, m, x => Ln.fin (e := top.last _ _) (Lp.le (.rt (.rnd fun _ => .snd fun _ => x.bind fun _ _ => (ln_sums _ _).bind fun _ _ => (ln_sums _ _).bind fun _ _ => .snd fun _ =>
      .test fun _ => .rnd fun _ => .snd fun _ => .test fun _ => .rnd fun _ => .snd fun _ => .rnd fun _ => .col (n := 0) fun _ => .test fun _ => trivial)) (by rw [lvB]; omega)) _
  | v :: l, _, _, m, x => Lp.le (.rt (.rnd fun _ => .snd fun _ => .snd fun _ => x.bind fun _ _ => .snd fun _ => (ln_folds _ _ _ _ _ _ _ _).bind fun _ _ =>
      Lp.bind (P := fun _ => True) (.snd fun _ => .rnd fun _ => (ln_sums _ _).bind fun _ _ => .snd fun _ => .test fun _ => .rnd (n := 0) fun _ => trivial) fun _ _ =>
      (ln_levels l _ _ (67 + (v.t * (16 * v.w + 32 * lg v.N) + 83 * 2)) (by exact .rnd fun _ => .col fun _ => (ln_switch _ _ _).fin _)).fin _)) (by rw [lvB]; omega)
theorem ents_ln : ∀ E ∈ xents, 891 * lg E.J + lvB E.top E.ins ≤ 124800 := by decide +kernel
end SealLevels
attribute [local irreducible] SealFront.covers xents in
theorem seal_len {f0 : Files Lib} (c : f0.coversBoth) {g its ix s z} (v : sealV theM f0 g its (ix, s) = .ok z) : List.length s ≤ 172000 := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok] at v
  obtain ⟨-, lo, _, -, r, v, -⟩ := v
  generalize sortL _ = l at lo v
  refine verify_len (m := 171998) v ?_
  rw [show theM.ver = Files.ver from rfl, Files.ver]
  refine Lp.test fun _ => ?_
  have e : (f0.groups l).map _ = _ := SealFront.groups_sub _
  have sub : ((f0.groups l).map (·.G)).Sublist [f0.x.pair, f0.x.full, f0.x.pair1, f0.x.full1] := by
    have := congrArg (List.map Prod.fst) e
    rw [List.map_map] at this
    exact (show (f0.groups l).map (·.G) = _ from this) ▸ List.filter_sublist.map _
  unfold Files.coversBoth SealFront.covers at c
  have f := fun wd => SealFront.ln_front wd (gs := f0.groups l) (by simpa using sub.length_le) (fun g m => by
    obtain ⟨s, -, y⟩ := List.mem_flatMap.1 (List.mem_filter.1 (e ▸ List.mem_map_of_mem m)).1
    rcases List.mem_pair.1 y with y | y <;> rw [show g.its = _ from (Prod.ext_iff.1 y).2] <;>
    exact ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans lo.2.1.1) (List.all_eq_true.1 (Bool.and_eq_true_iff.1 c).2 _ (SealFront.mem_shapes sub))
  dsimp only
  unfold back
  split
  · trivial
  have := ents_ln _ (List.mem_of_find?_eq_some ‹_›)
  exact ((ln_levels _ _ _ _ ((f _ _).bind fun _ _ => (ln_tower _ _ _).bind fun _ _ => (ln_switch _ _ _).fin _)).fin _).le (by omega)
end ByteValidator
#print axioms ByteValidator.seal_len
