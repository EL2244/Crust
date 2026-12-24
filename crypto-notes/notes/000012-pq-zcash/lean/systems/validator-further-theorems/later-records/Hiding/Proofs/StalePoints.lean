import Hiding.Proofs.TaggedPlays
/-! Stale points are clashes, stalls or hits; modes 0 and 1 agree until a point is stale. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat MarkedBlocks Function
theorem zero_iff {p : Pt} {a : Ans} {i : Fin 7} (h : p[127]! = Fin.ofNat 256 (i + 1)) : Play.clear p a = a ↔ val (a 0).1 % 2 ^ bts i = 0 := by
  have k : ∀ b : Byte, (b &&& 240 = b ↔ b.1 % 16 = 0) ∧ (b &&& 252 = b ↔ b.1 % 4 = 0) := by decide +kernel
  have e : Play.clear p a = a ↔ (Play.clear p a 0).1 = (a 0).1 := ⟨fun e => by rw [e], fun e => funext fun j => by
    by_cases u : j = 0
    exacts [u ▸ Subtype.ext e, if_pos u]⟩
  rw [e, Play.clear, if_neg (· rfl)]
  simp only [h, (by decide : ∀ i : Fin 7, Fin.ofNat 256 (i + 1) = 7 ↔ i = 6)]
  obtain ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩, u⟩ := a 0 <;> try cases u
  have m : l.mapIdx (fun _ b => b) = l := List.ext_getElem (by simp) (by simp)
  have := k z
  have v : ∀ c, c = 4 ∨ c = 16 → ((x + 256 * (y + 256 * (z + 256 * val l))) % (65536 * c) = 0 ↔ 0 = x.1 ∧ 0 = y.1 ∧ z.1 % c = 0) := fun c u => by
    obtain ⟨w, e⟩ : ∃ w, z + 256 * val l = z % c + c * w := ⟨z / c + 256 / c * val l, by rcases u with rfl | rfl <;> omega⟩
    have : z % c < c := Nat.mod_lt _ (by omega)
    rw [e]
    generalize z.1 % c = t at this
    rcases u with rfl | rfl <;> omega
  by_cases c : i = 6 <;> simp [c, List.mapIdx_cons, val, bts, m, show ∀ i : ℕ, ¬ i + 1 + 1 + 1 < 2 by omega, this.1, this.2, Fin.ext_iff (a := 0), v 4 (.inl rfl), v 16 (.inr rfl)]
theorem call_tl {α : Type} {R : Q α → Q α → Prop} (r : ∀ p k k', (∀ y, R (k y) (k' y)) → R (.ask p none k) (.ask p none k')) {a ro n n' e e'} {d x x' : Str} {m}
    (l : x.length = m ∧ x'.length = m) (d0 : m ≤ 80 ∧ 80 < d.length + m) (h : ∀ u : Str, u.length + m = 128 → R (.ask (u ++ x) n e) (.ask (u ++ x') n' e')) :
    R (callQ a ro (d ++ x) n e) (callQ a ro (d ++ x') n' e') := by
  rw [← List.take_append_drop (d.length + m - 80) d, List.append_assoc, List.append_assoc]
  refine call_ind (fun p k k' _ => r p k k') (by simp; omega) (by simp; omega) fun y => ?_
  rw [gpt, gpt, zf_self (by simp; omega), zf_self (by simp; omega), ← List.append_assoc, ← List.append_assoc _ _ x']
  exact h _ (by simp [(y 0).2]; omega)
theorem rdz_mix (a y) : rdz (mix (some a) y) = rdz a := congrArg (fun l : List Str => l.flatten.take _) (List.map_congr_left fun j m => congrArg _ (if_neg fun e => by
  have : j < 511 := List.mem_range.1 m
  have : (1 + j) % 512 = 0 := congrArg Fin.val e
  omega))
theorem tries_pos {α : Type} {b ask co} {e : _ → Q α} {no k} : ∀ {f}, 0 < f → ∃ t, tries b ask co e f no k = ask no k t
  | _ + 1, _ => ⟨_, rfl⟩
attribute [local irreducible] tries in
theorem rounds_0 {α : Type} {S : Q α → Prop} {d : Rz} {tag put use e w l ds ns cs} (h : ∀ t, let s := sheaf 0 0 w 2 0
    S (callQ 4 "q" (d.hd ++ l ++ ds ++ tlZ d.o 0 s) (some ⟨tag 0 0 0, d.pre, s, s, d.w', put 0 0⟩) t)) : S (rounds d tag put use e (List.finRange 7) w l ds ns cs) := by
  rw [← List.drop_zero (l := List.finRange 7), drop7 (by decide), rounds, List.foldr_cons, (tries_pos (Nat.two_pow_pos _)).choose_spec]
  exact h _
theorem ordd {α : Type} {c μ Bf} : ∀ (l : List Ans) (s : Ms α), (∀ m < l.length, ∀ p q, Bf p q → ((l.take (m + 1)).foldl (go c μ) s).g q ≠ none →
    ((l.take m).foldl (go c μ) s).g p ≠ none) → Ordd c μ Bf l s
  | [], _, _ => trivial
  | _ :: l, _, h => ⟨h 0 (Nat.succ_pos _), ordd l _ fun m u => h (m + 1) (Nat.succ_lt_succ u)⟩
variable {W : Warden} {B : Prover W.Files} (Z : Hg W.Files (Cfg × W.Files × (Coin → Hg W.Files Bundle))) {T R : ℕ} (n : ℕ) (σ : Fin R → Lot × Luck) (r : Coin)
noncomputable def topG (tg : ℕ → Fin 7 → ℕ → Fin 2 → ℕ) (ta : ℕ → Fin 3 → ℕ) : Q (Out B.V) := let f := fun j => relT B n (tg j); let g := fun j => appT n (ta j); let s := ((List.ofFn σ)[·]?)
  .ask [] none fun _ => Z.gen B n f g s (fun y => (y.2.2 r).gen B n f g s fun o _ => .done ⟨y.1, y.2.1, o.1, ⟨[], [], [], [], []⟩⟩) 0
theorem top_eq : Z.top B n ((List.ofFn σ)[·]?) r = topG Z n σ r (fun _ _ _ _ => 1) fun _ _ => 0 := by simp only [Hg.top, play_eq]; rfl
variable {n σ} in
theorem top_rel {S : ℕ → Q (Out B.V) → Q (Out B.V) → Prop} {n' σ' tg tg' ta ta'} (g : n < 4 ↔ n' < 4) (a : ∀ j p k k', (∀ y, S j (k y) (k' y)) → S j (.ask p none k) (.ask p none k'))
    (dn : ∀ j t t', S (j + 1) t t' → S j t t') (fl : ∀ j m t t', m.u = 3 ∨ m.u = 2 → m.put = none → S j t t' → S j (.ask [] (some m) fun _ => t) (.ask [] (some m) fun _ => t'))
    (x : ∀ (j : Fin R) e e', (∀ y, S (j + 1) (e y) (e' y)) → (∀ c fl J, Formed B c fl J → S j (relT B n (tg j) c fl J (σ j).1 e) (relT B n' (tg' j) c fl J (σ' j).1 e')) ∧
      ∀ (fl : W.Files) q z pc, S j (appT n (ta j) fl q z pc (σ j).2 e) (appT n' (ta' j) fl q z pc (σ' j).2 e')) (u : ∀ j o, S j (.done o) (.done o)) :
    S 0 (topG Z n σ r tg ta) (topG Z n' σ' r tg' ta') :=
  have k := fun α e e' => gen_rel (α := α) (e := e) (e' := e') (N := fun j _ _ => S j) (rel := fun j => relT B n (tg j)) (rel' := fun j => relT B n' (tg' j)) (app := fun j => appT n (ta j))
    (app' := fun j => appT n' (ta' j)) (σ := ((List.ofFn σ)[·]?)) (σ' := ((List.ofFn σ')[·]?)) g (fun j => by simp only [List.getElem?_ofFn]; split <;> rfl) a
    (fun _ _ _ h => ⟨dn _ _ _ h, fun _ _ => dn _ _ _ h⟩) (fun j _ _ _ h => chain_rel (a j) (fun p => a j p _ _ h) ..) (fun _ _ _ _ _ _ c => fl _ _ _ _ (c.imp_right And.left) rfl)
    fun j L m L' m' => by
      simp only [List.getElem?_ofFn, Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at m m'
      exact m.2 ▸ m'.2 ▸ x ⟨j, m.1⟩
  a _ _ _ _ fun _ => k _ _ _ (fun _ => k _ _ _ (fun _ _ => u _ _) _) Z 0
noncomputable abbrev topT : Q (Out B.V) := topG Z n σ r tagG tagA
theorem top_ok : Okz R 0 (topT (B := B) Z n σ r) := top_rel Z r (S := fun j t _ => Okz R (32 * j) t) (σ' := σ) (tg' := tagG) (ta' := tagA) .rfl (fun _ => Okz.idle)
  (fun _ _ _ h => h.le (by omega)) (fun _ _ _ _ c _ h => .ask fun _ => ⟨_, h, le_rfl, fun | _, rfl => by omega⟩) (fun _ e _ h => ⟨fun _ _ _ _ => (rounds_ok h 7 0 rfl ..).le (by omega),
    fun _ _ _ _ => idle_rel (R := fun t _ => Okz R _ t) (t' := e []) Okz.idle (three_ok h)⟩) fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩
theorem sim_ask {α : Type} {M C Y} (p) (k k' : Ans → Q α) (h : ∀ y, MarkedBlocks.Sim M C Y (k y) (k' y)) : MarkedBlocks.Sim M C Y (.ask p none k) (.ask p none k') := .ask p .none fun y _ => h y
theorem sim_call {α : Type} {M C Y a ro d m m'} {k k' : Ans → Q α} (h : ∀ p, MarkedBlocks.Sim M C Y (.ask p m k) (.ask p m' k')) : MarkedBlocks.Sim M C Y (callQ a ro d m k) (callQ a ro d m' k') := .chain h ..
/-- Tags change nothing. -/
theorem retag : MarkedBlocks.Sim (fun p m m' => (m = {m' with u := m'.u % 4} ∧ (n < 1 → m.put = none)) ∧ ∀ a, cZ p m a ↔ cT p m' a) ⊤ ⊥ (Z.top B n ((List.ofFn σ)[·]?) r) (topT Z n σ r) := by
  rw [top_eq]
  refine top_rel Z r (S := fun _ => MarkedBlocks.Sim _ _ _) .rfl (fun _ => sim_ask) (fun _ _ _ => id) (fun _ m _ _ c z h => .ask _ (.some ⟨⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => z⟩, fun _ =>
    iff_of_true (fun _ => by omega) fun _ => by omega⟩) fun _ _ => h) (fun j _ _ h => ⟨fun _ _ J f => rounds_rel (fun i no k _ x s _ _ h => call_tl sim_ask ⟨tl_len .., tl_len ..⟩
      (by have := f.hd.1; simp only [rzOf, List.length_append]; omega) fun u l => .ask _ (.some ⟨⟨by rw [show tagG j i no k % 4 = 1 from (tagG_eq ..).1], fun z => if_pos z⟩, fun a => ?_⟩) fun _ _ => h _ fun _ => rfl) h _ _ _ _ _ _,
    fun _ _ _ _ => idle_rel sim_ask (three_rel (fun i _ _ _ _ _ _ _ _ _ h => sim_call (fun _ => .ask _ (.some ⟨⟨by rw [show tagA j i % 4 = 0 by unfold tagA; omega], fun z => if_pos z⟩, fun _ =>
      iff_of_true nofun fun z => by unfold tagA at z; dsimp only at z; omega⟩) fun _ _ => h _ rfl)) h)⟩) fun _ => .done
  rw [cT_G, ← zero_iff (p := u ++ tlZ ((hdX J).g / 8) i s) (by
    rw [tlZ, ← List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp [H_len]; omega), show 127 - _ = 0 by simp [H_len]; omega]; rfl)]
  exact forall_prop_of_true rfl
theorem tag_run {μ} (h : μ = (·.put) ∨ n < 1 ∧ μ = fun _ => none) (l : List Ans) : let s := l.foldl goZ (Z.top B n ((List.ofFn σ)[·]?) r).init
    let s' := l.foldl (go cT μ) (topT Z n σ r).init; s.t.out = s'.t.out ∧ s.g = s'.g ∧ s.ms.map (·.2) = s'.ms.map fun z => {z.2 with u := z.2.u % 4} :=
  MarkedBlocks.Sim.run (S := ⊤) (fun _ _ _ ⟨⟨a, b⟩, c⟩ => ⟨fun y => by
    obtain rfl | ⟨u, rfl⟩ := h
    exacts [if_congr (c y) (by rw [a]) rfl, by rw [b u, ite_self, ite_self]], a⟩) l (retag Z n σ r) rfl (.inl fun _ _ _ => trivial)
abbrev NewT (l : List Ans) : Prop := MarkedBlocks.New cT (·.put) (·.u % 4 < 2) l (topT (B := B) Z n σ r).init
theorem NewT.real {l} (h : NewT (B := B) Z n σ r l) : NewZ l (Z.top B n ((List.ofFn σ)[·]?) r).init :=
  MarkedBlocks.Sim.new (fun _ _ _ ⟨⟨a, _⟩, c⟩ => ⟨fun y => if_congr (c y) (by rw [a]) rfl, by rw [a]; exact id⟩) l (retag Z n σ r) h
def swp (q : Fin R) : Fin R → Lot × Luck := let L := σ q
  update σ q ({L.1 with key := update L.1.key 0 L.1.key', key' := L.1.key 0}, {L.2 with key := L.2.key', key' := L.2.key})
theorem hdz_swap {p} {m m' : Mark} (e : m'.u = m.u) (u : m.u % 4 ≠ 1) (s : m'.shade = (H m.c1).take 60) (h : Hdz p m false) : Hdz p m' true :=
  have z := h.resolve_right fun z => u z.1; .inl ⟨e ▸ z.1, z.2.trans s.symm⟩
attribute [local irreducible] H callQ sheaf c1z rounds in
theorem flipz (q) {l} : MarkedBlocks.Fst cT (·.put) (fsz R) Hdz q false l (topT (B := B) Z n σ r).init → MarkedBlocks.Fst cT (·.put) (fsz R) Hdz q true l (topT (B := B) Z n (swp σ q) r).init := by
  refine MarkedBlocks.Fst.flip (top_rel Z r (S := fun _ => MarkedBlocks.Sim _ _ _) .rfl (fun _ => sim_ask) (fun _ _ _ => id)
    (fun _ m _ _ c _ h => .ask _ (.some ⟨rfl, fun z => by have := fsz_iff.1 z; omega⟩) fun _ _ => h) (fun j e e' h => ?_) fun _ => .done) (top_ok Z n σ r).1.2
  by_cases u : j = q
  · subst u
    rw [swp, update_self]
    have a := fun m : Mark => (fsz_iff (m := m) (q := j)).2
    refine ⟨fun c fl J f => ?_, fun _ q _ _ => idle_rel sim_ask (call_tl sim_ask (m := 60) (by simp [H_len]) (by simp [Subtype.prop (Req.ty _)]; omega) fun _ _ =>
      .stop _ _ _ _ ⟨a _ (by simp [tagA]; omega), a _ (by simp [tagA]; omega), fun _ => hdz_swap rfl (by simp [tagA]) rfl⟩)⟩
    obtain ⟨f, f1, f2⟩ := f.hd
    refine rounds_0 fun _ => rounds_0 (S := (MarkedBlocks.Sim _ _ _ · _)) fun _ => ?_
    dsimp only [rzOf]
    refine call_tl sim_ask ⟨tl_len .., tl_len ..⟩ (by simp only [List.length_append]; omega) fun _ _ => .stop _ _ _ _ ⟨a _ (by simp [tagG_eq]), a _ (by simp [tagG_eq]), fun _ =>
      .imp (fun z => by simp [tagG_eq] at z) (.imp_right (.imp fun _ => .imp_right fun z => z.trans (congrArg (fun w => (H (frame 31 _ ((sheaf 0 0 w 2 0).take 128))).take 60) ?_)))⟩
    obtain _ | ⟨y, J⟩ := J
    · cases f1
    simp only [GOf, wOf, List.zipIdx_cons, List.map_cons, List.take_succ_cons, List.take_zero, List.map_nil, List.tail_cons, List.map_map]
    refine congrArg _ (List.map_congr_left fun z m => congrArg (fun κ : Wd 32 => c1z κ _) (update_of_ne (fun x => ?_) _ _).symm)
    have := List.mem_zipIdx m
    have : z.2 % 8 = 0 := congrArg Fin.val x
    simp only [List.length_cons] at f2
    omega
  · rw [swp, update_of_ne u]
    have : j.1 ≠ q.1 := fun x => u (Fin.ext x)
    exact ⟨fun _ _ _ _ => rounds_rel (fun _ _ _ _ _ _ _ _ h => sim_call (fun _ => .ask _ (.some ⟨rfl, fun z => by have := fsz_iff.1 z; simp only [tagG_eq] at this; omega⟩)
      fun _ _ => h _ fun _ => rfl)) h .., fun _ _ _ _ => idle_rel sim_ask (three_rel (fun _ _ _ _ _ _ _ _ _ _ h => sim_call (fun _ => .ask _
        (.some ⟨rfl, fun z => by have := fsz_iff.1 z; simp only [tagA] at this; omega⟩) fun _ _ => h _ rfl)) h)⟩
theorem top_gd {Bf gT} (O : Ord gT Bf) (O2 : OrdCross gT Bf) : Gd (·.u % 4 < 2) (fsz R) Hdz Bf gT (topT (B := B) Z n σ r) ⊥ ⊥ fun _ => none := by
  have i := fun p (k k' : Ans → Q (Out B.V)) (h : ∀ y A D g, Le g gT → Gd (·.u % 4 < 2) (fsz R) Hdz Bf gT (k y) A D g) A D g (_ : Le g gT) =>
    show Gd _ _ _ _ _ (.ask p none k) A D g from .inl ⟨nofun, fun _ _ _ l _ => h _ _ _ _ l⟩
  exact top_rel Z r (S := fun _ t _ => ∀ A D g, Le g gT → Gd (·.u % 4 < 2) (fsz R) Hdz Bf gT t A D g) (σ' := σ) (tg' := tagG) (ta' := tagA) .rfl (fun _ => i) (fun _ _ _ => id)
    (fun _ _ _ _ c _ h _ _ _ _ => .inl ⟨fun | _, rfl => by omega, fun _ _ _ l _ => h _ _ _ l⟩) (fun j e _ h => ⟨fun _ _ _ f _ _ _ l => rounds_gd O j.2
      (by have := f.hd.1; simp only [rzOf, List.length_append]; omega) h 7 0 rfl _ _ _ _ _ _ _ _ rfl rfl l (.inl rfl), fun _ _ _ _ =>
      idle_rel (R := fun t _ => ∀ A D g, Le g gT → Gd _ _ _ _ _ t A D g) (t' := e []) i (three_gd O j.2 O2 h)⟩) (fun _ _ _ _ _ _ => trivial) _ _ _ nofun
def Shd {α : Type} (s : Ms α) : Prop := ∃ m ∈ s.ms.map (·.2), m.u < 2 ∧ ∃ p, s.g p ≠ none ∧ Hdz p m true
def Stl' {α : Type} (s : Ms α) : Prop := Pair (·.take 60) fun x => ∃ m ∈ s.ms.map (·.2), x = m.c1
theorem stale : (U (Fin R → Lot × Luck)).E (fun σ => (U (Tape T)).P fun ω => ¬ NewT (B := B) Z n σ r (.ofFn ω)) ≤ (U (Fin R → Lot × Luck)).E fun σ =>
    let s := fun ω : Tape T => (List.ofFn ω).foldl goZ (Z.top B n ((List.ofFn σ)[·]?) r).init
    2 * (U (Tape T)).P (fun ω => Shd (s ω)) + (U (Tape T)).P (fun ω => Stl' (s ω)) + 24 * T ^ 2 / 2 ^ 256 := by
  let F := fun b (σ : Fin R → Lot × Luck) (ω : Tape T) q => MarkedBlocks.Fst cT (·.put) (fsz R) Hdz q b (.ofFn ω) (topT (B := B) Z n σ r).init
  let P := fun σ : Fin R → Lot × Luck => (⟨r, nofun, Z.top B n ((List.ofFn σ)[·]?) r⟩ : Play B.V 0)
  have a : ((U _).E fun σ => (U _).P fun ω => ∃ q, F false σ ω q) ≤ (U _).E fun σ => (U _).P fun ω => ∃ q, F true σ ω q := by
    refine (Law.E_mono _ fun σ => (Law.P_mono _ fun _ ⟨q, x⟩ => ⟨q, mem_univ q, x⟩).trans (Law.P_exists _ univ _)).trans ((Law.E_sum ..).trans_le ((sum_le_sum fun q _ =>
      (Law.E_mono _ fun σ => Law.P_mono _ fun ω => flipz Z n σ r q).trans_eq (E_equiv (Involutive.toPerm (swp · q) fun σ => by simp [swp])
        fun σ => (U (Tape T)).P fun ω => F true σ ω q)).trans ((Law.E_sum ..).symm.trans_le (Law.E_mono _ fun σ => (Law.E_sum ..).symm.trans_le (Law.E_mono _ fun ω => ?_)))))
    by_cases x : ∃ q, F true σ ω q
    · rw [ind_pos x, sum_eq_single x.choose (fun q _ n => ind_neg fun y => n (y.one x.choose_spec)) fun n => (n (mem_univ _)).elim]
      exact ind_le_one _
    · exact (sum_eq_zero fun q _ => ind_neg fun y => x ⟨q, y⟩).trans_le (ind_nonneg _)
  have b : ((U _).E fun σ => (U _).P fun ω => ∃ q, F true σ ω q) ≤ (U _).E fun σ => (U (Tape T)).P fun ω => Shd ((P σ).fin' (.ofFn ω)) :=
    Law.E_mono _ fun σ => Law.P_mono _ fun ω ⟨_, x⟩ => by
      obtain ⟨z, m, p, u, v⟩ := x.shade
      obtain ⟨-, e, f⟩ := tag_run (B := B) Z n σ r (.inl rfl) (.ofFn ω)
      exact ⟨_, (congrArg (_ ∈ ·) f).mpr (List.mem_map_of_mem m), v.elim (·.1.trans_lt two_pos) (·.1.trans_lt one_lt_two), p, (congrFun e p).trans_ne u, by simpa only [Hdz, Nat.mod_mod] using v⟩
  refine (Law.E_mono _ fun σ => (Law.P_mono (B := fun ω => (((∃ q, F false σ ω q) ∨ ∃ q, F true σ ω q) ∨ Stl' ((P σ).fin' (.ofFn ω))) ∨ ¬ CleanLinks (P σ).ask0 ((P σ).eff' ω)) _
    fun ω x => by_contra fun y => x ?_).trans ((Law.P_or ..).trans (add_le_add ((Law.P_or ..).trans (add_le_add (Law.P_or ..) le_rfl))
      (cleanLinks_le _ (P σ).eff_loc' (P σ).eff_0')))).trans ?_
  swap
  · simp only [not_or, not_not, not_exists] at y
    have G : ∀ m ≤ T, (((List.ofFn ω).take m).foldl (go cT (·.put)) (topT Z n σ r).init).g = Core.tab (P σ).ask0 ((P σ).eff' ω) m := fun m l => by
      rw [← (tag_run (B := B) Z n σ r (.inl rfl) _).2.1, ← (P σ).G_eq, (P σ).G_st _ m l, Play.ofFn_eff', Play.effL_take', Play.st_eff']; rfl
    refine Gd.new (Bf := fun p q => ∀ m, Core.tab (P σ).ask0 ((P σ).eff' ω) (m + 1) q ≠ none → Core.tab (P σ).ask0 ((P σ).eff' ω) m p ≠ none) (A := ⊥) (D := ⊥) _ ?_ (fun _ => False.elim) (ordd _ _ fun m l p q u => by rw [List.length_ofFn] at l; rw [G _ l, G _ l.le]; exact u m)
      (fun q b => by cases b; exacts [y.1.1.1 q, y.1.1.2 q]) fun z => y.1.2 (z.mono fun _ ⟨z, m, e⟩ =>
        ⟨_, (congrArg (_ ∈ ·) (tag_run (B := B) Z n σ r (.inl rfl) (.ofFn ω)).2.2).mpr (List.mem_map_of_mem m), e⟩)
    rw [← Play.take_all ω, G T le_rfl]
    exact top_gd Z n σ r y.2.one.ord y.2.ord
  · simp only [two_mul, Law.E_add, Law.E_const]
    exact add_le_add (add_le_add (add_le_add (a.trans b) b) le_rfl) le_rfl
def withA (β : Cell R → Ans) : Fin R → Lot × Luck := fun j => ({(σ j).1 with ans := fun i k => β (j, .inl (i, k))}, {(σ j).2 with ans := fun i => β (j, .inr i)})
attribute [local irreducible] H callQ sheaf c1z tries rdz rdc lk vk three rounds in
theorem sim01 (β : Cell R → Ans) : MarkedBlocks.Sim (fun _ m m' => m.u = m'.u ∧ (idz R m).map β = m'.put) (fun p m y => m.u % 4 < 2 → cT p m y → y = mix m.put y) ⊥
    (topT (B := B) Z 0 σ r) (topT Z 1 (withA σ β) r) := top_rel Z r (n := 0) (σ := σ) (tg := tagG) (ta := tagA)
      (S := fun _ => MarkedBlocks.Sim _ _ _) (by decide) (fun _ => sim_ask) (fun _ _ _ => id) (fun _ m _ _ c z h => .ask _ (.some ⟨rfl, z ▸ Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_ne_some.2
        fun x e => by have := congrArg Prod.fst (idz_iff.1 e); rcases x with ⟨_, ⟨_, _⟩ | _⟩ <;> simp only [cdz] at this <;> omega)⟩) fun _ _ => h) (fun j _ _ h => ⟨fun c fl J _ => by
      rw [relT, relT, show GOf B 1 c fl J (withA σ β j).1 = GOf B 0 c fl J (σ j).1 by simp only [GOf, bodyOf, withA, Nat.reduceLT, Nat.ofNat_pos, true_or, if_true]]
      refine rounds_rel (fun i no k _ _ _ _ _ h => ?_) h _ _ _ _ _ _
      exact sim_call fun _ => .ask _ (.some ⟨rfl, congrArg _ (idz_iff.2 (show cdz (j, .inl (i, k)) = _ by simp only [cdz, tagG_eq]))⟩) fun y c => h y fun z =>
        congrArg (Option.filter _ <| some ·) ((congrArg rdz (c _ rfl (by simp only [tagG_eq]; omega) (cT_G.2 z))).trans (rdz_mix ..)), fun fl q z pc => by
      rw [appT, appT, show apOf 1 W (W.hm fl) q z pc (withA σ β j).2 = apOf 0 W (W.hm fl) q z pc (σ j).2 by
        simp only [apOf, dat, withA, Nat.reduceLT, Nat.reduceAdd, Nat.ofNat_pos, true_or, if_true, if_false, lt_self_iff_false]]
      exact idle_rel sim_ask (three_rel (fun i _ _ _ _ _ _ _ _ _ h => sim_call (fun _ => .ask _ (.some ⟨rfl, congrArg _ (idz_iff.2 (show cdz (j, .inr i) = _ by
        simp only [cdz, tagA, Prod.mk.injEq]; omega))⟩) fun y c => h y ((congrArg (rdc i) (c _ rfl (by simp only [tagA]; omega) fun z => by simp only [tagA] at z; omega)).trans (rdc_mix ..)))) h)⟩)
      fun _ => .done
attribute [local irreducible] topG Hg.top List.ofFn in
theorem hop_le (F : Option (Out B.V) → List ℕ → Prop) : let p := fun n (σ : Fin R → Lot × Luck) (ω : Tape T) =>
      let s := (List.ofFn ω).foldl goZ (Z.top B n ((List.ofFn σ)[·]?) r).init; F s.t.out (s.ms.map (·.2.u))
    ((U _).E fun σ => (U _).P (p 0 σ)) ≤ (U _).E fun σ => (U (Tape T)).P (fun ω => ¬ NewT (B := B) Z 1 σ r (.ofFn ω)) + (U _).P fun ω => NewT (B := B) Z 1 σ r (.ofFn ω) ∧ p 1 σ ω := by
  intro p
  have t := fun n (σ : Fin R → Lot × Luck) μ h l => have := tag_run (B := B) Z n σ r (μ := μ) h l
    congrArg₂ F this.1 ((List.map_map ..).symm.trans ((congrArg (List.map Mark.u) this.2.2).trans (List.map_map ..)))
  refine le_of_le_of_eq (Law.E_mono _ fun σ => ?_) (E_inv (s := fun z : _ × (Cell R → Ans) => (withA z.1 z.2, fun x => x.2.elim (fun y => (z.1 x.1).1.ans y.1 y.2) (z.1 x.1).2.ans))
    (fun _ => Prod.ext rfl (funext fun | (_, .inl _) | (_, .inr _) => rfl)) _).symm
  have := MarkedBlocks.swap (fun _ _ _ _ => Iff.rfl) (fun s => ind (F s.t.out (s.ms.map (·.2.u % 4)))) T (Q.init _) (top_ok (B := B) Z 0 σ r).1.1
  rw [← show go cT (fun _ => none) = (Ms.step : Ms (Out B.V) → _) from funext₂ fun s a => by simp only [go, ite_self, Option.bind_fun_none, mix_none]] at this
  refine ((Law.E_congr _ fun ω => congrArg ind (t 0 σ _ (.inr ⟨one_pos, rfl⟩) _)).trans this.symm).trans_le (Law.E_mono _ fun β => ?_)
  refine le_trans (Law.P_mono _ fun ω x => or_iff_not_imp_left.2 fun c => ⟨not_not.1 c, ?_⟩) (Law.P_or ..)
  have := MarkedBlocks.Sim.run (c := cT) (μ := fun m => (idz R m).map β) (c' := cT) (μ' := (·.put))
    (v := (·.2.u % 4)) (v' := (·.2.u % 4)) (fun _ _ _ (x : _ = _ ∧ _) => ⟨fun _ => if_congr (by rw [cT, cT, x.1]) x.2 rfl, congrArg (· % 4) x.1⟩) (.ofFn ω) (sim01 Z σ r β)
    (ms := []) rfl (.inr ⟨fun p m => or_iff_not_imp_left.2 fun u => ⟨by_contra fun v => u fun _ w => (v w).elim, fun a _ w => by rw [if_pos (show cT p m a from w), mix_mix]⟩, not_not.1 c⟩)
  exact (t 1 _ _ (.inl rfl) _).mpr ((congrArg₂ F this.1 this.2.2).mp x)
end ByteValidator
