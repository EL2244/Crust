import Authority.AuthorityProofs.Ghost
import Authority.AuthorityProofs.JoinInterface
/-! Hop 0-1: the tape key is G on a secret prefix, or a uniform coin. -/
open Classical Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.GhostCalls
open TapeTheorems ByteValidator.Core Function SealLevels CallFormat
variable {α β : Type} {n : ℕ}
inductive Low (n : ℕ) | key (u : Fin n) | n0 (u : Fin n) (x : Wd 16) | n1 (u : Fin n) (x : Wd 16) (y : Wd 80) | n2 (u : Fin n) (x : Wd 16) (y z : Wd 80)
  deriving Fintype
abbrev Nd (n : ℕ) := Low n ⊕ Req n
variable (z : Fin n → Wd 32) (q : Req n)
def D : Str := zf 256 (q.ty ++ (z q.u).1 ++ q.k ++ q.m ++ q.aux ++ le 4 q.g)
theorem D_len : (D z q).length = 256 := by simp [D, zf, q.ty.2, q.k.2, q.m.2, q.aux.2, (z q.u).2]
def x0 : Wd 16 := ⟨(D z q).take 16, by simp [D_len]⟩
def x1 : Wd 80 := ⟨((D z q).drop 16).take 80, by simp [D_len]⟩
def x2 : Wd 80 := ⟨(((D z q).drop 16).drop 80).take 80, by simp [D_len]⟩
def x3 : Wd 80 := ⟨((((D z q).drop 16).drop 80).drop 80).take 80, by simp [D_len]⟩
theorem req_inj {q q' : Req n} (hu : q.u = q'.u) (a : x0 z q = x0 z q') (b : x1 z q = x1 z q') (c : x2 z q = x2 z q') (d : x3 z q = x3 z q') : q = q' := by
  have k : ∀ q, D z q = (x0 z q).1 ++ ((x1 z q).1 ++ ((x2 z q).1 ++ (x3 z q).1)) := fun q => by
    simp only [x0, x1, x2, x3]
    rw [List.take_of_length_le (l := List.drop 80 (List.drop 80 _)) (by simp [D_len]), List.take_append_drop, List.take_append_drop, List.take_append_drop]
  have e : D z q = D z q' := by rw [k, k, a, b, c, d]
  obtain ⟨u, g, ty, k, m, aux⟩ := q
  obtain ⟨u', g', ty', k', m', aux'⟩ := q'
  obtain ⟨e, e5⟩ := List.append_inj' (List.append_inj e (by simp [ty.2, k.2, m.2, aux.2, ty'.2, k'.2, m'.2, aux'.2, (z _).2])).1 (by simp)
  obtain ⟨e, e4⟩ := List.append_inj' e (aux.2.trans aux'.2.symm)
  obtain ⟨e, e3⟩ := List.append_inj' e (m.2.trans m'.2.symm)
  obtain ⟨e, e2⟩ := List.append_inj' e (k.2.trans k'.2.symm)
  exact (Req.mk.injEq ..).mpr ⟨hu, Fin.ext (ExecLedger.le_inj (g.2.trans (by norm_num)) (g'.2.trans (by norm_num)) e5),
    Subtype.ext (List.append_inj e (ty.2.trans ty'.2.symm)).1, Subtype.ext e2, Subtype.ext e3, Subtype.ext e4⟩
abbrev cv (a : Ans) : Str := (a 0).1.take 40
def p0 (a : Ans) (x : Wd 16) : Pt := gpt 1 1 48 0 (role "tk") (lab a ++ x.1)
def pt (γ : Nd n → Option Ans) : Nd n → Option Pt
  | .inl (.key _) => none
  | .inl (.n0 u x) => (γ (.inl (.key u))).map (p0 · x)
  | .inl (.n1 u x y) => (γ (.inl (.n0 u x))).map fun a => gpt 1 0 0 1 (cv a) y
  | .inl (.n2 u x y w) => (γ (.inl (.n1 u x y))).map fun a => gpt 1 0 0 2 (cv a) w
  | .inr q => (γ (.inl (.n2 q.u (x0 z q) (x1 z q) (x2 z q)))).map fun a => gpt 1 2 0 0 (cv a) (x3 z q)
theorem pt_mono (γ γ' ν p) (h : Sub γ γ') (e : pt z γ ν = some p) : pt z γ' ν = some p := by
  rcases ν with (_ | _ | _ | _) | _
  · cases e
  all_goals obtain ⟨a, u, rfl⟩ := Option.map_eq_some_iff.1 e; exact congrArg (Option.map _) (h _ _ u)
/-- A secret label is met. -/
def Bad (g : Log) (γ : Nd n → Option Ans) : Prop := ∃ i a, γ (.inl i) = some a ∧
  ((∃ p y, g p = some y ∧ lab a ∈ [(p.drop 48).take 32, (p.drop 8).take 32, lab y]) ∨ ∃ j ≠ i, ∃ b, γ (.inl j) = some b ∧ lab b = lab a)
/-- Neither a first call of the role tk nor a later call whose link is no digest of g. -/
def Own (g : Log) (p : Pt) : Prop := ¬ (p[0]! < 32 ∧ p[1]! % 2 = 1 ∧ (p.drop 20).take 5 = ascii "tk   ") ∧
  (p[0]! < 32 → p[1]! % 2 = 0 → ∃ q a, g q = some a ∧ (p.drop 8).take 32 = lab a)
theorem rl : (role "tk").length = 40 := by decide
theorem at8 (f r j a d) : ((gpt 1 f r j (cv a) d).drop 8).take 32 = lab a := by
  rw [gpt_8, List.take_append_of_le_length (by rw [cv_len]; omega), List.take_take]; rfl
theorem at48 (a x) : ((p0 a x).drop 48).take 32 = lab a := by
  rw [p0, gpt_48 _ _ _ _ rl, zf, List.append_assoc, List.take_left' (lab_len a)]
theorem good {s : S2 (Nd n) α} (h : ¬ Bad s.g s.γ) : Ok (pt z) s ∧ ∀ ν p, pt z s.γ ν = some p → ¬ Own s.g p := by
  have one : ∀ {i j a b}, s.γ (.inl i) = some a → s.γ (.inl j) = some b → lab b = lab a → j = i := fun x y e => by_contra fun m => h ⟨_, _, x, .inr ⟨_, m, _, y, e⟩⟩
  have t : ∀ {f j f' j' a b} {d d' : Wd 80}, gpt 1 f 0 j (cv a) d = gpt 1 f' 0 j' (cv b) d' → lab a = lab b ∧ d = d' := fun {_ _ _ _ _ _ d d'} e =>
    ⟨(at8 ..).symm.trans ((congrArg (fun s => (s.drop 8).take 32) e).trans (at8 ..)), Subtype.ext (by
      have := congrArg (List.drop 48) e; rwa [gpt_48 _ _ _ _ (cv_len _), gpt_48 _ _ _ _ (cv_len _), zf_self d.2, zf_self d'.2] at this)⟩
  refine ⟨fun ν p e => ⟨Option.eq_none_iff_forall_ne_some.2 fun y u => h ?_, fun ν' e' => ?_⟩, fun ν p e o => ?_⟩
  · rcases ν with (_ | _ | _ | _) | _
    · cases e
    all_goals obtain ⟨a, v, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨_, a, v, .inl ⟨_, y, u, by simp [at8, at48]⟩⟩
  · rcases ν with (_ | ⟨u, x⟩ | _ | _) | _ <;> rcases ν' with (_ | ⟨u', x'⟩ | _ | _) | _ <;> try (first | (cases e; done) | (cases e'; done))
    all_goals
      obtain ⟨a, v, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨b, w, f⟩ := Option.map_eq_some_iff.1 e'
    · have := congrArg (List.drop 48) f
      rw [p0, p0, gpt_48 _ _ _ _ rl, gpt_48 _ _ _ _ rl] at this
      obtain ⟨c, d⟩ := List.append_inj (List.append_inj this (by simp [lab_len, x.2, x'.2])).1 (by simp [lab_len])
      cases one v w c; rw [Subtype.ext d]
    any_goals (refine absurd (List.cons.inj (List.cons.inj f).2).1 ?_; decide)
    any_goals (have := one v w (t f).1; cases this)
    · rw [(t f).2]
    · rw [(t f).2]
    · obtain ⟨c0, c1, c2, c3⟩ := Low.n2.inj (one v w (t f).1)
      rw [req_inj z c0 c1 c2 c3 (t f).2]
  · rcases ν with (_ | ⟨u, x⟩ | _ | _) | _
    · cases e
    all_goals obtain ⟨a, v, rfl⟩ := Option.map_eq_some_iff.1 e
    · refine o.1 ⟨show (1 : Byte) < 32 by decide, rfl, ?_⟩
      rw [← List.drop_drop (i := 12) (j := 8), p0, gpt_8, List.drop_append_of_le_length (by decide), List.take_append_of_le_length (by decide)]
      decide
    all_goals obtain ⟨p, y, c, d⟩ := o.2 (show (1 : Byte) < 32 by decide) rfl; exact h ⟨_, a, v, .inl ⟨p, y, c, by simp [← d, at8]⟩⟩
def g0 (Φ : Nd n → Ans) : Nd n → Option Ans
  | .inl (.key u) => some (Φ (.inl (.key u)))
  | _ => none
/-- t is the tree a with its tk calls as ghosts, and b is t blind. -/
structure Fam (t : (Nd n → Ans) → Q2 (Nd n) α) (a b : (Nd n → Ans) → Q α) : Prop where
  wf : ∀ Φ γ, Sub (g0 Φ) γ → Wf (pt z) (t Φ) γ
  f0 : ∀ Φ, (t Φ).flat = a Φ
  f1 : ∀ Φ, ((t Φ).blind Φ).flat = b Φ
  bl : ∀ Φ Φ', (∀ q, Φ (.inr q) = Φ' (.inr q)) → (t Φ).blind Φ = (t Φ').blind Φ'
  ky : ∀ Φ Φ', (∀ u, Φ (.inl (.key u)) = Φ' (.inl (.key u))) → t Φ = t Φ'
def Twin (a b : (Nd n → Ans) → Q α) : Prop := ∃ t, Fam z t a b
variable {z}
theorem Twin.done (o : α) : Twin z (fun _ => .done o) fun _ => .done o := ⟨fun _ => .done o, fun _ _ _ => trivial, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem Twin.bind (s : Q β) {a b : β → (Nd n → Ans) → Q α} (h : ∀ x, Twin z (a x) (b x)) : Twin z (fun Φ => s.bind (a · Φ)) fun Φ => s.bind (b · Φ) := by
  choose t h using h
  exact ⟨fun Φ => into s (t · Φ), fun Φ γ u => wf_into _ (fun x => (h x).wf Φ γ u) _, fun Φ => by simp only [flat_into, fun x => (h x).f0 Φ],
    fun Φ => by simp only [blind_into, flat_into, fun x => (h x).f1 Φ], fun Φ Φ' u => by simp only [blind_into, fun x => (h x).bl Φ Φ' u],
    fun Φ Φ' u => by simp only [fun x => (h x).ky Φ Φ' u]⟩
theorem Twin.pre {w w' : (Nd n → Ans) → Str} {a b : Str → (Nd n → Ans) → Q α} (h : ∀ x, Twin z (a x) (b x)) :
    Twin z (fun Φ => pre 0 (lab (Φ (.inl (.key q.u))) ++ D z q) (w Φ) (a · Φ)) fun Φ => pre 1 (w' Φ) (lab (Φ (.inr q))) (b · Φ) := by
  choose t h using h
  refine ⟨fun Φ => .gh (.inl (.n0 q.u (x0 z q))) (p0 (Φ (.inl (.key q.u))) (x0 z q)) fun a => .gh (.inl (.n1 q.u (x0 z q) (x1 z q))) (gpt 1 0 0 1 (cv a) (x1 z q)) fun a =>
    .gh (.inl (.n2 q.u (x0 z q) (x1 z q) (x2 z q))) (gpt 1 0 0 2 (cv a) (x2 z q)) fun a => .gh (.inr q) (gpt 1 2 0 0 (cv a) (x3 z q)) fun a => t (lab a) Φ,
    fun Φ γ u => ⟨congrArg (Option.map _) (u (.inl (.key q.u)) _ rfl), fun _ _ a x => ⟨congrArg (Option.map _) x, fun _ _ b x => ⟨congrArg (Option.map _) x,
      fun _ _ c x => ⟨congrArg (Option.map _) x, fun _ _ d _ => (h _).wf Φ _ fun _ _ v => d _ _ (c _ _ (b _ _ (a _ _ (u _ _ v))))⟩⟩⟩⟩, fun Φ => ?_,
    fun Φ => by simp only [Q2.blind, Q2.flat, fun x => (h x).f1 Φ]; rfl, fun Φ Φ' u => by simp only [Q2.blind, u, fun x => (h x).bl Φ Φ' u],
    fun Φ Φ' u => by simp only [u, fun x => (h x).ky Φ Φ' u]⟩
  have o : ∀ a : Ans, a.out 32 0 = lab a := fun a => congrArg (List.take 32) (List.append_nil _)
  simp only [ByteValidator.pre, if_true, callQ, List.length_append, lab_len, D_len, Q2.flat, fun x => (h x).f0 Φ, o,
    List.take_append, List.drop_append, List.take_of_length_le (show _ ≤ 32 + 256 - 80 * ((32 + 256 - 1) / 80) from (lab_len _).trans_le (by decide)),
    List.drop_of_length_le (show _ ≤ 32 + 256 - 80 * ((32 + 256 - 1) / 80) from (lab_len _).trans_le (by decide))]
  rfl
theorem Twin.play {P P' : (Nd n → Ans) → Req n → (List Str → Q α) → Q α} {a b : β → (Nd n → Ans) → Q α} (h : ∀ x, Twin z (a x) (b x))
    (u : ∀ q (a b : List Str → (Nd n → Ans) → Q α), (∀ x, Twin z (a x) (b x)) → Twin z (fun Φ => P Φ q (a · Φ)) fun Φ => P' Φ q (b · Φ)) :
    ∀ B : Pg n β, Twin z (fun Φ => B.play (P Φ) (a · Φ)) fun Φ => B.play (P' Φ) (b · Φ)
  | .out o => h o
  | .ask p k => .bind (.ask p none .done) fun y => play h u (k y)
  | .press q k => u q _ _ fun y => play h u (k y)
variable {t : (Nd n → Ans) → Q2 (Nd n) α} {a b : (Nd n → Ans) → Q α} (Φ : Nd n → Ans)
def s0 (t : (Nd n → Ans) → Q2 (Nd n) α) : S2 (Nd n) α := ⟨.ask [] none fun _ => t Φ, fun _ => none, [], g0 Φ⟩
theorem g0_map (Ψ) (ν) : g0 Φ ν = (g0 Ψ ν).map fun _ => Φ ν := by rcases ν with (_ | _ | _ | _) | _ <;> rfl
theorem bad_le (F : Fam z t a b) (l : List Ans) : (U (Nd n → Ans)).P (fun Φ => let s := l.foldl (eag Φ) (s0 Φ t); Bad s.g s.γ) ≤
    20 * (l.length + n + 1) ^ 2 / 2 ^ 256 := by
  rw [Law.P, ← E_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm, E_pair, Law.E_comm]
  refine Law.E_le _ fun Ψ => ?_
  let v : S2 (Nd n) _ := ⟨(s0 (Sum.elim default Ψ) t).t.blind (Sum.elim default Ψ), fun _ => none, [], g0 default⟩
  obtain ⟨A, L, a, b, c, d⟩ := few l v
  let g := (l.foldl S2.step v).g
  refine le_trans (Law.P_mono _ fun Θ h => ?_) ((guess (L.toLeft ∪ univ.image Low.key)
    (A.biUnion fun p => {(p.drop 48).take 32, (p.drop 8).take 32, lab ((g p).getD default)})).trans ?_)
  · obtain ⟨i, y, e, h⟩ := h
    obtain ⟨-, r1, r2⟩ := blind_run (Sum.elim Θ Ψ) l (s0 (Sum.elim Θ Ψ) t) (g0 default) (g0_map _ _) (.inr ⟨_, rfl⟩)
    erw [show S2.mk _ _ _ _ = v from congrArg (S2.mk · _ _ _) (congrArg (Q2.ask [] none) (funext fun _ => F.bl (Sum.elim Θ Ψ) (Sum.elim default Ψ) fun _ => rfl))] at r1 r2
    have k : ∀ {i y}, (l.foldl (eag (Sum.elim Θ Ψ)) (s0 (Sum.elim Θ Ψ) t)).γ (.inl i) = some y → Θ i = y ∧ i ∈ L.toLeft ∪ univ.image Low.key := fun {i y} e => by
      obtain ⟨w, x, rfl⟩ := Option.map_eq_some_iff.1 ((r2 _).symm.trans e)
      refine ⟨rfl, mem_union.2 (or_iff_not_imp_left.2 fun m => ?_)⟩
      rw [d _ (mt mem_toLeft.2 m)] at x
      cases i <;> first | exact mem_image_of_mem _ (mem_univ _) | cases x
    obtain ⟨rfl, m⟩ := k e
    refine ⟨i, m, mem_union.2 (h.imp (fun ⟨p, w, x, u⟩ => mem_biUnion.2 ⟨p, by_contra fun o => ?_, ?_⟩) fun ⟨j, o, w, x, u⟩ =>
      mem_image.2 ⟨j, mem_erase.2 ⟨o, (k x).2⟩, (k x).1 ▸ u⟩)⟩
    · exact nomatch (c p o).symm.trans ((congrFun r1 p).trans x)
    · rw [show g p = some w from (congrFun r1 p).trans x]; simpa using u
  · have x : (#(L.toLeft ∪ univ.image Low.key) : ℝ) ≤ l.length + n := by
      exact_mod_cast (card_union_le _ _).trans (add_le_add (card_toLeft_le.trans b) (card_image_le.trans_eq (card_fin n)))
    have y : (#(A.biUnion fun p => {(p.drop 48).take 32, (p.drop 8).take 32, lab ((g p).getD default)}) : ℝ) ≤ l.length * 3 := by
      exact_mod_cast (card_biUnion_le_card_mul _ _ 3 fun _ _ => card_le_three).trans (Nat.mul_le_mul_right _ a)
    rw [← mul_div_assoc]
    gcongr ?_ / _
    refine (mul_le_mul x (add_le_add y x) (by positivity) (by positivity)).trans ?_
    nlinarith [(Nat.cast_nonneg l.length : (0 : ℝ) ≤ _), (Nat.cast_nonneg n : (0 : ℝ) ≤ _)]
theorem merge (F : Fam z t a b) (T) (f : S2 (Nd n) _ → ℝ) : ((U (Nd n → Ans)).E fun Ψ => (U (Tape T)).E fun ω => f ((List.ofFn ω).foldl S2.step (s0 Ψ t))) =
    (U (Nd n → Ans)).E fun Φ => (U (Tape T)).E fun ω => f ((List.ofFn ω).foldl (eag Φ) (s0 Φ t)) := by
  let m := fun (Φ Ψ : Nd n → Ans) ν => (g0 Ψ ν).getD (Φ ν)
  rw [E_inv (s := fun x : (Nd n → Ans) × (Nd n → Ans) => (m x.1 x.2, m x.2 x.1)) (fun x => Prod.ext (funext (by rintro ((_ | _ | _ | _) | _) <;> rfl))
    (funext (by rintro ((_ | _ | _ | _) | _) <;> rfl))) fun Φ => (U (Tape T)).E fun ω => f ((List.ofFn ω).foldl (eag Φ) (s0 Φ t)), Law.E_comm (U _) (U (Nd n → Ans))]
  refine Law.E_congr _ fun Ψ => (lazyState f T _).trans (Law.E_congr _ fun Φ => Law.E_congr _ fun ω => congrArg f ?_)
  rw [show s0 (m Φ Ψ) t = s0 Ψ t from congrArg₂ (S2.mk · _ _ ·) (congrArg (Q2.ask [] none) (funext fun _ => F.ky (m Φ Ψ) Ψ fun _ => rfl))
    (funext (by rintro ((_ | _ | _ | _) | _) <;> rfl))]
  exact eag_loc _ _ fun ν e => (congrArg (·.getD (Φ ν)) e).symm
/-- An event that reads the log at own points only. -/
theorem Twin.hop (F : Twin z a b) (T) {E : Option α → Log → List (Pt × Mark) → Prop} (h : ∀ o g g' ms, (∀ p, Own g p → g p = g' p) → E o g' ms → E o g ms) :
    let f := fun t => (U (Tape T)).P fun ω => let s := (List.ofFn ω).foldl Ms.raw (Q.ask [] none fun _ => t).init; E s.t.out s.g s.ms
    ((U (Nd n → Ans)).E fun Φ => f (a Φ)) ≤ ((U (Nd n → Ans)).E fun Φ => f (b Φ)) + 20 * (T + n + 1) ^ 2 / 2 ^ 256 := by
  obtain ⟨t, F⟩ := F
  refine (Law.E_mono _ fun Ψ => Law.E_mono _ fun ω => ?_).trans ((merge F T fun s => ind (E s.t.flat.out s.g s.ms) + ind (Bad s.g s.γ)).trans_le ?_)
  · refine (ind_mono fun x => or_iff_not_imp_right.2 fun b => ?_).trans (ind_or _ _)
    obtain ⟨o1, o2⟩ := good z b
    obtain ⟨⟨t1, t2⟩, -, -, t3⟩ := Tied.run (pt_mono z) (s := s0 Ψ t) (m := (Q.ask [] none fun _ => a Ψ).init) ⟨⟨F.f0 Ψ ▸ rfl, rfl⟩,
      fun _ => F.wf Ψ _ fun _ _ => id, by rintro ((_ | _ | _ | _) | _) _ u _ <;> first | rfl | exact absurd rfl u,
      fun p y => ⟨nofun, by rintro (⟨⟨⟩⟩ | ⟨(_ | _ | _ | _) | _, u, v⟩) <;> first | (cases v; done) | cases u⟩⟩ _ o1
    exact h _ _ _ _ (fun p w => (Option.ext fun y => (t3 p y).trans (or_iff_left fun ⟨ν, u, _⟩ => o2 ν p u w)).symm) (t1 ▸ t2 ▸ x)
  · simp only [Law.E_add]
    refine add_le_add (Law.E_mono _ fun Φ => Law.P_mono _ fun ω x => ?_) ((Law.E_comm ..).trans_le (Law.E_le _ fun ω => (bad_le F _).trans_eq (by rw [List.length_ofFn])))
    rw [← F.f1, show List.foldl Ms.raw (Q.ask [] none fun _ => ((t Φ).blind Φ).flat).init _ = _ from (blind_run Φ (.ofFn ω) (s0 Φ t) (g0 Φ) (g0_map _ _) (.inr ⟨_, rfl⟩)).1]
    generalize List.foldl _ _ _ = s at x
    rcases s with ⟨_ | _ | _, _, _, _⟩ <;> exact x
theorem three_bnd (q : Req n) (a b c d t p u) (e : List Str → Q α) : three q a b c d t p u e = (three q a b c d t p u .done).bind e := by
  simp only [three, callQ, chain_bnd, Q.bind]
theorem press01 {V m hm z tn Y L L'} {q : Req n} {e : List Str → Q α} (h : m < 2) : press V m hm z tn Y L q e =
    pre m (tn ++ zf 256 (q.ty ++ z ++ q.k ++ q.m ++ q.aux ++ le 4 q.g)) L.tk fun tk => (three q (region tk 32 8192) L.key' (lk hm q.k Y)
      (dat V 0 z (lk hm q.k Y) tk L' q) (fun _ => q.u) (fun _ => none) rdc .done).bind e := by
  simp only [press_eq, ← three_bnd, dat, h, show m < 3 by omega, show m < 4 by omega, show m < 5 by omega, if_true, true_or, Nat.ofNat_pos]
end ByteValidator.GhostCalls
namespace ByteValidator
open GhostCalls TapeTheorems ByteValidator.Core
attribute [local irreducible] press pre three dat
theorem hop01_of (W : Warden) (hW : ∀ g g' : Log, (∀ p, Own g p → g p = g' p) → ∀ c fl r bs, W.run c fl r g bs = W.run c fl r g' bs) : Hop01 W := fun n X => by
  rw [World.thf, World.thf, X.pr_eq, X.pr_eq, ← Law.E_const (U Coin) (_ / _), ← Law.E_add]
  refine Law.E_mono _ fun r => ?_
  rw [relabel (ι := fun u => (.inl (.key u) : Nd n)) (fun _ _ e => Low.key.inj (Sum.inl.inj e)) (·.2.1) (fun b w => (b.1, w, b.2.2)) (fun _ _ => rfl) fun _ _ => rfl,
    ← Law.E_const (U (World.Keys n)) (_ / _), ← Law.E_add]
  refine Law.E_mono _ fun k => ?_
  rw [Law.E_comm, relabel (ι := (.inr : _ → Nd n)) Sum.inr_injective Luck.tk (fun b w => {b with tk := w}) (fun _ _ => rfl) (fun _ _ => rfl) fun σ =>
    (U (Tape X.T)).P fun ω => (X.play 1 r k σ).Thf ((X.play 1 r k σ).eff ω), ← Law.E_const (U (Req n → Luck)) (_ / _), ← Law.E_add]
  refine Law.E_mono _ fun σ => ?_
  have u := fun h q (a b : List Str → (Nd n → Ans) → Q (Out W.1)) (x : ∀ y, Twin (fun u => (k u).1) (a y) (b y)) => show Twin (fun u => (k u).1)
      (fun Ψ => World.dv 0 W (fun u => ((k u).1, SealLevels.labW (Ψ (.inl (.key u))), (k u).2.2)) σ h q (a · Ψ))
      fun Φ => World.dv 1 W k (fun q => {σ q with tk := SealLevels.labW (Φ (.inr q))}) h q (b · Φ) by
    simp only [World.dv, World.Yn, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true, press01 (L' := σ q) two_pos, press01 (L' := σ q) one_lt_two]
    exact .pre q fun _ => .bind _ x
  have := (Twin.bind (X.Z.play (·.u.elim0) .done) fun z => Twin.play (fun y => Twin.play (fun o => Twin.done ⟨y.1, y.2.1, o.1, o.2⟩) (u z.1) (y.2.2 r)) (u z.1)
    (z.2 (World.Yn 0 k))).hop X.T (E := fun o g ms => Play.ThfS r (World.Yn 0 k) o g (List.map (fun z : Pt × Mark => (z.2.u, z.2.m)) ms))
    fun _ _ _ _ e ⟨x, R, y, v⟩ => ⟨x, R, ⟨y.1, (hW _ _ e ..).trans y.2⟩, v⟩
  simp only [Play.thf_iff, Play.fin, World.play, World.all_eq]
  exact this.trans (add_le_add_right (by gcongr; norm_num) _)
end ByteValidator
#print axioms ByteValidator.hop01_of
