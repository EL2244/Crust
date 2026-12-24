import Validator.Statement
/-! What the claim gives when net and files are fixed first. -/
open Finset Classical
namespace ByteValidator
noncomputable section
variable {W : Warden} {U : ℕ}
theorem mean_le {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem ind_le {p q : Prop} (h : p → q) : (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases a : p <;> by_cases b : q <;> simp_all
theorem pr_le (X : World W U) (n) {E E' : Play W.1 U → Tape X.T → Prop} (h : ∀ P ω, E P ω → E' P ω) : X.pr n E ≤ X.pr n E' :=
  mean_le fun ⟨⟨_, _, _⟩, _, _⟩ => ind_le (h _ _)
/-- No mean is over an empty space. -/
theorem pr_one (X : World W U) (n) : X.pr n (fun _ _ => True) = 1 := by
  have w : ∀ n, Nonempty (Wd n) := fun n => ⟨⟨zero n, List.length_replicate⟩⟩
  have : Nonempty Luck := ⟨⟨(w _).some, (w _).some, (w _).some, (w _).some, fun _ => (w _).some, fun _ => (w _).some, fun _ _ => (w _).some⟩⟩
  simp only [World.pr, World.avg, mean, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
/-- A World on fixed net and files: a program that reads V's coins and the words. -/
def fixedW (c : Cfg) (fl : W.Files) (B : Coin → (Fin U → Str) → Pg U (List Str × Claims)) (T N : ℕ) : World W U :=
  ⟨.out ⟨W.hm fl, fun Y => .out (c, ⟨fl, rfl⟩, fun r => B r Y)⟩, T, N⟩
/-- Its mean is avg, term for term. -/
theorem avg_fixed (c : Cfg) (fl : W.Files) (B : Coin → (Fin U → Str) → Pg U (List Str × Claims)) (T N n : ℕ) (f) :
    (fixedW c fl B T N).avg n f = mean fun x : (Coin × (Fin U → Wd 32 × Wd 32 × Wd 47) × (Req U → Luck)) × Tape T × (Fin N → Tape T) =>
    let (r, k, σ) := x.1; let Y := fun u => if n < 6 then vk (k u).1 else (k u).2.2.1 ++ [0]
    let P : Play W.1 U := ⟨r, Y, .ask [] none fun _ => (B r Y).play (fun q =>
      press (W.dev (W.hm fl)) n (W.hm fl) (k q.u).1 (k q.u).2.1 (Y q.u) (σ q) q) fun o => .done ⟨c, fl, o.1, o.2⟩⟩; f P (P.eff x.2.1) x.2.2 := rfl
def Play.Sup {V U T} (P : Play V U) (ω : Tape T) : Prop := P.Lost ω fun c N ch => ch.Sup c N.notes ∨ ch.Dbl c N.notes
def Play.Dev {V U T} (P : Play V U) (ω : Tape T) : Prop := P.Lost ω fun c N ch => N.Dev c ch
theorem sup_le (X : World W U) : X.pr 0 Play.Sup ≤ X.pr 0 Play.Broken :=
  pr_le X 0 fun _ _ ⟨o, R, e, h⟩ => ⟨o, R, e, fun ch m => ⟨(h ch m).1, (h ch m).2.imp_right .inl⟩⟩
theorem dev_le (X : World W U) : X.pr 0 Play.Dev ≤ X.pr 0 Play.Broken :=
  pr_le X 0 fun _ _ ⟨o, R, e, h⟩ => ⟨o, R, e, fun ch m => ⟨(h ch m).1, .inr (.inr (h ch m).2)⟩⟩
/-- Always on one branch: short reports, the count of approvals, coins covered by subsidy. -/
theorem fixed_always (h : Joined W) (c fl r g bs) (R) (e : W.run c fl r g bs = some R) (one : c.brs = []) :
    (R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41 ∧ R.apps.length ≤ 2 ^ 44) ∧ ∃ ch ∈ parse c bs, ∃ u ∈ ch.purse,
    u + ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ) ≤ c.b0.sub * bs.length := by
  obtain ⟨a, ch, p, ⟨u, m, l⟩, -⟩ := h.2.2.2.1 c fl r g bs R e
  refine ⟨a, ch, p, u, m, l.trans_eq ?_⟩
  simp [Cfg.br, one, mul_comm]
theorem St.ext' {a b : St} (h : ∀ n < 1600, a.bit n = b.bit n) : a = b := Vector.ext fun i l => ubit_ext fun j m => by
  have := h (64 * i + j) (by omega)
  rwa [St.bit, St.bit, show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega, getElem!_pos a i l, getElem!_pos b i l] at this
/-- A seal's columns name at most 2^21 states. -/
theorem fixed_few (h : Joined W) (z : Seal) (C) : {a | z.Holds W.1 C a}.encard ≤ 2 ^ 21 := by
  have : ∀ a : {a | z.Holds W.1 C a}, ∃ x : Fin (2 ^ 17) × Fin 16, ∀ φ, Table W.1 z.trees C φ → ∀ t ∈ z.trees.head?, ∀ n < 1600,
      let k := 2 ^ t.lm * t.H; let hp := k / 2 ^ z.g; let m := 200 * (x.1.1 / hp) + n / 8
      a.1.bit n = (φ (k * (m / 2 ^ z.g) + (2 ^ z.g * (x.1.1 % hp) + m % 2 ^ z.g))).testBit (8 * x.2.1 + n % 8) :=
    fun ⟨a, _, φ, hφ, t, ht, i, hi, u, hu, e⟩ => ⟨(⟨i, hi⟩, ⟨u, hu⟩), fun ψ hψ s hs => by
      cases h.2.1.1 _ _ hφ hψ; cases Option.mem_unique ht hs; exact e⟩
  choose f hf using this
  have inj : Function.Injective f := fun a b e => Subtype.ext (St.ext' fun n l => by
    obtain ⟨_, φ, hφ, t, ht, -⟩ := a.2
    have x := hf a φ hφ t ht n l; have y := hf b φ hφ t ht n l
    rw [e] at x; exact x.trans y.symm)
  refine (ENat.card_le_card_of_injective inj).trans_eq ?_
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- The clauses of Bounds on fixed net and files: supply, names, plans, theft; no matrix is tried (M = 0), so no term for the link. -/
theorem fixed_bounds (h : Joined W) (c fl) (B : Coin → (Fin U → Str) → Pg U (List Str × Claims)) (T N : ℕ) (p : 0 < N) :
    let X : World W U := fixedW c fl B T N
    (X.reruns 0 false ≤ T / 4 ∧ ∀ E ∈ [Play.Sup, Play.Dev],
      X.pr 0 E ≤ T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + T / (4 * N) + X.short 0 + X.wide 0 false ∧
      (T ^ 10 ≤ 2 ^ 1202 → X.Priced 0 false → X.pr 0 E ≤ 1 / 2)) ∧ X.reruns 6 true ≤ 1025 * T ∧
    X.thf 0 ≤ X.gaps + T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * T / N + X.short 6 + X.wide 6 true ∧
    (T ^ 10 ≤ 2 ^ 1142 → U ≤ 2 ^ 100 → X.Priced 6 true → X.thf 0 ≤ 1 / 2 + X.gaps) := by
  intro X
  obtain ⟨⟨a, b, d⟩, e, f⟩ := h.2.2.2.2.2.2.2.1 U X p
  obtain ⟨f, g⟩ := f 0 trivial
  have le : ∀ E ∈ [Play.Sup, Play.Dev], X.pr 0 E ≤ X.pr 0 Play.Broken := by
    intro E m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl; exacts [sup_le X, dev_le X]
  simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero] at f g
  refine ⟨⟨a, fun E m => ⟨(le E m).trans b, fun t q => (le E m).trans (d (by exact_mod_cast t) q)⟩⟩, e, ?_, fun t u q => ?_⟩
  · have : (X.T : ℝ) = T := rfl
    have : (X.N : ℝ) = N := rfl
    simp only [*] at f; linarith
  · have := g (by exact_mod_cast t) u q; linarith
/-- But an accepted run on fixed files heard the 144 bytes of the matrix hm from G. -/
theorem fixed_needs (h : Joined W) {T} (P : Play W.1 U) (ω : Tape T) (o R) (e : P.Ends ω o R) :
    ∃ a ∈ P.G ω T (gpt 3 3 32 0 (role "hm") (zf 32 o.c.pid)), W.hm o.files = a.out 144 0 :=
  h.2.2.2.2.2.2.1.2 _ _ _ _ _ (by rw [e.2]; simp)
/-- The tape of a function Φ logs Φ's values. -/
theorem on_G {V T} (P : Play V U) (Φ : Wd 128 → Wd 64) (p : Pt) : ∀ n, ∀ a ∈ P.G (P.on Φ : Tape T) n p, a 0 = Φ ⟨(p ++ zero 128).take 128, by simp [zero]⟩ := by
  let A : Pt → Ans := fun p j => Φ ⟨(call p j ++ zero 128).take 128, by simp [zero]⟩
  let F := fun l => l ++ [A (P.next l).1]
  have t : ∀ n ≤ T, (List.ofFn (P.on Φ : Tape T)).take n = F^[n] [] := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro l; rw [List.take_add_one, ih (by omega), Function.iterate_succ_apply', List.getElem?_ofFn, dif_pos (by omega)]; rfl
  intro n; induction n with
  | zero => simp [Play.G]
  | succ n ih =>
    intro a m; rw [Play.G, Option.mem_def, Option.or_eq_some_iff] at m
    rcases m with m | ⟨-, m⟩; · exact ih a m
    split at m; swap; · cases m
    rename_i e; rw [List.getElem?_ofFn] at m; split at m; swap; · cases m
    rw [Play.pt, t n (by omega)] at e
    cases m; show A (P.next (F^[n] [])).1 0 = _; rw [e]; rfl
def Q.Ev {α : Type} (p : α → Prop) : Q α → Prop
  | .done a => p a
  | .ask _ _ k => ∀ a, (k a).Ev p
theorem go_ev {α : Type} {p : α → Prop} {o : α} : ∀ (t : Q α) l g, t.Ev p → t.go l g = .done o → p o
  | .done _, l, _, a, h => by cases l <;> exact Q.done.inj h ▸ a
  | .ask _ _ _, [], _, _, h => nomatch h
  | .ask _ _ k, _ :: l, _, a, h => go_ev (k _) l _ (a _) h
theorem chain_ev {α : Type} {p : α → Prop} {a n} {e : Ans → Q α} (h : ∀ y, (e y).Ev p) : ∀ k i f r c x d, (chainQ a n e k i f r c x d).Ev p
  | 0, _, _, _, _, _, _ => h
  | k + 1, _, _, _, _, _, _ => fun _ => chain_ev h k _ _ _ _ _ _
theorem call_ev {α : Type} {p : α → Prop} {a ro d n} {e : Ans → Q α} (h : ∀ y, (e y).Ev p) : (callQ a ro d n e).Ev p := chain_ev h ..
attribute [local irreducible] callQ H region ByteValidator.tn lk frame two List.range Ans.out in
theorem press_ev {α : Type} {p : α → Prop} {D hm z tn Y L} {q : Req U} {e : List Str → Q α} (h : ∀ y, (e y).Ev p) : (press D 0 hm z tn Y L q e).Ev p := by
  unfold press; dsimp only; rw [if_pos rfl]
  exact call_ev fun _ => call_ev fun _ => call_ev fun _ => call_ev fun _ => h _
theorem play_ev {α β : Type} {p : β → Prop} {D : Req U → (List Str → Q β) → Q β} (d : ∀ q e, (∀ y, (e y).Ev p) → (D q e).Ev p) {e : α → Q β} (h : ∀ x, (e x).Ev p) :
    ∀ B : Pg U α, (B.play D e).Ev p
  | .out x => h x
  | .ask _ k => fun a => play_ev d h (k a)
  | .press q k => d q _ fun y => play_ev d h (k y)
theorem mean_zero {Ω : Type} [Fintype Ω] : mean (fun _ : Ω => (0 : ℝ)) = 0 := by simp [mean]
theorem hitA {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (x : A) (y : B) : mean (fun Φ : A → B => if Φ x = y then (1 : ℝ) else 0) = 1 / Fintype.card B := by
  have : Nonempty B := ⟨y⟩
  have c : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have d : (Fintype.card ({j // j ≠ x} → B) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mean, ← (Equiv.funSplitAt x B).symm.sum_comp, Fintype.card_congr (Equiv.funSplitAt x B), Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Equiv.funSplitAt_symm_apply, dite_true, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_ite_eq', mem_univ, if_true]
  push_cast; field_simp
theorem hitB {A B : Type} [Fintype A] [Fintype B] {i : Fintype (A → B)} (x : A) (y : B) {g : (A → B) → ℝ} (h : ∀ Φ, g Φ ≤ 1) (k : ∀ Φ, Φ x ≠ y → g Φ ≤ 0) :
    @mean _ i g ≤ 1 / Fintype.card B := by
  cases Subsingleton.elim i Pi.instFintype
  refine (mean_le fun Φ => ?_).trans_eq (hitA x y)
  split; exacts [h _, k _ ‹_›]
/-- So on files fixed before G the claim is empty: both losses have chance 2^-512 at most, because V almost never accepts such files. -/
theorem fixed_empty (h : Joined W) (c fl) (B : Coin → (Fin U → Str) → Pg U (List Str × Claims)) (T N : ℕ) (w : ∀ r Y, (B r Y).Calls fun _ => True) :
    ∀ E ∈ [Play.Broken, Play.Thf], (fixedW c fl B T N : World W U).pr 0 E ≤ 1 / 256 ^ 64 := by
  intro E mE
  have en : ∀ P ω, E P ω → ∃ o R, P.Ends ω o R := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mE; rcases mE with rfl | rfl <;> exact fun _ _ ⟨o, R, e, _⟩ => ⟨o, R, e⟩
  rw [h.2.2.2.2.2.1 U (fixedW c fl B T N) (fun Y r => w r Y) _ mE]
  let y : Wd 64 := ⟨(W.hm fl ++ zero 64).take 64, by simp [zero]⟩
  let x : Wd 128 := ⟨(gpt 3 3 32 0 (role "hm") (zf 32 c.pid) ++ zero 128).take 128, by simp [zero]⟩
  refine (hitB x y (fun Φ => ?_) fun Φ e => ?_).trans ?_
  · rw [← pr_one (fixedW c fl B T N) 0]; exact pr_le _ _ fun _ _ _ => trivial
  · rw [World.pr, avg_fixed]
    refine (mean_le (g := fun _ => 0) fun ⟨⟨r, k, σ⟩, ω, τ⟩ => (if_neg fun v => e ?_).le).trans mean_zero.le
    obtain ⟨o, R, en⟩ := en _ _ v
    obtain ⟨a, m, q⟩ := fixed_needs h _ _ o R en
    obtain ⟨e1, e2⟩ : o.c = c ∧ o.files = fl := by
      refine go_ev (p := fun o : Out W.1 => o.c = c ∧ o.files = fl) _ _ _ ?_ en.1
      intro _; refine play_ev (fun _ _ => press_ev) (fun _ => ?_) _; exact ⟨rfl, rfl⟩
    rw [e1] at m; rw [e2] at q
    rw [← on_G _ Φ _ _ a m]; apply Subtype.ext
    have := (a 0).2
    show _ = (W.hm fl ++ zero 64).take 64
    rw [q]
    simp [Ans.out, List.range_succ, List.take_append, this, List.take_of_length_le]
  · rw [show Fintype.card (Wd 64) = 256 ^ 64 from (card_vector 64).trans (by simp)]; norm_num
/-- A game of an adversary Adv that asks points and makes blocks: on fixed files V accepts with chance T/2^512 at most (fixed_game). -/
structure Adv where
  ask : List Ans → Pt
  blocks : List Ans → List Str
def Adv.G (A : Adv) {T} (ω : Tape T) : ℕ → Log
  | 0, _ => none
  | n + 1, p => (A.G ω n p).or (if A.ask ((List.ofFn ω).take n) = p then (List.ofFn ω)[n]? else none)
theorem Adv.src (A : Adv) {T} (ω : Tape T) {p a} : ∀ n, A.G ω n p = some a → ∃ j, ω j = a
  | 0, h => nomatch h
  | n + 1, h => by
    rw [Adv.G, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩; · exact A.src ω n h
    split at h; swap; · cases h
    exact List.mem_ofFn.1 (List.mem_of_getElem? h)
theorem mean_pr {A B C : Type} {_ : Fintype A} [Fintype B] [Finite C] [Nonempty C] (e : A ≃ B × C) (f : B → ℝ) : mean (fun x => f (e x).1) = mean f := by
  have := Fintype.ofFinite C
  have d : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mean, mean, e.sum_comp fun z => f z.1, Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  push_cast; rw [mul_comm (Fintype.card B : ℝ), mul_div_mul_left _ _ d]
theorem mean_sum {A J : Type} {_ : Fintype A} [Fintype J] (f : J → A → ℝ) : mean (fun x => ∑ j, f j x) = ∑ j, mean (f j) := by
  simp only [mean]; rw [sum_comm, sum_div]
theorem fixed_game (h : Joined W) (c fl) (A : Coin → Adv) (T N : ℕ) : Pr (fun x : Coin × Tape T × (Fin N → Tape T) =>
    W.run c fl x.1 ((A x.1).G x.2.1 T) ((A x.1).blocks (.ofFn x.2.1)) ≠ none) ≤ T / 256 ^ 64 := by
  let y : Wd 64 := ⟨(W.hm fl ++ zero 64).take 64, by simp [zero]⟩
  have : Nonempty (Wd 64) := ⟨y⟩
  let f : Ans → ℝ := fun a => if a 0 = y then 1 else 0
  have nn : ∀ a, 0 ≤ f a := fun a => by simp only [f]; split <;> norm_num
  refine (mean_le (g := fun x => ∑ j, f (x.2.1 j)) fun x => ?_).trans ((mean_sum _).trans_le ?_)
  · split; swap; · exact sum_nonneg fun _ _ => nn _
    obtain ⟨a, m, q⟩ := h.2.2.2.2.2.2.1.2 _ _ _ _ _ ‹_›
    obtain ⟨j, rfl⟩ := Adv.src _ _ _ m
    refine le_trans (if_pos (Subtype.ext ?_)).ge (single_le_sum (f := fun j => f (x.2.1 j)) (fun _ _ => nn _) (mem_univ j))
    have := (x.2.1 j 0).2
    show _ = (W.hm fl ++ zero 64).take 64
    rw [q]
    simp [Ans.out, List.range_succ, List.take_append, this, List.take_of_length_le]
  · refine (sum_le_card_nsmul _ _ (1 / 256 ^ 64) fun j _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div])
    refine (mean_pr (Equiv.prodComm _ _) fun z : Tape T × (Fin N → Tape T) => f (z.1 j)).trans_le ?_
    refine (mean_pr (Equiv.refl _) fun ω : Tape T => f (ω j)).trans_le ?_
    refine (mean_pr (Equiv.funSplitAt j Ans) f).trans_le ?_
    refine (hitB (g := f) 0 y (fun a => by show ite _ _ _ ≤ _; split <;> norm_num) fun a e => (if_neg e).le).trans ?_
    rw [show Fintype.card (Wd 64) = 256 ^ 64 from (card_vector 64).trans (by simp)]; norm_num
/-- Files made by a set-up program S (calls of G only), then fixedW: an instance of World. -/
def setZ (B : Cfg → W.Files → Coin → (Fin U → Str) → Pg U (List Str × Claims)) : Pg 0 (Cfg × W.Files) →
    Pg 0 (Σ h : Str, (Fin U → Str) → Pg U (Cfg × {f // W.hm f = h} × (Coin → Pg U (List Str × Claims))))
  | .out (c, fl) => .out ⟨W.hm fl, fun Y => .out (c, ⟨fl, rfl⟩, fun r => B c fl r Y)⟩
  | .ask p k => .ask p fun a => setZ B (k a)
  | .press q _ => q.u.elim0
theorem setZ_tries (B : Cfg → W.Files → Coin → (Fin U → Str) → Pg U (List Str × Claims)) : ∀ (S : Pg 0 (Cfg × W.Files)) M, S.Tries M → (setZ B S).Tries M
  | .out (_, _), _, _ => trivial
  | .ask _ k, _, ⟨M', l, t⟩ => ⟨M', l, fun a => setZ_tries B (k a) M' (t a)⟩
  | .press q _, _, _ => q.u.elim0
theorem set_bounds (h : Joined W) (B) (S : Pg 0 (Cfg × W.Files)) (one : S.Tries 1) (T N : ℕ) (p : 0 < N) : let X : World W U := ⟨setZ B S, T, N⟩
    X.pr 0 Play.Sup ≤ T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + T / (4 * N) + X.short 0 + X.wide 0 false ∧
    X.thf 0 ≤ X.gaps + U / 2 ^ 119 + T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * T / N + X.short 6 + X.wide 6 true := by
  intro X
  obtain ⟨⟨-, b, -⟩, -, f⟩ := h.2.2.2.2.2.2.2.1 U X p
  have f := (f 1 (setZ_tries B S 1 one)).1
  refine ⟨(sup_le X).trans b, ?_⟩
  have : (X.T : ℝ) = T := rfl
  have : (X.N : ℝ) = N := rfl
  simp only [*, Nat.cast_one, one_mul] at f; linarith
end
end ByteValidator
#print axioms ByteValidator.fixed_always
#print axioms ByteValidator.fixed_few
#print axioms ByteValidator.fixed_bounds
#print axioms ByteValidator.avg_fixed
#print axioms ByteValidator.fixed_needs
#print axioms ByteValidator.set_bounds
#print axioms ByteValidator.pr_one
#print axioms ByteValidator.fixed_empty
#print axioms ByteValidator.fixed_game
