import InBand.RecursivePadding
/-! # The bound is not idle: admitted queries of served shape are answered -/
namespace PrivacyGame.Recursive
/-- A runs on; the output says whether some answer was bad -/
def watch {G : Sig} (E : Nat) (bad : Pub G → Query G → Ans G → Bool) : Adv G → Pub G → Adv G
  | .out _, _ => .out false
  | .call c k, C => .call c fun r => watch E bad (k r) C
  | .query q k, C => .query q fun a => if bad C q a then .out true else watch E bad (k a) (C.after E q a)
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {U N Q : Nat} {Z : Bool → Nat} {ω : K Tag Nat → Nat} {s : Bool}
  {E : Env U T}
/-- a seen Addr, Wake, Ask, Pay or Redo, whose plan on side s has a served shape, is shown fail -/
def unserved (P : Params) (R : Pubr) (s : Bool) (C : Pub (sig U)) : Query (sig U) → Ans (sig U) → Bool
  | .seen i _, .fail => ∀ x ∈ sideOf (C.K s) (i s), Shape P R x.1 | _, _ => false
def uns (P : Params) (R : Pubr) (s : Bool) (C : Pub (sig U)) : Query (sig U) → Ans (sig U) → Bool
  | .seen i β, .fail => ∀ y ∈ C.vers false (.seen i β), ∀ p ∈ (C.add P.E (.seen i β)).pays.lookup y.u, Shape P R (p s)
  | _, _ => false
def Nev (ω : K Tag Nat → Nat) {α} (m : M α) (Q : α → Prop) : Prop :=
  ∀ k, (∀ a, Q a → (k a).run ω = false) → (m k).run ω = false
theorem Nev.pure {α} {a : α} {Q} (h : Q a) : Nev ω (pure a) Q := fun _ g => g a h
theorem Nev.bind {α β} {m : M α} {f : α → M β} {Q} (a : Nev ω m fun _ => True) (b : ∀ x, Nev ω (f x) Q) :
    Nev ω (m >>= f) Q := fun k g => a _ fun x _ => b x k g
theorem Nev.each {α β} {f : α → M β} (h : ∀ a, Nev ω (f a) fun _ => True) : ∀ l, Nev ω (each f l) fun _ => True
  | [] => .pure trivial | a :: l => (h a).bind fun _ => (Nev.each h l).bind fun _ => .pure trivial
theorem Nev.got {α} (x : Option α) : Nev ω (got false x) fun _ => True := by cases x; exacts [fun _ _ => rfl, .pure trivial]
theorem Nev.need (c) : Nev ω (need false c) fun _ => True := by cases c; exacts [fun _ _ => rfl, .pure trivial]
theorem Nev.shw (x) : Nev ω (shw x) fun _ => True := fun _ g => g _ trivial
theorem Nev.dec (x) : Nev ω (dec x) fun _ => True := fun _ g => g _ trivial
theorem Nev.eqT (x y) : Nev ω (eqT x y) fun _ => True := fun _ g => g _ trivial
theorem Nev.ask (x y) : Nev ω (Play.ask x y : M Nat) fun _ => True := fun _ g => g _ trivial
macro "nev" : tactic => `(tactic| repeat' first
  | with_reducible exact Nev.shw _ | with_reducible exact Nev.dec _ | with_reducible exact Nev.eqT _ _
  | with_reducible exact Nev.got _ | with_reducible exact Nev.need _ | with_reducible assumption
  | with_reducible refine Nev.pure ?_ | with_reducible refine Nev.bind ?_ fun _ => ?_
  | with_reducible refine Nev.each (fun _ => ?_) _ | split | trivial | exact Nev.each (fun _ => Nev.ask _ _) _
  | refine (Nev.ask _ _).bind fun _ => ?_)
theorem Nev.name : ∀ l (h : Hon U), Nev ω (nameT s false E l h) fun _ => True
  | [], _ => .pure trivial
  | x :: l, h => by simp only [nameT]; nev; exact Nev.name l _
theorem Nev.step (rq C h a q) : Nev ω (stepT P R s false E rq C h a q) fun r => uns P R s C q r.1 = false := by
  have ex : ∀ i, Nev ω (execT P R s false E a.enc C h i) fun _ => True := fun i => by
    cases i <;> simp only [execT, freeT, apartT, needAll, unspentT, memT, Option.elim] <;> nev
  have rv : ∀ ℓ vs out tst h a, Nev ω (revealT P R s false E C q ℓ vs out tst h a) fun r => uns P R s C q r.1 = false := by
    intro ℓ vs out tst h a
    have := Nev.name (ω := ω) (s := s) (E := E) (C.news q) h
    unfold revealT showT openT cellsT; nev
    · cases q <;> rfl
    · cases q <;> first | rfl | exact decide_eq_false ‹_›
  cases q with
  | seen i β =>
    refine (ex _).bind fun h => ?_
    cases i s <;> simp only [seenT] <;> first | exact rv _ _ _ _ _ _ | nev
  | unseen d i => have := ex i; simp only [stepT]; nev
  | build => simp only [stepT]; unfold heldT cmsT effT cellsT; nev <;> exact rv _ _ _ _ _ _
  | give =>
    simp only [stepT, giveT, enter, needAll, unspentT, otherT, memT, Option.elim]; unfold openT cellsT deadT
    simp only [memT, Option.elim]; nev <;> beta_reduce <;> nev <;> beta_reduce <;> nev
  | _ => simp only [stepT, enter, validT, heldT, needAll, unspentT, otherT, memT]; nev
theorem uns_of {ps C q γ a} (g : Ghost ps C) (al : C.allows P.E P.M (X P R) (q.set γ)) (u : uns (U := U) P R s C (q.set γ) a = false) :
    unserved P R s (C.real ps) q a = false := by
  cases q <;> cases a <;> try rfl
  refine decide_eq_false fun c => of_decide_eq_false u fun y m p b => ?_
  simp only [Pub.allows, Query.set, Bool.and_eq_true, decide_eq_true_eq] at al
  have e := g.pre _ _ (look_mem b) s; have o := (of_decide_eq_true al.2).1 s
  simp only [Pub.vers, ver_common (of_decide_eq_true (Bool.and_eq_true_iff.1 al.1.2).2) s, Pub.pre] at m e
  rename_i i _
  generalize i s = i at m e o c
  cases i <;> cases m <;> try contradiction
  · cases (look_new (Option.isNone_iff_eq_none.1 (of_decide_eq_true o).1)).symm.trans e; exact c _ rfl
  · exact c (_, _) (by simp only [Book.add, List.append_nil] at e; simp only [sideOf, e]; rfl)
theorem never (hP : P.Ok) (hS : S.Correct) (A : Adv (sig U)) : ∀ {rq ps C h a σ}, RC P S R ω s C h a (view σ) →
    Heard s C σ rq → Ghost ps C →
    (gameT P S R s false (envT S (rsOf ω U)) (watch P.E (unserved P R s) A (C.real ps)) rq ps C h a).run ω = false := by
  induction A with
  | out => intros; rfl
  | call c k ih =>
    intro rq ps C h a σ I H g
    by_cases n' : ∀ d x, c ≠ .dec d x
    swap
    · simp only [not_forall, not_not] at n'
      obtain ⟨d, x, rfl⟩ := n'
      rw [watch, gameT]
      rcases den_dec (t := false) I d x with d | ⟨_, -, d⟩
      exacts [d _, by rw [d]; exact ih _ I H g]
    by_cases n : ∀ e r N x, c ≠ .enc e r N x
    · obtain ⟨r, d, -⟩ := den_call (P := P) (S := S) (R := R) (ω := ω) (U := U) C.L a.B c σ.box.2 n n'
      rw [watch, gameT, d]; exacts [ih _ (σ := { σ with box := (mb r.2, σ.box.2) }) I.setBox H g, n, n']
    simp only [not_forall, not_not] at n
    obtain ⟨e, r, N, x, rfl⟩ := n
    rw [watch, gameT, Play.run]
    rcases den_apart (P := P) (S := S) (ω := ω) (t := false) (a.enc ++ [⟨_, e, N, x⟩]) h.cells with d | ⟨_, ap, d⟩
    · exact d _
    rw [d]; exact ih _ (σ := { σ with box := (σ.box.1, σ.box.2.1 ++ [_], σ.box.2.2) }) (I.addEnc ap) H g
  | query q k ih =>
    intro rq ps C h a σ I H g
    simp only [watch, gameT]; split
    swap; · cases q <;> exact ih _ (C := { C with t := C.t + 1 }) I.tock H.tock ⟨g.1, g.2, g.3, g.4, g.5, g.6⟩
    rcases real_query hP hS I H g ‹_› with d | ⟨h', γ, r, d, d', g', al, -, e, J⟩
    · exact d _
    have := uns_of g' al ((d' fun r => .ret (uns P R s _ _ r.1)).symm.trans (Nev.step _ _ _ _ _ _ fun _ => id))
    rw [d, ← step_set (γ := γ), d', if_neg (by rw [show unserved P R s (C.real ps) q r.1 = false from this]; nofun), ← e]
    exact ih _ J.1 J.2.1 J.2.2
/-- the real game shows such a fail with probability at most 4 Q (Z0 + Z1) / N -/
theorem served (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U)) (s : Bool)
    (hb : ∀ d t, Bounded N Q (Z d) (ideal (playT P S R d t (watch P.E (unserved P R s) A .init)) .init) fun _ => none)
    (hc : ∀ d t, Counted N Q (ideal (playT P S R d t (watch P.E (unserved P R s) A .init)) .init) fun _ => none) :
    ∃ l₀, ∀ l, l₀ ⊆ l → Ex N l (fun ω => if play P.E P.M (scheme P S R) (X P R) ω s (watch P.E (unserved P R s) A .init)
      then 1 else 0) ≤ 4 * Q * (Z false + Z true) / N := by
  generalize hA : watch P.E (unserved P R s) A .init = A' at *
  obtain ⟨l₀, g⟩ := sandwich hP hS hL hN A' hb hc
  refine ⟨l₀ ++ (real (playT P S R s false A')).supp N, fun l hl => ?_⟩
  obtain ⟨lo, up, h⟩ := g l fun _ m => hl (List.mem_append_left _ m)
  have z : pr N true (real (playT P S R s false A')) (fun _ => none) = 0 := by
    rw [pr_play hN _ l fun _ m => hl (List.mem_append_right _ m)]
    refine Eq.trans ?_ (Ex_const hN l 0); congr 1; funext ω
    rw [playT, Den.each _ _ (fun _ _ => .dec _), ← hA]
    erw [never hP hS A (start_ok hL).1 (start_ok (R := R) (S := S) (ω := ω) hL).2.1 (start_ok (R := R) (S := S) (ω := ω) (s := s) hL).2.2]; rfl
  have := h s; have := h (!s); have := up s; have := up (!s); have := lo (!s)
  rw [Bool.not_not] at *
  have : (4 : ℚ) * Q * (Z false + Z true) / N = 2 * (2 * Q * (Z false + Z true) / N) := by ring
  linarith
/-- the same for the padded plan -/
def unservedW (P : Params) (R : Pubr) (s : Bool) (C : Pub (sig U)) : Query (sig U) → Ans (sig U) → Bool
  | .seen i _, .fail => ∀ x ∈ sideOf (C.K s) (i s), Shape P R (pad P x.1) | _, _ => false
theorem pad_watch (A : Adv (sig U)) : ∀ C, padA P (watch P.E (unservedW P R s) A C) C =
    watch P.E (unserved P R s) (padA P A C) (padC P C) := by
  induction A with
  | out => intro; rfl
  | call c k ih => exact fun C => congrArg _ (funext fun r => ih r C)
  | query q k ih =>
    intro C; simp only [watch, padA]
    split <;> refine congrArg _ (funext fun a => ?_)
    · rw [pad_after, ← ih, apply_ite (padA P · _)]
      refine if_congr (Bool.coe_iff_coe.2 ?_) rfl rfl
      cases q <;> cases a <;> try rfl
      rename_i i _ _
      refine decide_eq_decide.2 (show _ ↔ ∀ x ∈ sideOf (padK P (C.K s)) (padI P (i s)), Shape P R x.1 from ?_)
      cases i s <;> simp [sideOf, padI, pad_lk]
    · rw [if_neg (by cases q <;> nofun), if_neg (by cases a <;> nofun), ih]
      congr 1; cases a <;> cases q <;> first | rfl | simp [Pub.after, Pub.book, Book.add, Ins.ver, padC]
theorem served_w (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U)) (s : Bool)
    (h1 : R.last = fun _ => none) (h2 : R.grid = none)
    (hb : ∀ d t, Bounded N Q (Z d) (ideal (playT P S R d t (padA P (watch P.E (unservedW P R s) A .init) .init)) .init) fun _ => none)
    (hc : ∀ d t, Counted N Q (ideal (playT P S R d t (padA P (watch P.E (unservedW P R s) A .init) .init)) .init) fun _ => none) :
    ∃ l₀, ∀ l, l₀ ⊆ l → Ex N l (fun ω => if play P.E P.M (padded P S R) (XW P) ω s (watch P.E (unservedW P R s) A .init)
      then 1 else 0) ≤ 4 * Q * (Z false + Z true) / N := by
  have : ∀ ω A, play P.E P.M (padded (U := U) P S R) (XW P) ω s A = play P.E P.M (scheme P S R) (X P R) ω s (padA P A .init) :=
    fun ω A => pad_game h1 h2 A ⟨.nil, nofun, nofun⟩ nofun
  simp only [this, pad_watch] at *; exact served hP hS hL hN _ s hb hc
#print axioms served_w
end PrivacyGame.Recursive
