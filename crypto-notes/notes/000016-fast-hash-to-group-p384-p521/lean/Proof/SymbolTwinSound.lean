import Proof.SymbolTwin
import NistP.Word.HelpersC

/-! # The symbolic runs denote the model -/
namespace Symbol.Twin
open NistP.Edge NistP.Edge.Sym Isa.Sym NistP.Word
open Isa (Calls)
open E

def regs (x : List Word) : Regs := ⟨x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0, x.getD 4 0⟩
def ofRegs (w : Regs) : List Word := [w.a, w.g, w.c, w.s, w.t]
def matrix (x : List Word) : Matrix := ⟨x.getD 0 0, x.getD 1 0, x.getD 2 0, x.getD 3 0⟩
def ofMatrix (m : Matrix) : List Word := [m.u, m.v, m.q, m.r]

def updated (c : Bool) (n : Nat) (x : List Word) : List Word :=
  let r := Symbol.update (x.take n) ((x.drop n).take n) (matrix ((x.drop (2 * n)).take 4))
    (if c then some ⟨0, 0, 0, 0, x.getD (2 * n + 8) 0, x.drop (2 * n + 9)⟩ else none)
  r.1 ++ r.2

/-- The functions that stay calls mean what the model says. -/
def meaning : Nat → List Word → List Word
  | 0, x => ofRegs (step (regs x))
  | 1, x => [x.getD 0 0 ^^^ x.getD 1 0]
  | 2, x => let b := begin (regs x) (x.getD 5 0) (x.getD 6 0); [b.2.inv, b.2.ratio] ++ ofRegs b.1
  | 3, x => ofMatrix («end» (regs x) ⟨x.getD 5 0, x.getD 6 0⟩)
  | 4, x => updated false ((x.length - 4) / 2) x
  | 5, x => updated true ((x.length - 18) / 2) x
  | _, _ => []

def M : Calls := ⟨meaning, fun _ _ => True⟩

variable {σ : Nat → Word}

def E.eval (x : List Word) : E → Word
  | v i => x.getD i 0
  | k w => w
  | op o a b c => o.eval (a.eval x) (b.eval x) (c.eval x)
  | fold a b => a.eval x ^^^ b.eval x

theorem den_getD (x : List SV) (i : Nat) : den σ (x.getD i (.c 0)) = (x.map (den σ)).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases x[i]? <;> rfl
theorem den_headD (x : List SV) : den σ (x.headD (.c 0)) = (x.map (den σ)).headD 0 := by cases x <;> rfl
theorem den_getLastD (x : List SV) : den σ (x.getLastD (.c 0)) = (x.map (den σ)).getLastD 0 := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_map]; cases x.getLast? <;> rfl
theorem den_consts (l : List Word) : (consts l).map (den σ) = l := by
  simp [consts, Function.comp_def, den]

theorem call_good (id : Nat) (x : List SV) (n : Nat) : Good M σ (app id x n) fun y =>
    (meaning id (x.map (den σ))).length = n → y.map (den σ) = meaning id (x.map (den σ)) :=
  (app_good id x n).mono fun y ⟨h, e⟩ l => List.ext_getElem (by simp [h, l]) fun j h1 h2 => by
    have := e j (by omega)
    rw [den_getD] at this
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, M, List.getElem?_eq_getElem h2, Option.getD_some] using this

theorem build_good (x : List SV) : ∀ e : E, Good M σ (e.build x) fun r => den σ r = e.eval (x.map (den σ))
  | v i => .pure' (den_getD x i)
  | k _ => .pure' rfl
  | .op o a b c => (build_good x a).bind' fun _ => (build_good x b).bind' fun _ => (build_good x c).bind' fun _ =>
      (op_good o _ _ _).mono fun _ h h3 h2 h1 => by rw [h, h1, h2, h3]; rfl
  | fold a b => (build_good x a).bind' fun _ => (build_good x b).bind' fun _ => (call_good 1 _ 1).bind' fun _ =>
      .pure' fun h h2 h1 => by rw [den_getD, h rfl]; simp only [List.map, h1, h2]; rfl

theorem block_good (x : List SV) : ∀ l : List E,
    Good M σ (block x l) fun r => r.map (den σ) = l.map (E.eval (x.map (den σ)))
  | [] => .pure' rfl
  | e :: l => (build_good x e).bind' fun _ => (block_good x l).bind' fun _ => .pure' fun h2 h1 => by
      rw [List.map_cons, h1, h2]; rfl

theorem steps_good (x : List SV) : ∀ n, Good M σ (times (app 0 · 5) n x) fun r =>
    ∀ w, x.map (den σ) = ofRegs w → r.map (den σ) = ofRegs (Nat.repeat step n w)
  | 0 => .pure' fun _ h => h
  | n + 1 => (steps_good x n).bind' fun _ => (call_good 0 _ 5).mono fun _ h2 h1 w h => by
      rw [h2 rfl, h1 w h]; rfl

theorem neg_eq (x : Word) : -x = 0 - x := by simp

theorem stepE_eval (x : List Word) : stepE.map (E.eval x) = meaning 0 x := by
  simp only [meaning, step, neg_eq]; rfl
theorem beginE_eval (x : List Word) : beginE.map (E.eval x) = meaning 2 x := rfl
theorem endE_eval (x : List Word) : endE.map (E.eval x) = meaning 3 x := rfl

/-! ## Double words -/

def wide (x : List Word) (a : E × E) : Wide := C.pair (a.1.eval x) (a.2.eval x)

theorem wide_add (x : List Word) (a b) : wide x (add a b) = wide x a + wide x b := (C.add128_ok ..).symm
theorem wide_smul (x : List Word) (a b) : wide x (smul a b) = Symbol.smul (a.eval x) (b.eval x) := (C.smulw_ok ..).symm
theorem wide_umul (x : List Word) (a b) : wide x (umul a b) = Symbol.umul (a.eval x) (b.eval x) := (C.mulw_ok ..).symm
theorem wide_down (x : List Word) (a b) : wide x (down (a, b), b.sar 60) = (wide x (a, b)).sshiftRight 60 :=
  (C.sar128_low (n := 60) (by decide) (by decide) ..).symm
theorem down_eval (x : List Word) (a) : (down a).eval x = low (wide x a >>> 60) :=
  (C.shrd_ok (n := 60) (by decide) (by decide) ..).symm
theorem wide_addIf (x : List Word) (c a j p) (h : c = false → E.eval x j = 0) :
    wide x (addIf c a (umul j p)) = wide x a + Symbol.umul (j.eval x) (p.eval x) := by
  cases c
  · simp [addIf, h rfl, Symbol.umul]
  · exact (wide_add ..).trans (by rw [wide_umul])

def state (m : Matrix) (j i : Word) (X Y : Wide) : List Word := ofMatrix m ++ [j, i, C.lo X, C.hi X, C.lo Y, C.hi Y]

theorem halves_of {x : List Word} {a : E × E} {X : Wide} (h : wide x a = X) : a.1.eval x = C.lo X ∧ a.2.eval x = C.hi X :=
  h ▸ ⟨(C.lo_pair ..).symm, (C.hi_pair ..).symm⟩

theorem limbE_eval (c : Bool) (m j i X Y a b p) (hc : c = false → j = 0 ∧ i = 0) :
    let X' := X.sshiftRight 60 + Symbol.smul m.u (GET a) + Symbol.smul m.v (GET b) + Symbol.umul j p
    let Y' := Y.sshiftRight 60 + Symbol.smul m.q (GET a) + Symbol.smul m.r (GET b) + Symbol.umul i p
    (limbE c).map (E.eval (state m j i X Y ++ [a, b, p])) =
      state m j i X' Y' ++ [PUT (low X' &&& LOW60), PUT (low Y' &&& LOW60)] := by
  intro X' Y'
  generalize hx : state m j i X Y ++ [a, b, p] = x
  have e1 : wide x (addIf c (add (add (down (v 6, v 7), (v 7).sar 60) (smul (v 0) (v 10).get)) (smul (v 1) (v 11).get))
      (umul (v 4) (v 12))) = X' := by
    rw [wide_addIf _ _ _ _ _ fun h => hx ▸ (hc h).1, wide_add, wide_add, wide_down, wide_smul, wide_smul, ← hx]
    exact congrArg (fun z : Wide => z.sshiftRight 60 + _ + _ + _) (C.pair_lo_hi X)
  have e2 : wide x (addIf c (add (add (down (v 8, v 9), (v 9).sar 60) (smul (v 2) (v 10).get)) (smul (v 3) (v 11).get))
      (umul (v 5) (v 12))) = Y' := by
    rw [wide_addIf _ _ _ _ _ fun h => hx ▸ (hc h).2, wide_add, wide_add, wide_down, wide_smul, wide_smul, ← hx]
    exact congrArg (fun z : Wide => z.sshiftRight 60 + _ + _ + _) (C.pair_lo_hi Y)
  have put : ∀ e : E, ((e &&& k LOW60).put).eval x = PUT (e.eval x &&& LOW60) := fun _ => rfl
  simp only [limbE, List.map_cons, List.map_nil, put, halves_of e1, halves_of e2]
  subst hx; rfl

theorem updateLoop_good (c : Bool) : ∀ (a b p s : List SV), Good M σ (updateLoop c s a b p) fun r =>
    ∀ m j i X Y, s.map (den σ) = state m j i X Y → (c = false → j = 0 ∧ i = 0) →
      (r.1.map (den σ), r.2.map (den σ)) = Symbol.updateLoop m j i X Y (a.map (den σ)) (b.map (den σ)) (p.map (den σ))
  | ai :: a, bi :: b, p, s => (block_good _ _).bind' fun r => (updateLoop_good c a b p.tail _).bind' fun _ =>
      .pure' fun h2 h1 m j i X Y hs hc => by
        rw [List.map_append, hs, List.map_cons, List.map_cons, List.map_cons, den_headD, List.map_nil,
          limbE_eval c m j i X Y _ _ _ hc] at h1
        have := h2 m j i _ _ (by rw [List.map_take, h1]; rfl) hc
        rw [List.map_tail] at this
        simp only [List.map_cons, den_getD, h1, Symbol.updateLoop, ← this]
        rfl
  | [], _, _, s | _ :: _, [], _, s => (block_good _ _).bind' fun _ => (block_good _ _).bind' fun _ =>
      .pure' fun h2 h1 m j i X Y hs _ => by
        have put : ∀ x (e : E), e.put.eval x = PUT (e.eval x) := fun _ _ => rfl
        simp only [h1, h2, hs, List.map_cons, List.map_nil, Symbol.updateLoop, put, down_eval]
        rw [show wide (state m j i X Y) (v 6, v 7) = X from C.pair_lo_hi X,
          show wide (state m j i X Y) (v 8, v 9) = Y from C.pair_lo_hi Y]

theorem firstE_eval (c : Bool) (m a b p w) :
    let X := Symbol.smul m.u (GET a) + Symbol.smul m.v (GET b)
    let Y := Symbol.smul m.q (GET a) + Symbol.smul m.r (GET b)
    let j := if c then low X * w &&& LOW60 else 0
    let i := if c then low Y * w &&& LOW60 else 0
    (firstE c).map (E.eval (ofMatrix m ++ [a, b, p, w])) = state m j i (X + Symbol.umul j p) (Y + Symbol.umul i p) := by
  intro X Y j i
  generalize hx : ofMatrix m ++ [a, b, p, w] = x
  have e1 : wide x (add (smul (v 0) (v 4).get) (smul (v 1) (v 5).get)) = X := by
    rw [wide_add, wide_smul, wide_smul, ← hx]; rfl
  have e2 : wide x (add (smul (v 2) (v 4).get) (smul (v 3) (v 5).get)) = Y := by
    rw [wide_add, wide_smul, wide_smul, ← hx]; rfl
  have jj : ∀ {e : E × E} {Z}, wide x e = Z → E.eval x (if c then e.1 * v 7 &&& k LOW60 else k 0) =
      if c then low Z * w &&& LOW60 else 0 := fun {e Z} h => by
    cases c
    · rfl
    · show e.1.eval x * E.eval x (v 7) &&& _ = _
      rw [(halves_of h).1, ← hx]; rfl
  have ww : ∀ {e : E × E} {Z}, wide x e = Z → wide x (addIf c e (umul (if c then e.1 * v 7 &&& k LOW60 else k 0) (v 6))) =
      Z + Symbol.umul (if c then low Z * w &&& LOW60 else 0) p := fun {e Z} h => by
    rw [wide_addIf _ _ _ _ _ fun h => by rw [h]; rfl, jj h, h, ← hx]; rfl
  simp only [firstE, List.map_cons, List.map_nil, jj e1, jj e2, halves_of (ww e1), halves_of (ww e2)]
  subst hx; rfl

theorem loop_zero (m : Matrix) : ∀ (a b p : List Word) (X Y), Symbol.updateLoop m 0 0 X Y a b p = Symbol.updateLoop m 0 0 X Y a b []
  | _ :: a, _ :: b, p, X, Y => by
    have z : ∀ w, Symbol.umul 0 w = 0 := fun _ => by simp [Symbol.umul]
    simp only [Symbol.updateLoop, z]; rw [loop_zero m a b p.tail]; rfl
  | [], _, _, _, _ | _ :: _, [], _, _, _ => by simp only [Symbol.updateLoop]

theorem update_good (c : Bool) (n : Nat) (x : List SV) : Good M σ (update c n x) fun r =>
    2 * n + 4 ≤ x.length → r.map (den σ) = updated c n (x.map (den σ)) :=
  (block_good _ _).bind' fun _ => (updateLoop_good c _ _ _ _).bind' fun _ => .pure' fun h2 h1 hl => by
    have four : ((x.drop (2 * n)).take 4).map (den σ) = ofMatrix (matrix (((x.map (den σ)).drop (2 * n)).take 4)) := by
      rw [← List.map_drop, ← List.map_take]
      have : ((x.drop (2 * n)).take 4).length = 4 := by simp; omega
      generalize (x.drop (2 * n)).take 4 = l at *
      match l, this with | [_, _, _, _], _ => rfl
    simp only [List.map_append, four, List.map_cons, List.map_nil, den_headD, den_getD, firstE_eval] at h1
    have := h2 _ _ _ _ _ h1 (by rintro rfl; exact ⟨rfl, rfl⟩)
    simp only [List.map_tail, List.map_take, List.map_drop] at this
    obtain ⟨a, b⟩ := Prod.ext_iff.1 this
    simp only at a b
    rw [List.map_append, a, b, updated]
    cases c
    · have z : ∀ w, Symbol.umul 0 w = 0 := fun _ => by simp [Symbol.umul]
      have y : ∀ X : Wide, X + 0 = X := fun X => BitVec.add_zero X
      simp only [Symbol.update, Bool.false_eq_true, if_false, z, y, List.map_take, List.map_drop]
      rw [loop_zero]
    · simp only [Symbol.update, if_true, List.map_take, List.map_drop]

/-! ## Runs -/

theorem loop_length (m : Matrix) (j i) : ∀ (a b p : List Word) (X Y), a.length = b.length →
    (Symbol.updateLoop m j i X Y a b p).1.length = a.length + 1 ∧ (Symbol.updateLoop m j i X Y a b p).2.length = a.length + 1
  | _ :: a, _ :: b, p, X, Y, h => by
    simp only [Symbol.updateLoop, List.length_cons, loop_length m j i a b _ _ _ (by simpa using h), and_self]
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩

theorem update_length {a b : List Word} {n} (m F) (ha : a.length = n + 1) (hb : b.length = n + 1) :
    (Symbol.update a b m F).1.length = n + 1 ∧ (Symbol.update a b m F).2.length = n + 1 := by
  have e : a.tail.length = n := by simp [ha]
  cases F <;> exact e ▸ loop_length _ _ _ _ _ _ _ _ (by simp [ha, hb])

theorem loop_pad (m : Matrix) (j i) : ∀ (a b p : List Word) (n X Y),
    Symbol.updateLoop m j i X Y a b (p ++ List.replicate n 0) = Symbol.updateLoop m j i X Y a b p
  | _ :: a, _ :: b, _ :: p, n, X, Y => by
    simp only [Symbol.updateLoop, List.cons_append, List.headD_cons, List.tail_cons, loop_pad m j i a b p]
  | _ :: a, _ :: b, [], 0, X, Y => rfl
  | _ :: a, _ :: b, [], n + 1, X, Y => by
    have := loop_pad m j i a b [] n
    simp only [List.nil_append] at this
    simp only [Symbol.updateLoop, List.nil_append, List.replicate_succ, List.headD_cons, List.tail_cons, this]; rfl
  | [], _, _, _, _, _ | _ :: _, [], _, _, _, _ => by simp only [Symbol.updateLoop]

theorem exact_good (a b c : List SV) : Good M σ (app 4 (a ++ b ++ c) (2 * a.length)) fun r =>
    ∀ m, c.map (den σ) = ofMatrix m → 0 < a.length → b.length = a.length →
      ((halves a.length r).1.map (den σ), (halves a.length r).2.map (den σ)) =
        Symbol.update (a.map (den σ)) (b.map (den σ)) m none :=
  (call_good 4 _ _).mono fun r h m hm h0 hb => by
    obtain ⟨n, hn⟩ : ∃ n, a.length = n + 1 := ⟨a.length - 1, by omega⟩
    have la : (a.map (den σ)).length = n + 1 := by simp [hn]
    have lb : (b.map (den σ)).length = n + 1 := by simp [hn, hb]
    simp only [List.map_append, hm] at h
    simp only [halves, List.map_take, List.map_drop, hn] at h ⊢
    generalize a.map (den σ) = A at *; generalize b.map (den σ) = B at *
    have l := update_length m none la lb
    have e : meaning 4 (A ++ B ++ ofMatrix m) = (Symbol.update A B m none).1 ++ (Symbol.update A B m none).2 := by
      have : ((A ++ B ++ ofMatrix m).length - 4) / 2 = n + 1 := by simp [la, lb, ofMatrix]; omega
      simp only [meaning, this, updated]
      rw [List.drop_left' (i := 2 * (n + 1)) (by simp [la, lb]; omega), List.append_assoc, List.take_left' la, List.drop_left' la, List.take_left' lb]
      rfl
    rw [e] at h
    rw [h (by simp [l]; omega), List.take_left' l.1, List.drop_left' l.1]

theorem modulo_good {F : Field} (hF : F = P384 ∨ F = P521) (a b c : List SV) :
    Good M σ (app 5 (a ++ b ++ c ++ consts (layout F)) (2 * F.limbs)) fun r =>
    ∀ m, c.map (den σ) = ofMatrix m → a.length = F.limbs → b.length = F.limbs →
      ((halves F.limbs r).1.map (den σ), (halves F.limbs r).2.map (den σ)) =
        Symbol.update (a.map (den σ)) (b.map (den σ)) m (some F) :=
  (call_good 5 _ _).mono fun r h m hm ha hb => by
    obtain ⟨n, hn⟩ : ∃ n, F.limbs = n + 1 := ⟨F.limbs - 1, by rcases hF with e | e <;> subst e <;> rfl⟩
    have la : (a.map (den σ)).length = n + 1 := by simp [hn, ha]
    have lb : (b.map (den σ)).length = n + 1 := by simp [hn, hb]
    simp only [List.map_append, hm, den_consts] at h
    simp only [halves, List.map_take, List.map_drop, hn] at h ⊢
    generalize a.map (den σ) = A at *; generalize b.map (den σ) = B at *
    have l := update_length m (some F) la lb
    have e : meaning 5 (A ++ B ++ ofMatrix m ++ layout F) =
        (Symbol.update A B m (some F)).1 ++ (Symbol.update A B m (some F)).2 := by
      have ll : (layout F).length = 14 := by rcases hF with e | e <;> subst e <;> rfl
      have : ((A ++ B ++ ofMatrix m ++ layout F).length - 18) / 2 = n + 1 := by simp [la, lb, ll, ofMatrix]; omega
      have d : ∀ k, (A ++ B ++ ofMatrix m ++ layout F).drop (2 * (n + 1) + k) = (ofMatrix m ++ layout F).drop k := fun k => by
        rw [← List.drop_drop, List.append_assoc, List.drop_left' (by simp [la, lb]; omega)]
      have g : (A ++ B ++ ofMatrix m ++ layout F).getD (2 * (n + 1) + 8) 0 = F.inv := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, d]; rfl
      have d0 := d 0
      simp only [meaning, this, updated, g, d]
      rw [Nat.add_zero] at d0
      rw [d0, List.append_assoc, List.append_assoc, List.take_left' la, List.drop_left' la, List.take_left' lb]
      have u : Symbol.update A B m (some ⟨0, 0, 0, 0, F.inv, F.p ++ List.replicate (9 - F.limbs) 0⟩) =
          Symbol.update A B m (some F) := by
        rcases hF with e | e <;> subst e
        · exact loop_pad _ _ _ _ _ P384.p.tail 2 _ _
        · rfl
      rw [← u]; rfl
    rw [e] at h
    rw [h (by simp [l]; omega), List.take_left' l.1, List.drop_left' l.1]

/-- The symbolic run stands for `z`. -/
structure Run.Is (σ : Nat → Word) (s : Run) (z : Symbol.Run) : Prop where
  w : s.w.map (den σ) = ofRegs z.w
  turns : den σ s.turns = z.turns
  f : s.f.map (den σ) = z.f
  g : s.g.map (den σ) = z.g
  d : s.d.map (den σ) = z.d
  e : s.e.map (den σ) = z.e

def Sized (invert : Bool) (F : Field) (z : Symbol.Run) : Prop :=
  2 ≤ z.f.length ∧ z.g.length = z.f.length ∧ (invert = true → z.d.length = F.limbs ∧ z.e.length = F.limbs)

theorem shorten_good : ∀ l : List SV, Good M σ (shorten l) fun r => r.map (den σ) = Symbol.shorten (l.map (den σ))
  | [] => .pure' rfl
  | [_] => (shorten_good []).bind' fun _ => .pure' fun h => by rw [List.map_cons, h]; rfl
  | [_, _] => (block_good _ _).mono fun _ h => h
  | _ :: a :: b :: l => (shorten_good (a :: b :: l)).bind' fun _ => .pure' fun h => by rw [List.map_cons, h]; rfl

theorem shorten_length : ∀ l : List Word, 2 ≤ l.length → (Symbol.shorten l).length = l.length - 1
  | [_, _], _ => rfl
  | _ :: a :: b :: l, _ => by
    show (Symbol.shorten (a :: b :: l)).length + 1 = _
    rw [shorten_length _ (by simp)]; rfl

theorem group_good (w fg : List SV) : Good M σ (group w fg) fun r => ∀ W f g, w.map (den σ) = ofRegs W →
    fg.map (den σ) = [f, g] → r.1.map (den σ) = ofRegs (Nat.repeat step 30 (begin W f g).1) ∧
      r.2.map (den σ) = ofMatrix («end» (Nat.repeat step 30 (begin W f g).1) (begin W f g).2) :=
  (call_good 2 _ 7).bind' fun _ => (steps_good _ 30).bind' fun _ => (call_good 3 _ 4).bind' fun _ =>
    .pure' fun h3 h2 h1 W f g hw hf => by
      replace h1 := h1 rfl
      rw [List.map_append, hw, hf] at h1
      have a := h2 (begin W f g).1 (by rw [List.map_drop, h1]; rfl)
      refine ⟨a, ?_⟩
      rw [h3 rfl, List.map_append, a, List.map_take, h1]
      generalize Nat.repeat step 30 _ = W'
      rfl

theorem take_two {l : List Word} (h : 2 ≤ l.length) : l.take 2 = [l.getD 0 0, l.getD 1 0] := by
  match l, h with | _ :: _ :: _, _ => rfl

theorem sized_of {c F w t} {a b d e : List Word} {n} (ha : a.length = n + 1) (hb : b.length = n + 1)
    (h : c = true → d.length = F.limbs ∧ e.length = F.limbs) :
    (1 ≤ n → Sized c F ⟨w, t, a, b, d, e⟩) ∧ (2 ≤ n → Sized c F ⟨w, t, Symbol.shorten a, Symbol.shorten b, d, e⟩) := by
  refine ⟨fun _ => ⟨?_, hb.trans ha.symm, h⟩, fun _ => ⟨?_, ?_, h⟩⟩ <;> simp only []
  · omega
  · rw [shorten_length _ (by omega)]; omega
  · rw [shorten_length _ (by omega), shorten_length _ (by omega)]; omega

theorem pass_good {invert : Bool} {F : Field} (hF : F = P384 ∨ F = P521) (s : Run) (i : Nat) :
    Good M σ (pass invert F s i) fun r => ∀ z, s.Is σ z → Sized invert F z →
      r.Is σ (Symbol.pass invert F z i) ∧ Sized invert F (Symbol.pass invert F z i) := by
  refine (block_good _ _).bind' fun fg => (group_good _ _).bind' fun A => (block_good _ _).bind' fun fg' =>
    (group_good _ _).bind' fun B => (block_good _ _).bind' fun c => (exact_good _ _ _).bind' fun u => ?_
  have de : Good M σ (if invert then do pure (halves F.limbs (← app 5 (s.d ++ s.e ++ c ++ consts (layout F)) (2 * F.limbs)))
      else pure (s.d, s.e)) fun r => ∀ m, c.map (den σ) = ofMatrix m →
        (invert = true → s.d.length = F.limbs ∧ s.e.length = F.limbs) → (r.1.map (den σ), r.2.map (den σ)) =
          if invert then Symbol.update (s.d.map (den σ)) (s.e.map (den σ)) m (some F) else (s.d.map (den σ), s.e.map (den σ)) := by
    cases invert
    · exact .pure' fun _ _ _ => rfl
    · exact (modulo_good hF _ _ _).bind' fun _ => .pure' fun h m hm l => h m hm (l rfl).1 (l rfl).2
  refine de.bind' fun de => (build_good _ _).bind' fun t => ?_
  have last : Good M σ (if s.f.length > 2 ∧ 129 * F.bits + 19 ≤ 56 * 60 * i + 73 * 60 * (s.f.length - 1) then do
        pure (⟨B.1, t, ← shorten (halves s.f.length u).1, ← shorten (halves s.f.length u).2, de.1, de.2⟩ : Run)
      else pure ⟨B.1, t, (halves s.f.length u).1, (halves s.f.length u).2, de.1, de.2⟩) fun r =>
      ∀ z : Symbol.Run, Run.Is σ ⟨B.1, t, (halves s.f.length u).1, (halves s.f.length u).2, de.1, de.2⟩ z →
        r.Is σ (if s.f.length > 2 ∧ 129 * F.bits + 19 ≤ 56 * 60 * i + 73 * 60 * (s.f.length - 1) then
          ⟨z.w, z.turns, Symbol.shorten z.f, Symbol.shorten z.g, z.d, z.e⟩ else z) := by
    split
    · exact (shorten_good _).bind' fun _ => (shorten_good _).bind' fun _ => .pure' fun h2 h1 z h =>
        ⟨h.w, h.turns, h.f ▸ h1, h.g ▸ h2, h.d, h.e⟩
    · exact .pure' fun _ h => h
  refine last.mono fun r hr ht hde hu hc hB hfg' hA hfg z hz ⟨l1, l2, l3⟩ => ?_
  have lf : s.f.length = z.f.length := by rw [← hz.f, List.length_map]
  have lg : s.g.length = z.g.length := by rw [← hz.g, List.length_map]
  rw [List.map_append, List.map_take, List.map_take, hz.f, hz.g, take_two l1, take_two (l2 ▸ l1)] at hfg
  obtain ⟨a1, a2⟩ := hA _ _ _ hz.w hfg
  rw [List.map_append, a2, hfg] at hfg'
  obtain ⟨b1, b2⟩ := hB _ _ _ a1 hfg'
  rw [List.map_append, a2, b2] at hc
  have eu := hu ⟨_, _, _, _⟩ hc (by omega) (by omega)
  have ed := hde ⟨_, _, _, _⟩ hc fun h => by rw [← hz.d, ← hz.e] at l3; simpa using l3 h
  rw [hz.f, hz.g] at eu
  rw [hz.d, hz.e] at ed
  simp only [List.map_cons, List.map_nil, den_getD, den_getLastD, a2, b2, hc, hz.turns, hz.f,
    show (halves s.f.length u).1.map (den σ) = _ from congrArg Prod.fst eu] at ht
  have := hr ⟨_, _, _, _, _, _⟩ ⟨b1, ht, congrArg Prod.fst eu, congrArg Prod.snd eu, congrArg Prod.fst ed, congrArg Prod.snd ed⟩
  rw [lf] at this
  obtain ⟨n, hn⟩ : ∃ n, z.f.length = n + 1 := ⟨z.f.length - 1, by omega⟩
  have ul := fun m => update_length m none hn (l2.trans hn)
  have dl : ∀ m, invert = true → (if invert then Symbol.update z.d z.e m (some F) else (z.d, z.e)).1.length = F.limbs ∧
      (if invert then Symbol.update z.d z.e m (some F) else (z.d, z.e)).2.length = F.limbs := fun m h => by
    obtain ⟨n, hn⟩ : ∃ n, F.limbs = n + 1 := ⟨F.limbs - 1, by rcases hF with e | e <;> subst e <;> rfl⟩
    rw [if_pos h, hn]; exact update_length m _ ((l3 h).1.trans hn) ((l3 h).2.trans hn)
  simp only [Symbol.pass]
  split
  · rename_i c
    rw [if_pos c] at this
    exact ⟨this, (sized_of (ul _).1 (ul _).2 (dl _)).2 (by omega)⟩
  · rename_i c
    rw [if_neg c] at this
    exact ⟨this, (sized_of (ul _).1 (ul _).2 (dl _)).1 (by omega)⟩

theorem passes_good {invert : Bool} {F : Field} (hF : F = P384 ∨ F = P521) : ∀ (l : List Nat) (s : Run),
    Good M σ (passes invert F l s) fun r => ∀ z, s.Is σ z → Sized invert F z →
      r.Is σ (l.foldl (Symbol.pass invert F) z) ∧ Sized invert F (l.foldl (Symbol.pass invert F) z)
  | [], _ => .pure' fun _ h k => ⟨h, k⟩
  | i :: l, s => (pass_good hF s i).bind' fun _ => (passes_good hF l _).mono fun _ h2 h1 z h k =>
      h2 _ (h1 z h k).1 (h1 z h k).2

theorem xor_zero (x : Word) : (0 : Word) ^^^ x = x := BitVec.zero_xor

theorem start_good {F : Field} (hF : F = P384 ∨ F = P521) (x : List SV) (d e : List Word) :
    Good M σ (start x F d e) fun r => r.Is σ { Symbol.start (x.map (den σ)) F with d := d, e := e } :=
  (block_good _ _).bind' fun _ => .pure' fun h => ⟨rfl, rfl, den_consts _, by
    refine h.trans ?_
    have f : ∀ x i, (fold (k 0) (v i)).eval x = x.getD i 0 := fun _ _ => xor_zero _
    rcases hF with e | e <;> subst e <;> simp only [Symbol.start, ← f] <;> rfl, den_consts _, den_consts _⟩

theorem start_sized {F : Field} (hF : F = P384 ∨ F = P521) {c : Bool} (x d e : List Word)
    (h : c = true → d.length = F.limbs ∧ e.length = F.limbs) : Sized c F { Symbol.start x F with d := d, e := e } := by
  refine ⟨?_, ?_, h⟩ <;> rcases hF with e | e <;> subst e <;> simp [Symbol.start, P384, P521]

theorem symbol_good (s : Run) : Good M σ (symbol s) fun r => ∀ z, s.Is σ z → den σ r = Symbol.symbol z :=
  (build_good _ _).mono fun _ h z hz => by rw [h, List.map_append, hz.w, List.map_cons, hz.turns]; rfl

theorem isSquare_good {F : Field} (hF : F = P384 ∨ F = P521) (x : List SV) :
    Good M σ (isSquare F x) fun r => den σ r = Symbol.isSquare (x.map (den σ)) F :=
  (start_good hF x [] []).bind' fun _ => (passes_good hF _ _).bind' fun _ => (symbol_good _).mono fun _ h3 h2 h1 =>
    h3 _ (h2 _ h1 (start_sized hF _ _ _ nofun)).1

theorem subtract_good : ∀ (d : List SV) (p : List Word) (b : SV), Good M σ (subtract b d p) fun r =>
    (r.1.map (den σ), den σ r.2) = Symbol.subtract (den σ b) (d.map (den σ)) p
  | _ :: d, _ :: p, _ => (block_good _ _).bind' fun _ => (subtract_good d p _).bind' fun _ => .pure' fun h2 h1 => by
      rw [den_getD, h1] at h2
      simp only [List.map_cons, den_getD, h1, Symbol.subtract]
      exact congrArg (fun r : List Word × Word => (_ :: r.1, r.2)) h2
  | [], _, _ | _ :: _, [], _ => .pure' (by simp [Symbol.subtract])

theorem select_good (b : SV) : ∀ d e : List SV, Good M σ (select b d e) fun r => r.map (den σ) =
    List.zipWith (fun di ei => ((di ^^^ ei) &&& den σ b) ^^^ ei) (d.map (den σ)) (e.map (den σ))
  | _ :: d, _ :: e => (build_good _ _).bind' fun _ => (select_good b d e).bind' fun _ => .pure' fun h2 h1 => by
      rw [List.map_cons, h1, h2, List.map_cons (l := d), List.map_cons (l := e), List.zipWith_cons_cons]
      congr 1
      show (((0 ^^^ _) ^^^ _) &&& _) ^^^ _ = _
      rw [xor_zero]; rfl
  | [], _ | _ :: _, [] => .pure' (by simp)

theorem finish_good {F : Field} (hF : F = P384 ∨ F = P521) (s : Run) :
    Good M σ (finish s F) fun r => ∀ z, s.Is σ z → Sized true F z → r.map (den σ) = Symbol.finish z F :=
  (block_good _ _).bind' fun _ => (modulo_good hF _ _ _).bind' fun _ => (subtract_good _ _ _).bind' fun _ =>
    (select_good _ _ _).bind' fun _ => (block_good _ _).mono fun _ h5 h4 h3 h2 h1 z hz l => by
      have u := congrArg Prod.fst (h2 ⟨_, _, _, _⟩ h1 (by rw [← (l.2.2 rfl).1, ← hz.d, List.length_map])
        (by rcases hF with e | e <;> subst e <;> rfl))
      simp only [halves, den_consts, hz.d, hz.f] at u
      rw [u] at h3 h4
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h3
      simp only at e1 e2
      rw [h5, h4, e1, e2]
      have hd : z.f.headD 0 = z.f.getD 0 0 := by cases z.f <;> rfl
      simp only [Symbol.finish, hd]
      generalize hX : List.zipWith _ _ _ = X
      generalize hY : List.zipWith _ _ _ = Y
      obtain rfl : X = Y := hX.symm.trans hY
      rcases hF with e | e <;> subst e <;> rfl

theorem invert_good {F : Field} (hF : F = P384 ∨ F = P521) (x : List SV) :
    Good M σ (invertIsSquare F x) fun r => r.map (den σ) =
      (Symbol.invertIsSquare (x.map (den σ)) F).2 ++ [(Symbol.invertIsSquare (x.map (den σ)) F).1] :=
  (start_good hF x _ _).bind' fun _ => (passes_good hF _ _).bind' fun _ => (finish_good hF _).bind' fun _ =>
    (symbol_good _).bind' fun _ => .pure' fun h4 h3 h2 h1 => by
      obtain ⟨a, b⟩ := h2 _ h1 (start_sized hF _ _ _ (by simp))
      rw [List.map_append, h3 _ a b, List.map_cons, h4 _ a]; rfl

/-! ## The check -/

theorem agree_sound {P X sums u twin} {r : List Word → List Word} (hs : ∀ v ∈ sums, Sum.Holds P X M v)
    (e : Agrees P sums u twin) (ht : ∀ σ x, Good M σ (twin x) fun y => y.map (den σ) = r (x.map (den σ)))
    {m args x} (ld : P.Loaded m) (I : Ins m u.objs u.params args x) (pw : (u.params.zip args).Pairwise (PairOk u)) :
    Call P X u.name args m (u.Gives m args (r x)) := by
  obtain ⟨_, ins, outs, s, e1, e⟩ := e
  obtain ⟨⟨_, b⟩, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨y, b1, e2, k1⟩ := bind_some e
  obtain ⟨q, b2, e3, k2⟩ := bind_some k1
  obtain ⟨_, _, e4, k3⟩ := bind_some k2
  obtain ⟨rfl, rfl⟩ := check_some e4
  obtain ⟨_, _, e5, k4⟩ := bind_some k3
  obtain ⟨z, rfl⟩ := check_some e5
  obtain ⟨_, _, e6, k5⟩ := bind_some k4
  obtain ⟨rfl, rfl⟩ := peek_some e6
  obtain ⟨fin, rfl⟩ := check_some k5
  have g1 := fun σ => ht σ _ _ _ _ e2
  have g2 := fun σ => sameAll_good (F := M) (σ := σ) _ _ _ _ _ e3
  obtain ⟨σ, hb, rfl, call⟩ := whole_sound (pathEnv_ok (rules := []) (fun _ _ => trivial) nofun hs) rfl rfl e1
    (Bld.le_trans (g1 fun _ => 0).1 (g2 fun _ => 0).1) fin ld I pw
  rw [← (g1 σ).2 (hb.mono (g2 σ).1), ← (g2 σ).2 hb rfl]
  exact call (isZero_den z)

end Symbol.Twin
