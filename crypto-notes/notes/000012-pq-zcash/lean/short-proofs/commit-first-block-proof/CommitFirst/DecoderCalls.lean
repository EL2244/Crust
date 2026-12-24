import CommitFirst.ClosedShapeStep
import CommitFirst.HonestProverProgram
/-! The decoders make fewer than 2^20 calls at the shapes of the page, so their cap on calls is never reached. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier.StepBounds
open TerminalVerifier (D4)
variable {α β : Type} {a b : ℕ}
/-- p makes at most n calls before it goes on -/
def Cost (p : DM α) (n : ℕ) : Prop := ∀ k m, (∀ x, (k x).Dep m) → (p k).Dep (n + m)
namespace Cost
theorem le {p : DM α} (h : Cost p a) (l : a ≤ b) : Cost p b := fun k m g => dep_le (h k m g) (by omega)
theorem pure (x : α) : Cost (pure x : DM α) 0 := fun _ _ g => dep_le (g x) (by omega)
theorem bind {p : DM α} {f : α → DM β} (h : Cost p a) (g : ∀ x, Cost (f x) b) : Cost (p >>= f) (a + b) :=
  fun k m e => dep_le (h _ (b + m) fun x => g x k m e) (by omega)
theorem last {p : DM α} {f : α → β} (h : Cost p a) : Cost (p >>= fun x => Pure.pure (f x)) a := h.bind fun _ => pure _
theorem ite {p q : DM α} {c : Prop} [Decidable c] (h : Cost p a) (g : Cost q b) : Cost (if c then p else q) (if c then a else b) := by split <;> assumption
theorem need (c) : Cost (need c) 0 := fun k m g => by unfold ByteVerifier.need; split; exacts [dep_le (g _) (by omega), trivial]
theorem ask (z) : Cost (fun k => .ask z k) 1 := fun _ _ g => ⟨by omega, fun c => dep_le (g c) (by omega)⟩
theorem walk (l o) : Cost (fun k => walk k l o) l.length := fun _ _ g => dep_walk g l o
theorem sqz (st l x) : Cost (fun k => sqz st k l x) l.length := fun _ _ g => dep_sqz g l x
theorem leaf (lane id x w c) : Cost (fun k => leaf lane k id x w c) (max 1 ((w + 3) / 8)) := fun _ _ g =>
  dep_le (dep_walk (fun _ => g _) _ _) (by simp [colB])
theorem seek (z g) : ∀ n i, Cost (seek z g n i) n
  | 0, _, _, _, _ => trivial
  | n + 1, i, k, m, h => ⟨by omega, fun o => by
      dsimp only; split; exacts [dep_le (h _) (by omega), dep_le (seek z g n _ k m h) (by omega)]⟩
theorem list {f : ℕ → β → DM (ForInStep β)} {c : ℕ → ℕ} (h : ∀ i x, Cost (f i x) (c i)) : ∀ (l : List ℕ) x, Cost (forIn l x f) (l.map c).sum
  | [], x => pure x
  | i :: l, x => by
    rw [List.forIn_cons, List.map_cons, List.sum_cons]
    exact (h i x).bind fun | .done y => (pure y).le (Nat.zero_le _) | .yield y => list h l y
theorem loop {f : ℕ → β → DM (ForInStep β)} (c : ℕ → ℕ) (h : ∀ i x, Cost (f i x) (c i)) (x) : Cost (forIn [a:b] x f) (∑ i ∈ .range (b - a), c (a + i)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (list h _ x).le (le_of_eq ?_)
  have : ∀ n, ((List.range' a n).map c).sum = ∑ i ∈ .range n, c (a + i) := fun n => by
    induction n <;> simp [List.range'_concat, Finset.sum_range_succ, *]
  simpa [Std.Legacy.Range.size] using this _
end Cost
attribute [local irreducible] Cost
local macro "call " t:term : tactic => `(tactic| (apply Cost.bind; exact $t; intro))
variable (s : Sh)
/-- the calls of a round in which n nonces are tried -/
def roundCalls (r : Rs) (n : ℕ) : ℕ := 2 * r.k + n + (2 + 3 * ((r.n + 9) / 10))
theorem go_cost (d i m lo n) : Cost (go s d i m lo n) (roundCalls s.rounds[i]! n) :=
  ((Cost.walk ..).bind fun _ => (Cost.seek ..).bind fun _ => (Cost.sqz ..).bind fun _ => .pure _).le (by simp [roundCalls, Rs.blks, Rs.tags]; omega)
theorem jump_cost (d i st n) : Cost (jump s d i st) (roundCalls s.rounds[i]! n) :=
  ((Cost.sqz ..).bind fun _ => .pure _).le (by simp [roundCalls, Rs.tags])
/-- the calls for q columns of r rows in a tree of depth d -/
def treeCalls (q r d : ℕ) : ℕ := q * max 1 ((lanes r + 3) / 8) + d * q
theorem upd_cost (id d mt cap r ys q x col dg) : Cost (upd s id d mt cap (lanes r) ys (ByteVerifier.tab q x) col dg) (treeCalls q r d) := by
  unfold upd
  refine ((Cost.need _).bind fun _ => (Cost.loop _ (fun _ _ => (Cost.leaf ..).bind fun _ => .pure _) _).bind fun _ =>
    (Cost.loop _ (fun _ _ => (Cost.loop (fun _ => 0) (fun _ _ => ?_) _).bind fun _ => (Cost.loop _ (fun _ _ => (Cost.ask _).bind fun _ => .pure _) _).bind fun _ => .pure _) _).bind fun _ =>
    (Cost.loop (fun _ => 0) (fun _ _ => ?_) _).bind fun _ => (Cost.need _).bind fun _ => .pure _).le (by simp [treeCalls, ByteVerifier.tab])
  · dsimp only; split; exact .pure _; split <;> exact .pure _
  · dsimp only; split <;> exact .pure _
/-- the bits of a nonce that are not sent, in a round that sends nb bytes of it -/
def unsent (nb g : ℕ) : ℕ := if nb = 4 then 0 else if g < 15 then g - 3 else g - 18
def sentCalls (r : Rs) (nb : ℕ) : ℕ := roundCalls r (if nb = 0 then 32 <<< r.g else 2 ^ unsent nb r.g)
theorem one_le (r nb) : roundCalls r 1 ≤ sentCalls r nb := by
  unfold sentCalls roundCalls; gcongr; split; exacts [by rw [Nat.shiftLeft_eq]; exact Nat.succ_le_of_lt (by positivity), Nat.one_le_two_pow]
def decRound (i : ℕ) : ℕ := sentCalls s.rounds[i]! (if i = s.iZ + 2 ∨ i = s.iP + 5 - 1 then 4 else if s.iS ≤ i ∧ i < s.iP then 0 else nby s.rounds[i]!.g)
/-- a bound on the calls of dec -/
def decCalls : ℕ := ∑ i ∈ .range (s.iP + 5), decRound s i + treeCalls s.q s.RD s.d + treeCalls s.q2 s.rE s.d2 + treeCalls s.q2 s.rL s.d2
attribute [local irreducible] go jump upd ByteVerifier.need
theorem dec_cost (cid dump b) : Cost (dec s cid dump b) (decCalls s) := by
  unfold dec
  extract_lets n L1 L2 R len nb P f Q run
  have r : ∀ d i m, Cost (run d i m) (decRound s i) := fun d i m => by
    simp only [run, decRound, sentCalls, unsent, nb, n, R, List.getElem!_toArray, apply_ite (roundCalls _)]; exact .ite (go_cost ..) (go_cost ..)
  have j : ∀ d i st, Cost (jump s d i st) (decRound s i) := fun d i st => (jump_cost s d i st 1).le (one_le ..)
  clear_value run
  apply Cost.le
  · call .need _; call j ..; call .loop (decRound s) (fun _ _ => (r ..).last) _; call .need _; call r ..; call j ..; call r ..
    call upd_cost ..; call show Cost _ (decRound s 0) from (go_cost ..).le (one_le ..); call r ..
    call .loop (fun i => decRound s (s.iS + 1 + i)) (fun _ _ => (r ..).bind (b := 0) fun _ => (Cost.need _).last) _
    call r ..; call r ..; call r ..; call .loop (decRound s) (fun _ _ => (r ..).last) _
    call .loop (fun _ => 0) (fun _ _ => (Cost.need _).last) _; call upd_cost ..; exact (upd_cost ..).last
  obtain ⟨z, e⟩ : ∃ z, s.iZ = 2 + z := ⟨s.iZ - 2, by simp only [Sh.iZ]; omega⟩
  simp only [decCalls, n, Sh.iP, Sh.iS, e, show ∀ a, a + 5 - (a + 3) = 2 by omega, Finset.sum_range_add, Finset.sum_range_succ]
  simp [Nat.add_assoc]; omega
theorem go1_cost (d i m lo n) : Cost (go1 s d i m lo n) (roundCalls s.rounds1[i - 1]! n) :=
  ((Cost.walk ..).bind fun _ => (Cost.seek ..).bind fun _ => (Cost.sqz ..).last).le (by simp [roundCalls, Rs.blks, Rs.tags]; omega)
def dec1Round (i : ℕ) : ℕ := sentCalls s.rounds1[i - 1]! (if i = s.iZ + 2 then 4 else if s.iS ≤ i then 0 else nby s.rounds1[i - 1]!.g)
/-- a bound on the calls of dec1 -/
def dec1Calls : ℕ := ∑ i ∈ .range s.iP, dec1Round s i + treeCalls s.q s.RD s.d
attribute [local irreducible] go1
theorem dec1_cost (dump b) : Cost (dec1 s dump b) (dec1Calls s) := by
  unfold dec1
  extract_lets n L R f len nb P Q run
  have u : ∀ i : ℕ, R[i]! = s.rounds1[i - 1]! := fun i => by cases i <;> simp [R, dup]
  have r : ∀ d i m, Cost (run d i m) (dec1Round s i) := fun d i m => by
    simp only [run, dec1Round, sentCalls, unsent, nb, u, apply_ite (roundCalls _)]; exact .ite (go1_cost ..) (go1_cost ..)
  clear_value run
  apply Cost.le
  · call .need _; call show Cost _ (dec1Round s 0) from (Cost.sqz ..).le (le_trans (by simp [u, roundCalls, Rs.tags]) (one_le ..))
    call .loop (dec1Round s) (fun _ _ => (r ..).last) _; call .need _; call r ..; call .loop (dec1Round s) (fun _ _ => (r ..).last) _
    call .need _; call upd_cost ..; call r ..
    exact (Cost.loop (fun i => dec1Round s (s.iS + 1 + i)) (fun _ _ => (r ..).bind (b := 0) fun _ => (Cost.need _).last) _).last
  obtain ⟨z, e⟩ : ∃ z, s.iZ = 2 + z := ⟨s.iZ - 2, by simp only [Sh.iZ]; omega⟩
  simp only [dec1Calls, Sh.iP, Sh.iS, e, show ∀ a, a + 3 - (a + 1) = 2 by omega, Finset.sum_range_add, Finset.sum_range_succ]
  simp [Nat.add_assoc]; omega
theorem clip_dep : ∀ {p : OP (Option Rec)} {N n m}, p.Dep N → N ≤ n → N ≤ m → clip n p = clip m p
  | .ret _, _, _, _, _, _, _ => by rw [clip, clip]
  | .ask .., _ + 1, _ + 1, _ + 1, h, u, v => by
    rw [clip, clip]; congr; funext o; exact clip_dep (h.2 o) (by omega) (by omega)
/-- Above the bound on its calls, the cap does not change a decoder. -/
theorem clip_calls (cid dump w) {n} : (decCalls s ≤ 2 ^ 20 → decCalls s ≤ n → clip n (dec s cid dump w .ret) = decW s cid dump w) ∧
    (dec1Calls s ≤ 2 ^ 20 → dec1Calls s ≤ n → clip n (dec1 s dump w .ret) = decW1 s dump w) := by
  unfold decW decW1
  have a := dec_cost s cid dump w; have b := dec1_cost s dump w; unfold Cost at a b
  exact ⟨fun u v => clip_dep (a _ 0 fun _ => trivial) v u, fun u v => clip_dep (b _ 0 fun _ => trivial) v u⟩
theorem calls_shapes : (∀ s ∈ [fFast, fMid, fShort], decCalls s ≤ 2 ^ 17) ∧ dec1Calls { oOneTree with J2 := 1, mt2 := 1, pE := 364 } ≤ 2 ^ 17 := by decide +kernel
open LayoutChecks
attribute [local irreducible] parseF decCalls dec1Calls
/-- At the three shapes, on any wire and any answers, the decoder makes at most 2^17 calls: every cap from there on gives the same program. -/
theorem clip_count {l : List ℕ} {rows : ℕ} (hl : (l, rows) ∈ pageShapes) (b : ByteArray) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = rows) (cid w) {n} (e : 2 ^ 17 ≤ n) :
    let m : Img := ⟨l, b⟩; clip n (dec m.s cid b w .ret) = decW m.s cid b w := by
  intro m
  have : m.s ∈ [fFast, fMid, fShort] := by
    simp only [pageShapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl ⊢
    unfold Img.s shL; dsimp only [m]; rw [h.1, h.2]
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  have := calls_shapes.1 _ this
  exact (clip_calls _ cid b w).1 (by omega) (by omega)
/-- The same with one tree. -/
theorem clip_count1 (b : ByteArray) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = 328) (w) {n} (e : 2 ^ 17 ≤ n) :
    let m : Img := ⟨oneL [17,12,6533,19,364,4869,15,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,1,0,0,3], b⟩
    clip n (dec1 m.s b w .ret) = decW1 m.s b w := by
  intro m
  have : dec1Calls m.s ≤ 2 ^ 17 := by
    rw [show m.s = { oOneTree with J2 := 1, mt2 := 1, pE := 364 } by unfold Img.s shL; dsimp only [m]; rw [h.1, h.2]; rfl]; exact calls_shapes.2
  exact (clip_calls _ {} b w).2 (by omega) (by omega)
#print axioms clip_calls
#print axioms clip_count
#print axioms clip_count1
end CommitFirst.ByteVerifier.StepBounds
