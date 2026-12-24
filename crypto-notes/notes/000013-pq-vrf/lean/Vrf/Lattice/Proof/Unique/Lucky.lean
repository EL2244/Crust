import Vrf.Lattice.Proof.Unique.Search
import Vrf.Lattice.Proof.Unique.Cells
import Vrf.Lattice.Proof.Unique.Range
import Vrf.Lattice.Proof.Bytes.Keys
import Vrf.Lattice.Proof.Bytes.Hash
import Vrf.Lattice.Proof.Streams.Prefix
/-! # The lucky answers of Theorem 1 -/
noncomputable section
namespace Vrf.Lattice.UniqueProof
open Classical Common Common.Hop Function
open scoped ENNReal
variable {P : Params}

abbrev Body (P : Params) := Fin P.body → Fin 256
/-- The first message of a body and a claim. -/
def message (K : Head P) (K7 : Binding P) (b : Vec P.n6) (y : Body P) (claim : Bytes) : Bytes :=
  let r := (decode P.tables K (List.ofFn y)).1; firstMessage K7 b claim r.1 (fan K (low r.1) r.2.2)
/-- Rare matrices A_7 that are exceptions, and claims that are lies. Outside the exceptions, no lie has a difference that fits
and keeps its value cells. -/
structure Target (P : Params) where
  Bad : Head P → Mat 1 P.bind P.n6 → Prop
  Lie : Head P → Binding P → Vec P.n6 → Bytes → Prop
  share : ∀ K, Core.mass (unif P.Stream) {s | Bad K (Mat.draw 1 P.bind P.n6 P.q s)} ≤ 1 / 2 ^ P.T
  pins : ∀ K K7 b claim y y' j, ¬ Bad K K7.A → Clear P claim → let x := decoder P K y j; let x' := decoder P K y' j
    Odd (x.1 - x'.1) → Binding.Fits P.q P.Δ (K7.t 0) (K7.A 0) (x - x') →
    (∀ i, |valuePhase b claim x.1 x.2 i - valuePhase b claim x'.1 x'.2 i| < P.G * P.unit claim.length) → ¬ Lie K K7 b claim
variable (t : Target P)
/-- A first message with a lie answers one challenge at most. -/
theorem one_challenge (hP : P.Sized) {K : Head P} {K7 : Binding P} (tight : ¬ t.Bad K K7.A)
    {b y y' claim claim'} (ok : ClaimOk P claim) (ok' : ClaimOk P claim') (e : message K K7 b y claim = message K K7 b y' claim')
    (lie : t.Lie K K7 b claim) (j) : (decoder P K y j).1 % 2 = (decoder P K y' j).1 % 2 := by
  obtain ⟨-, h⟩ := message_parts hP ok.2.1 ok'.2.1 e
  exact by_contra fun odd => t.pins K K7 b claim y y' j tight ok.2.2 (by rw [Int.odd_iff]; omega) (fits_of (h j).1) (h j).2 lie

variable (g : Bytes → P.Stream)
def headAt (pk : Bytes) : Head P := .read P (sharedAt g) pk
def rowsAt (pk : Bytes) : Binding P := .read P (g (xofIn P 2 (pk.take (P.offset 6)))) pk
def vecAt (pk : Bytes) (x : Input) : Vec P.n6 := inputVec P (g (hashIn P pk x 0 []))
/-- The point asks for the challenge of the body `y` and a clear lie, under a key that is no exception. -/
def Aims (z : Bytes) (pk : Bytes) (y : Body P) : Prop := pk.length = P.offset 7 ∧ ∃ x claim, ClaimOk P claim ∧
  z = hashIn P pk x 1 (message (headAt g pk) (rowsAt g pk) (vecAt g pk x) y claim) ∧
  ¬ t.Bad (headAt g pk) (rowsAt g pk).A ∧ t.Lie (headAt g pk) (rowsAt g pk) (vecAt g pk x) claim
/-- An exception, or the one challenge that a lie can answer. -/
def Luck (z : Bytes) : Prop :=
  (∃ d, z = xofIn P 2 d ∧ t.Bad (headAt g d) (Mat.draw 1 P.bind P.n6 P.q (g z))) ∨
  ∃ pk y, Aims t g z pk y ∧ ∀ j, (decoder P (headAt g pk) y j).1 % 2 = challenge (g z) j
/-- The points of XOF(2, ·) and H(1, ·). -/
def mark (P : Params) (z : Bytes) : Bool := kind P z = .bind ∨ kind P z = .hash 1

variable {t g} {z : Bytes} {v : P.Stream}
theorem update_kind {_ : DecidableEq Bytes} {y : Bytes} (h : kind P y ≠ kind P z) : update g z v y = g y := update_of_ne (fun e => h (congrArg _ e)) ..
theorem headAt_update {_ : DecidableEq Bytes} (h : kind P z ≠ .matrix) : headAt (update g z v) = headAt g := funext fun pk =>
  congrArg (Head.read P · pk) (congrArg (Shared.draw P) (funext fun i => update_kind (by rw [kind_matrix]; exact h.symm)))
theorem Aims.kind {pk y} (h : Aims t g z pk y) : kind P z = .hash 1 := by
  obtain ⟨l, x, claim, -, rfl, -⟩ := h; exact kind_hash l ..
theorem Aims.update {_ : DecidableEq Bytes} {pk y} (h : Aims t (update g z v) z pk y) : Aims t g z pk y := by
  have k := h.kind
  obtain ⟨l, x, claim, h⟩ := h
  rw [headAt_update (by simp [k]), rowsAt, vecAt, update_kind (by simp [k]), update_kind (by simp [k, kind_hash l])] at h
  exact ⟨l, x, claim, h⟩
theorem Aims.parity (hP : P.Sized) {pk pk' y y'} (h : Aims t g z pk y) (h' : Aims t g z pk' y') (j) :
    (decoder P (headAt g pk) y j).1 % 2 = (decoder P (headAt g pk') y' j).1 % 2 := by
  obtain ⟨l, x, claim, ok, rfl, tight, lie⟩ := h
  obtain ⟨l', x', claim', ok', e, -⟩ := h'
  obtain ⟨rfl, rfl, -, e⟩ := (hashIn_inj (l.trans l'.symm)).1 e
  exact one_challenge t hP tight ok ok' e lie j
theorem challenge_share (hP : P.Sized) (w : Fin P.T → ℤ) :
    mean (unif P.Stream) (fun v => ind (challenge v = w)) ≤ .ofReal (1 / 2 ^ P.T) := by
  have hT : P.T ≤ 8 * P.stream := by have := hP.tests; have := hP.stream; omega
  rw [← mean_map (unif P.Stream) challenge (fun c => ind (c = w)),
    Streams.read_law (Streams.bitsSwap _ _) fun s c => funext (Streams.challenge_over hT s c), mean_map]
  refine (mean_unif_set {c : Fin P.T → Bool | (fun j => ((c j).toNat : ℤ)) = w} 1 ?_).trans (le_of_eq ?_)
  · refine Set.encard_le_one_iff.2 fun c c' e e' => funext fun j => ?_
    have := congrFun (e.trans e'.symm) j
    revert this; cases c j <;> cases c' j <;> simp
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
theorem rare (hP : P.Sized) : Qrom.Rare (fun _ => unif P.Stream) (mark P) (Luck t) (1 / 2 ^ P.T) := by
  refine ⟨fun g z h => ?_, fun g z => ?_⟩
  · rcases h with ⟨d, rfl, -⟩ | ⟨pk, y, h, -⟩
    exacts [by simp [mark], by simp [mark, h.kind]]
  by_cases b : ∃ d, z = xofIn P 2 d
  · obtain ⟨d, rfl⟩ := b
    refine (mean_ind_mono _ (E' := fun v => t.Bad (headAt g d) (Mat.draw 1 P.bind P.n6 P.q v))
      fun v _ h => ?_).trans ?_
    · rcases h with ⟨d', e, h⟩ | ⟨pk, y, h, -⟩
      · obtain ⟨-, rfl⟩ := xofIn_inj.1 e
        rwa [headAt_update (by simp), @update_self _ _ (_)] at h
      · simpa using h.kind
    · rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_ind]
      exact ENNReal.ofReal_le_ofReal (t.share _)
  by_cases a : ∃ pk y, Aims t g z pk y
  · obtain ⟨pk, y, a⟩ := a
    refine (mean_ind_mono _ fun v _ h => ?_).trans (challenge_share hP fun j => (decoder P (headAt g pk) y j).1 % 2)
    rcases h with ⟨d, e, -⟩ | ⟨pk', y', h, e⟩
    · exact (b ⟨d, e⟩).elim
    · rw [headAt_update (by simp [a.kind]), @update_self _ _ (_)] at e
      exact funext fun j => (e j).symm.trans (h.update.parity hP a j)
  · refine (mean_ind_mono _ (E' := fun _ => False) fun v _ h => ?_).trans (by simp)
    rcases h with ⟨d, e, -⟩ | ⟨pk', y', h, -⟩
    exacts [b ⟨d, e⟩, a ⟨_, _, h.update⟩]

/-! ## The check: the verifier's calls, once each -/
def bodyOf (P : Params) (proof : Bytes) : Body P := fun i => proof.getD i 0
theorem ofFn_bodyOf {proof : Bytes} (h : P.body ≤ proof.length) : List.ofFn (bodyOf P proof) = proof.take P.body :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    simp only [List.length_ofFn] at h1
    simp [bodyOf, List.getElem?_eq_getElem (h1.trans_le h)]
/-- The challenge is answered, and the claim is a clear lie. -/
def check (t : Target P) (c : Bytes × Input × Bytes) : Hashing P Prop :=
  if c.1.length = P.offset 7 ∧ ClaimOk P (c.2.2.drop P.body) then do
    let K := Head.read P (← shared P) c.1
    let K7 := Binding.read P (← xof P 2 (c.1.take (P.offset 6))) c.1
    let b := inputVec P (← hash P c.1 c.2.1 0 [])
    let s ← hash P c.1 c.2.1 1 (message K K7 b (bodyOf P c.2.2) (c.2.2.drop P.body))
    pure ((∀ j, (decoder P K (bodyOf P c.2.2) j).1 % 2 = challenge s j) ∧ t.Lie K K7 b (c.2.2.drop P.body))
  else pure False
theorem noDraw_shared : NoDraw (shared P) := noDraw_map _ (noDraw_each fun _ => noDraw_call _)
theorem eval_shared : eval g (shared P) = sharedAt g := by rw [shared, eval_map, eval_each]; rfl
theorem noDraw_check (c) : NoDraw (check t c) := by
  unfold check; split_ifs
  exacts [noDraw_bind noDraw_shared fun _ _ _ _ => trivial, trivial]
theorem calls_check (c) : (check t c).Calls (mark P) 2 := by
  unfold check; split_ifs with h
  · have s : (shared P).Calls (mark P) (6 * 0) := .map (.each fun i => .call_zero (by simp only [mark, kind_matrix]; rfl) 0)
    have b : (hash P c.1 c.2.1 0 []).Calls (mark P) 0 := .call_zero (by simp [mark, kind_hash h.1]) 0
    exact s.bind (b := 1 + (0 + (1 + 0))) fun _ => (Prog.Calls.call_one _).bind fun _ => b.bind fun _ =>
      (Prog.Calls.call_one _).bind fun _ => .pure _ 0
  · trivial
theorem found (g : Bytes → P.Stream) (c) (h : eval g (check t c)) : ∃ z ∈ asked g (check t c), Luck t g z := by
  unfold check at h ⊢; split_ifs at h ⊢ with ok
  · simp only [eval_bind, asked_bind, xof, hash, eval_call, asked_call, eval_pure, eval_shared, List.mem_append,
      List.mem_singleton] at h ⊢
    by_cases e : t.Bad (headAt g c.1) (rowsAt g c.1).A
    · exact ⟨_, .inl (.inr rfl), .inl ⟨_, rfl, by rw [headAt, Head.read_take]; exact e⟩⟩
    · exact ⟨_, .inl (.inl (.inl (.inr rfl))), .inr ⟨c.1, _, ⟨ok.1, _, _, ok.2, rfl, e, h.2⟩, h.1⟩⟩
  · exact h.elim
/-- An accepted claim whose output makes it a lie passes the check. -/
theorem passes {pk x proof} (h : eval g (verify P pk x proof) ≠ none)
    (lie : eval g (verify P pk x proof) = some (output (g (hashIn P pk x 2 (digits P (centres P (proof.drop P.body)))))) →
      t.Lie (headAt g pk) (rowsAt g pk) (vecAt g pk x) (proof.drop P.body)) : eval g (check t (pk, x, proof)) := by
  unfold verify at h lie
  dsimp only at h lie
  split_ifs at h lie with ok
  · have l : P.body ≤ proof.length := by have := ok.2.1; rw [List.length_drop] at this; omega
    simp only [check, ok.1.1, ok.2, and_self, if_true, eval_bind, xof, hash, eval_call, eval_pure, eval_shared, message, decoder,
      ofFn_bodyOf l] at h lie ⊢
    generalize decode P.tables (Head.read P (sharedAt g) pk) (proof.take P.body) = r at h lie ⊢
    obtain ⟨⟨c, z₀, z⟩, M⟩ := r
    dsimp only at h lie ⊢
    split_ifs at h lie
    · simp only [eval_bind, eval_call] at h lie
      have e := by_contra fun e => h (congrArg (Hop.eval g) (if_neg e))
      refine ⟨e, lie ((congrArg (Hop.eval g) (if_pos e)).trans ?_)⟩
      simp only [out, hash, eval_map, eval_call]
    · exact (h rfl).elim
  · exact (h rfl).elim
theorem length_of_accepts {pk x proof} (h : eval g (verify P pk x proof) ≠ none) : pk.length = P.offset 7 :=
  by_contra fun l => h (congrArg (Hop.eval g) (if_neg fun ok => l ok.1.1))
/-- A game that is won only if one of `l` claims passes the check. Only calls of XOF(2, ·) and H(1, ·) count. -/
theorem target_le {α : Type} (hP : P.Sized) (t : Target P) {p : Hashing P α} {j q d h l : ℕ}
    (cp : Qrom.Counted Qrom.all (mark P) j q d h p) (game : α → Hashing P Prop) (claims : α → List (Bytes × Input × Bytes))
    (wins : ∀ g, ∀ y ∈ (fixed g p).support, True ∈ (fixed g (game y)).support →
      ∃ c ∈ (claims y).take l, Hop.eval g (check t c)) :
    (rom P).Pr (p >>= game) ≤ Core.work (j * q) d (h + 2 * l) / 2 ^ P.T := by
  have := search (n := 2) (l := l) (by positivity) (rare hP) cp game claims (check t) noDraw_check calls_check found wins
  rwa [mul_one_div, Nat.cast_ofNat] at this
theorem true_mem {p : Hashing P Prop} (h : NoDraw p) (w : True ∈ (fixed g p).support) : Hop.eval g p := by
  rw [fixed_eval g h, PMF.support_pure] at w
  exact of_eq_true (Set.mem_singleton_iff.1 w).symm
end Vrf.Lattice.UniqueProof
