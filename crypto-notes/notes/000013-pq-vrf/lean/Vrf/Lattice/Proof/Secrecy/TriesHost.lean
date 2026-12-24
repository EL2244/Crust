import Vrf.Lattice.Proof.Secrecy.KeyLaw
import Vrf.Lattice.Proof.Secrecy.TriesBase
import Vrf.Lattice.Proof.Claims
/-! # The simulated game as one host around the player, and the attempts of one request -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Count
open Classical Common Vrf.Core Vrf.Lattice.Streams Qrom
open scoped ENNReal
variable {P : Params}

abbrev Both (P : Params) : Bytes ⊕ Bytes → Type := Two (fun _ => P.Stream) fun _ => P.Stream
abbrev Set' (P : Params) := List (Bytes × P.Stream) × ℕ
abbrev St (P : Params) := (Key P × Memo P) × Set' P
abbrev att (r : Walk.Request P) (_ : Seed) (_ : ℕ) : Prog (Calls P) (Answers P) (Verdict P) := call (R := Answers P) (.attempt r)
abbrev low : (c : Calls P) → Set' P → Prog _ (Both P) (Answers P c × Set' P) := Aborts.host fun r => Walk.simulate r.2
def high (x : Bytes ⊕ Ask) (s : Key P × Memo P) : Prog _ (Answers P) (Reply P x × Key P × Memo P) :=
  (honest (route P) att true (pure s.1)).host x s
def joint (x : Bytes ⊕ Ask) (u : St P) : Prog _ (Both P) (Reply P x × St P) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (high x u.1).serve low u.2
theorem serve_outside (D : Player P Prop) (k : Key P) : (outside P D k).serve low ([], 0) =
    (fun r => (r.1, r.2.2)) <$> (D fun _ => k.1.pk).serve joint ((k, []), [], 0) := by
  have e : (honest (route P) att true (pure k)).host = high := by
    funext x s; rcases x with _ | _ | (_ | _) | e <;> rfl
  have e' : outside P D k = (D fun _ => k.1.pk).serve high (k, []) >>= fun r => pure r.1 := by rw [← e]; rfl
  rw [e', bind_pure_comp, serve_map, serve_serve_pair, Functor.map_map]; rfl

theorem map_seq {Q α β γ : Type} {R : Q → Type} (f : β → γ) (p : Prog Q R α) (g : α → Prog Q R β) :
    f <$> (p >>= g) = p >>= fun a => f <$> g a := map_bind f p g
abbrev ask (p : Bytes) : Prog _ (Both P) P.Stream := call (R := Both P) (.inl p)
def look (l : List (Bytes × P.Stream)) (p : Bytes) : Prog _ (Both P) P.Stream :=
  if kind P p = .hash 1 then (l.find? (·.1 = p)).elim (call (R := Both P) (.inr p)) fun e => pure e.2 else ask p
theorem serve_route (p : Bytes) (t : Set' P) : (route P p).serve low t = (·, t) <$> look t.1 p := by
  unfold route look; split
  · refine (serve_call ..).trans ?_; simp only [Aborts.host]; congr!
  · exact (serve_call ..).trans rfl
theorem serve_hash (k : Public P) (x : Input) {i : Fin 256} (hi : i ≠ 1) (d : Bytes) (t : Set' P) :
    (route P (hashIn P k.pk x i d)).serve low t = (·, t) <$> ask (hashIn P k.pk x i d) := by
  rw [serve_route, look, kind_hash (pk_length k), if_neg (by simpa using hi)]
theorem joint_hash (p : Bytes) (u : St P) : joint (.inl p) u = (·, u) <$> look u.2.1 p := by
  show _ <$> ((·, u.1) <$> route P p).serve low u.2 = _
  rw [serve_map, serve_route]; simp only [Functor.map_map]
abbrev zero (k : Key P) (x : Input) : Bytes := hashIn P k.1.pk x 0 []
theorem joint_output (e : Fin 1 × Input) (u : St P) : joint (.inr (.output e)) u = (·, u) <$> (ask (zero u.1.1 e.2) >>= fun σ =>
    (some <| output ·) <$> ask (hashIn P u.1.1.1.pk e.2 2 (digits P (dot P (inputVec P σ) u.1.1.2.k)))) := by
  simp only [joint, high, honest, serve_seq, serve_hash _ _ (show (0 : Fin 256) ≠ 1 by decide), serve_hash _ _ (show (2 : Fin 256) ≠ 1 by decide),
    serve_map, bind_map_left, bind_pure_comp, Functor.map_map]
  rfl
abbrev request (k : Key P) (x : Input) (b : Vec P.n6) (c : Bytes) : Walk.Request P := (k.2, ⟨k.1.K, k.1.K7, k.1.pk, x, b, c⟩)
/-- A request that is not noted yet, once b is read. -/
def fresh (u : St P) (x : Input) (rnd : Seed) (b : Vec P.n6) : Prog _ (Both P) ((Option Bytes × Leak P) × St P) :=
  let note (a : Option Bytes × Leak P) (t : Set' P) : (Option Bytes × Leak P) × St P := (a, (u.1.1, ((x, rnd), a) :: u.1.2), t)
  match claimOf P (dot P b u.1.1.2.k) with
  | none => pure (note (none, u.1.1.1.repeats, none, []) u.2)
  | some c => (fun r => note (r.1.1.map (· ++ c), u.1.1.1.repeats, some c, r.1.2) r.2) <$>
      (untilBody (att (request u.1.1 x b c) rnd) (List.range 4096)).serve low u.2
theorem joint_prove (i : Fin 1) (x : Input) (rnd : Seed) (u : St P) : (∃ a, joint (.inr (.act (.prove i x rnd))) u = pure (a, u)) ∨
    joint (.inr (.act (.prove i x rnd))) u = ask (zero u.1.1 x) >>= fun σ => fresh u x rnd (inputVec P σ) := by
  simp only [joint, high, honest, if_true]
  cases u.1.2.find? (·.1 = (x, rnd)) with
  | some e => exact .inl ⟨e.2, rfl⟩
  | none =>
    refine .inr ?_
    simp only [proveBy, serve_map, serve_seq, serve_hash _ _ (show (0 : Fin 256) ≠ 1 by decide), bind_map_left, Functor.map_map]
    refine (map_seq ..).trans (congrArg _ (funext fun σ => ?_))
    unfold fresh
    cases claimOf P (dot P (inputVec P σ) u.1.1.2.k) with
    | none => rfl
    | some c => simp only [bind_pure_comp, Functor.map_map, serve_map]

/-! ## The attempts of one request -/
theorem verdicts (u : Walk.Known P) (φ : Verdict P → ℝ≥0∞) :
    mean (Walk.simulate u) (φ ·.1) = mean ((ends P).map (judge u.K u.K7 u.b u.claim)) φ := by
  simp only [Walk.simulate, mean_bind', mean_pure', mean_const, mean_map]; rfl
theorem until_mean (g : Qrom.Table (Both P)) (r : Walk.Request P) (rnd : Seed) {R : ℝ≥0∞} (l : List ℕ) (t : Set' P) :
    let M := mean (fixed g ((untilBody (att r rnd) l).serve low t)) fun y => (y.2.2 : ℝ≥0∞)
    M ≤ t.2 + l.length ∧ (1 ≤ mean (Walk.simulate r.2) (fun v => ind v.1.body.isSome) * R → M ≤ t.2 + R) := by
  induction l generalizing t with
  | nil => exact ⟨(mean_pure _ _).le.trans le_self_add, fun _ => (mean_pure _ _).le.trans le_self_add⟩
  | cons a l ih =>
    intro M
    have key (C : ℝ≥0∞) (h : ∀ t, mean (fixed g ((untilBody (att r rnd) l).serve low t)) (fun y => (y.2.2 : ℝ≥0∞)) ≤ t.2 + C) :
        M ≤ t.2 + 1 + mean (Walk.simulate r.2) (fun v => ind (¬ v.1.body.isSome)) * C := by
      simp only [M, untilBody, serve_seq, serve_call, Aborts.host, bind_map_left, fixed_seq, mean_bind]
      rw [show fixed g (sample (Walk.simulate r.2)) = Walk.simulate r.2 from PMF.bind_pure _, ← mean_mul_const,
        ← mean_const (Walk.simulate r.2) (t.2 + 1), ← mean_add]
      refine mean_mono _ fun v _ => ?_
      split_ifs with b
      · exact (mean_pure _ _).le.trans (by simp)
      · rw [serve_map, fixed_fmap, mean_map, ind_pos b, one_mul]
        exact (h _).trans (by simp)
    refine ⟨(key _ fun t => (ih t).1).trans ?_, fun h => (key R fun t => (ih t).2 h).trans ?_⟩
    · rw [List.length_cons, Nat.cast_add, add_comm (l.length : ℝ≥0∞), ← add_assoc, Nat.cast_one]
      gcongr
      exact mul_le_of_le_one_left' (mean_ind_le_one _ _)
    · rw [add_assoc]; gcongr
      calc _ ≤ mean (Walk.simulate r.2) (fun v => ind v.1.body.isSome) * R +
            mean (Walk.simulate r.2) (fun v => ind (¬ v.1.body.isSome)) * R := by gcongr
        _ = R := by rw [← add_mul, mean_ind_add_not, one_mul]
theorem until_calls {o : Bytes ⊕ Bytes → Bool} (r : Walk.Request P) (rnd : Seed) (l : List ℕ) (t : Set' P) :
    ((untilBody (att r rnd) l).serve low t).Calls o 0 := by
  induction l generalizing t with
  | nil => trivial
  | cons a l ih =>
    simp only [untilBody, serve_seq, serve_call, Aborts.host, bind_map_left]
    refine Prog.Calls.sample_bind fun v => ?_
    split_ifs
    · trivial
    · rw [serve_map]; exact (ih _).map
end Vrf.Lattice.Secrecy.Count
