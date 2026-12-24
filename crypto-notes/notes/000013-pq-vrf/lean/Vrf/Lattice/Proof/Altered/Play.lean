import Vrf.Lattice.Proof.Altered.Safe
import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Qrom.Counted
/-! # The game after step 6 around the tester, as one run and a verdict -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Core Vrf.Lattice.Streams Vrf.Math Secrecy Claims Qrom
open Quantum (Code Attacker)
open scoped ENNReal
variable (P : Params)

abbrev Forgery := Fin 1 × Input × Bytes
/-- The key, the proofs given and the simulator's notes. -/
abbrev St := Public P × List (Input × Option Bytes) × Notes P
abbrev Run := Prog (Bytes ⊕ Input) (Valued P)
def ask (p : Bytes) : Run P P.Stream := call (R := Valued P) (.inl p)
def secret (x : Input) : Run P (Option Bytes × Bytes) :=
  (fun w => (claimOf P (lift P w), digits P (lift P w))) <$> call (R := Valued P) (.inr x)
def host : (c : Bytes ⊕ Ask) → St P → Run P (Reply P c × St P)
  | .inl p, s => (·, s) <$> lookup (ask P) s.2.2 p
  | .inr (.output e), s => do pure (some (output (← ask P (hashIn P s.1.pk e.2 2 (← secret P e.2).2))), s)
  | .inr (.act (.prove _ x rnd)), s => (fun r => (r.1, s.1, (x, r.1.1) :: s.2.1, r.2)) <$>
      simProve (ask P) (fun x => Prod.fst <$> secret P x) s.1 x rnd s.2.2
  | .inr (.act (.corrupt _)), s => pure (none, s)
  | .inr (.peek e), _ => e.elim
def verdict (y : Forgery × St P) : Run P Prop := (fun v => v ≠ none ∧ (y.1.2.1, some y.1.2.2) ∉ y.2.2.1) <$>
  (verify P y.2.1.pk y.1.2.1 y.1.2.2).via (lookup (ask P) y.2.2.2)
variable [NeZero P.q]
def play : Code (Fin 1 → Bytes) (Reply P) Forgery Unit (Valued P) (Forgery × St P) :=
  ⟨St P, fun _ => (fun k => (fun _ => k.pk, k, [], [], [])) <$> left (uniformKey P), host P, fun a s => pure (a, s)⟩

variable {P}
theorem play_run (A : Player P Forgery) : (play P).run A () =
    left (uniformKey P) >>= fun k => (A fun _ => k.pk).serve (host P) (k, [], [], []) := by
  simp only [Code.run, play, bind_map_left, Prod.mk.eta, bind_pure]
section
omit [NeZero P.q]
variable {Q Q' Q'' α σ τ υ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem serve_join {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {h : (x : Q') → τ → Prog Q'' R'' (R' x × τ)}
    {j : (x : Q) → υ → Prog Q'' R'' (R x × υ)} (a : υ → σ) (b : υ → τ)
    (e : ∀ x u, (g x (a u)).serve h (b u) = (fun r => ((r.1, a r.2), b r.2)) <$> j x u) (p : Prog Q R α) (u : υ) :
    (p.serve g (a u)).serve h (b u) = (fun r => ((r.1, a r.2), b r.2)) <$> p.serve j u := by
  induction p generalizing u with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun c => ih c u)
  | ask x k ih =>
    rw [Prog.serve, Prog.serve, ← Prog.bind_eq, ← Prog.bind_eq, serve_seq, e, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 r.2
theorem serve_keeps (g : σ → (x : Q) → Prog Q' R' (R x)) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (e : ∀ x s, h x s = (·, s) <$> g s x) (p : Prog Q R α) (s : σ) : p.serve h s = (·, s) <$> p.via (g s) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => rw [Prog.serve, e, Prog.via, ← Prog.bind_eq, ← Prog.bind_eq, bind_map_left, _root_.map_bind]; exact bind_congr ih
theorem run_join {I J β γ κ : Type} (c : Code I R α I R' β) (c' : Code I R' β J R'' γ) (f : Prog Q'' R'' κ) {i : J} (pub : κ → I)
    (st : κ → υ) {j : (x : Q) → υ → Prog Q'' R'' (R x × υ)} (a : υ → c.σ) (b : υ → c'.σ) (fin : α × υ → Prog Q'' R'' γ)
    (first : c'.first i = (fun k => (pub k, b (st k))) <$> f) (first' : ∀ k, c.first (pub k) = pure (pub k, a (st k)))
    (e : ∀ x u, (c.host x (a u)).serve c'.host (b u) = (fun r => ((r.1, a r.2), b r.2)) <$> j x u)
    (last : ∀ r u, ((c.last r (a u)).serve c'.host (b u) >>= fun y => c'.last y.1 y.2) = fin (r, u)) (A : I → Prog Q R α) :
    c'.run (c.run A) i = f >>= fun k => (A (pub k)).serve j (st k) >>= fin := by
  rw [Code.run, first, bind_map_left]
  refine bind_congr fun k => ?_
  rw [Code.run, first', pure_bind, serve_seq, serve_join a b e, bind_map_left, LawfulMonad.bind_assoc]
  exact bind_congr fun r => last r.1 r.2
theorem serve_pass {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x : Q} (f : R x → α) (s : σ) :
    (f <$> call x).serve h s = (fun r => (f r.1, r.2)) <$> h x s := by rw [serve_map, serve_call]
end
theorem split (A : Player P Forgery) : (uniformCode P).run ((Step6.tester P).run A) () = (play P).run A () >>= verdict P := by
  refine (run_join (Step6.tester P) (uniformCode P) (left (uniformKey P)) (fun k _ => k.pk) (fun k => (k, [], [], []))
    (j := host P) (fun s => (s.1.pk, s.2.1)) (fun s => ((s.1, ()), s.2.2)) (verdict P) (Functor.map_map ..) (fun _ => rfl) ?_ ?_ A).trans ?_
  · rintro (p | e | (⟨i, x, rnd⟩ | i) | e) s
    · exact (serve_pass ..).trans ((Functor.map_map ..).trans (Eq.symm (by simp only [host, Functor.map_map]; rfl)))
    · refine (serve_pass ..).trans ?_
      simp only [host, _root_.map_bind, map_pure]
      exact (_root_.map_bind ..).trans (bind_congr fun _ => _root_.map_bind ..)
    · exact (serve_pass ..).trans ((Functor.map_map ..).trans (Eq.symm (by simp only [host, Functor.map_map]; rfl)))
    · rfl
    · exact e.elim
  · intro r u
    refine (congrArg (· >>= _) ((serve_map ..).trans (congrArg _ ((serve_via ..).trans
      (serve_keeps (fun (s : (uniformCode P).σ) x => lookup (ask P) s.2 x) _ (fun _ _ => serve_call ..) ..))))).trans ?_
    rw [Functor.map_map, bind_map_left]
    rfl
  · rw [play_run, LawfulMonad.bind_assoc]

/-! ## Counts -/
/-- The points of H(1, ·). -/
def mark (P : Params) : Bytes ⊕ Input → Bool := Sum.elim (kind P · = .hash 1) fun _ => false
omit [NeZero P.q] in
theorem pk_length (k : Public P) : k.pk.length = P.offset 7 := keyBytes_length ..
omit [NeZero P.q] in
theorem calls_foldlM {Q α β : Type} {R : Q → Type} {o} {f : β → α → Prog Q R β} (h : ∀ b a, (f b a).Calls o 0) (l : List α) (b : β) :
    (l.foldlM f b).Calls o 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact (h b a).bind (b := 0) ih
omit [NeZero P.q] in
theorem calls_untilBody {Q : Type} {R : Q → Type} {o} {f : ℕ → Prog Q R (Verdict P)} (h : ∀ a, (f a).Calls o 0) (l : List ℕ) :
    (untilBody f l).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind (b := 0) fun v => .ite trivial ih.map
omit [NeZero P.q] in
theorem calls_ask {k : Public P} {x t d} (h : t ≠ 1) : (ask P (hashIn P k.pk x t d)).Calls (mark P) 0 :=
  .call_zero (by simp [mark, kind_hash (pk_length k), h]) 0
omit [NeZero P.q] in
theorem calls_host (c s) (h : ¬ c.isLeft) : (host P c s).Calls (mark P) 0 := by
  have sec x : (secret P x).Calls (mark P) 0 := .map (.call_zero rfl 0)
  rcases c with p | e | (⟨i, x, rnd⟩ | i) | e
  · simp at h
  · exact (sec _).bind (b := 0) fun _ => (calls_ask (by decide)).bind (b := 0) fun _ => trivial
  · refine .map ?_
    unfold simProve; split
    · trivial
    refine (calls_ask (by decide)).bind (b := 0) fun _ => (sec _).map.bind (b := 0) fun c => ?_
    rcases c with _ | c
    · trivial
    dsimp only
    generalize List.range 4096 = tries
    refine (calls_untilBody (fun _ => .sample _ 0) _).bind (b := 0) fun r => (calls_foldlM (fun l v => ?_) _ _).bind (b := 0) fun _ => trivial
    cases v
    exacts [trivial, trivial, trivial, .map (.sample _ 0)]
  · trivial
  · exact e.elim
theorem calls_key : (left (R' := fun _ : Input => Value P) (uniformKey P)).Calls (mark P) 0 := by
  have s : (shared P).Calls (kind P · = .hash 1) (6 * 0) := .map (.each fun i => .call_zero (by simp only [kind_matrix]; rfl) 0)
  have k : (uniformKey P).Calls (kind P · = .hash 1) 0 := s.bind (b := 0) fun _ _ _ =>
    (Prog.Calls.call_zero (by simp only [kind_bind]; rfl) 0).bind (b := 0) fun _ _ => trivial
  exact Prog.Calls.via (k := 1) (o' := mark P) (fun x => (Prog.Calls.call (R := Valued P) (.inl x)).mono (by simp [mark])) k
instance : Nonempty (Public P) := ⟨⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0⟩, []⟩⟩
instance : Nonempty Input := ⟨⟨[], by simp⟩⟩
theorem counted_play {A : Attacker (Fin 1 → Bytes) _ (Reply P) Forgery} {q d h} (c : A.Caps Sum.isLeft 1 q d h) :
    Counted all (mark P) 1 q d h ((play P).run A.shadow ()) := by
  have := (enters _ _ _ _ A _ _ _ _ _ c).2 _ _ _ _ (play P) all (mark P) 1 0 0 0 () (fun x s hx => ?_)
    (spends_zero calls_key.map fun y _ => own_zero calls_host _ _) fun _ _ => trivial
  · simpa using this
  · obtain ⟨p, rfl⟩ := Sum.isLeft_iff.1 hx
    refine ⟨_, ?_, rfl⟩
    unfold lookup
    cases List.find? _ _
    exacts [⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, trivial]
end Vrf.Lattice.Altered
