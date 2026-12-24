import Vrf.Transparency.Quantum.Statement.Tested
import Vrf.Vole.Proof.Quantum.Lifts
/-! Players that ask for each statement once, and counts under a host. -/
noncomputable section
namespace Vrf.Transparency.Post.Ctr
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Vrf.Vole
variable {G G' Z Z' S S' P P' σ α β : Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type} {V' : Z' → Type}

/-- No statement of `l` is requested, and none twice. `T` holds at the end. -/
def Once (T : α → List S → Prop) : Asker RG V S Unit P α → List S → Prop
  | .ret a, l => T a l
  | .draw _ k, l => ∀ b, Once T (k b) l
  | .ask (.prove s _) k, l => s ∉ l ∧ ∀ r, Once T (k r) (s :: l)
  | .ask (.other _) k, l | .ask (.hash _) k, l => ∀ r, Once T (k r) l
theorem Once.bind {T T'} {p : Asker RG V S Unit P α} {f : α → Asker RG V S Unit P β} {l} (h : Once T p l)
    (h' : ∀ a l, T a l → Once T' (f a) l) : Once T' (p >>= f) l := by
  induction p generalizing l with
  | ret a => exact h' a l h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x; exacts [fun r => ih r (h r), fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Once.map {T T'} {p : Asker RG V S Unit P α} {f : α → β} {l} (h : Once T p l) (h' : ∀ a l, T a l → T' (f a) l) :
    Once T' (f <$> p) l := h.bind h'
theorem Once.remember {T} {p : Asker RG V S Unit P α} {c : List (S × Option P)} (h : Once T p (c.map (·.1))) :
    Prod.fst <$> p.serve remember c = p := by
  induction p generalizing c with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x k ih =>
    cases x with
    | prove s u =>
      have : c.find? (fun y => decide (y.1 = s)) = none := List.find?_eq_none.2 fun y hy e => h.1 (List.mem_map.2 ⟨y, hy, by simpa using e⟩)
      rw [Prog.ask_eq, serve_seq, serve_call, Vole.remember, this]
      simp only [Option.elim_none, _root_.map_bind, bind_map_left]
      exact bind_congr fun r => ih r (c := (s, r) :: c) (h.2 r)
    | _ =>
      rw [Prog.ask_eq, serve_seq, serve_call, Vole.remember]
      · simp only [_root_.map_bind, bind_map_left]; exact bind_congr fun r => ih r (h r)
      · nofun
theorem once_remember (p : Asker RG V S Unit P α) (c : List (S × Option P)) (l) (hl : l ⊆ c.map (·.1)) :
    Once (fun _ _ => True) (p.serve remember c) l := by
  induction p generalizing c l with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b c l hl
  | ask x k ih =>
    cases x with
    | prove s u =>
      rw [Prog.ask_eq, serve_seq, serve_call, Vole.remember]
      cases e : c.find? fun y => decide (y.1 = s) with
      | some y => exact ih _ c l hl
      | none =>
        refine ⟨fun m => ?_, fun r => ih r ((s, r) :: c) _ (List.cons_subset_cons _ hl)⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hl m)
        simpa using List.find?_eq_none.1 e y hy
    | _ => exact fun r => ih r c l hl
/-- A host that passes each request on at most once, under a one-to-one name. -/
theorem Once.serve {T} {p : Asker RG V S Unit P α} {l} (hp : Once T p l) (back : S' → S)
    {h : (c : Ask G Z S Unit) → σ → Asker RG' V' S' Unit P' (c.Reply RG V P × σ)}
    (hh : ∀ c u l', Once (fun _ m => m = l') (h c u) l' ∨
      ∃ t, c = .prove (back t) () ∧ (t ∉ l' → Once (fun _ m => m = t :: l') (h c u) l')) {l'} (i : l'.map back ⊆ l) (u) :
    Once (fun _ _ => True) (p.serve h u) l' := by
  induction p generalizing l l' u with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (hp b) i u
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call]
    rcases hh x u l' with e | ⟨t, rfl, e⟩
    · refine e.bind ?_
      rintro r _ rfl
      cases x; exacts [ih _ (hp _) i _, ih _ (hp _) i _, ih _ (hp.2 _) (fun _ m => List.mem_cons_of_mem _ (i m)) _]
    · refine (e fun m => hp.1 (i (List.mem_map_of_mem m))).bind ?_
      rintro r _ rfl
      exact ih _ (l' := t :: l') (hp.2 _) (List.cons_subset_cons _ i) _
theorem once_via {Q : Type} {R : Q → Type} (p : Prog Q R α) {f : (x : Q) → Asker RG V S Unit P (R x)} {l}
    (hf : ∀ x, Once (fun _ m => m = l) (f x) l) : Once (fun _ m => m = l) (p.via f) l := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ d k ih => exact fun b => ih b
  | hc x k ih => rw [via_bind, via_call]; exact (hf x).bind fun r _ e => e ▸ ih r
theorem kept_once {keep : Bool} {p : Asker RG V S Unit P α} (h : keep → Once (fun _ _ => True) p []) : kept keep p = p := by
  cases keep; rfl; exact (h rfl).remember (c := [])
theorem once_kept (p : Asker RG V S Unit P α) : Once (fun _ _ => True) (kept true p) [] :=
  (once_remember p [] [] fun _ => id).map fun _ _ _ => trivial

def orc : Ask G Z S Unit → Bool | .prove .. => false | _ => true
def hsh : Ask G Z S Unit → Bool | .hash _ => true | _ => false
def prv : Ask G Z S Unit → Bool | .prove .. => true | _ => false
theorem plays_iff {p : Asker RG V S Unit P α} {q d h n : ℕ} : Vole.Plays 1 q d h n p ↔ Counted orc hsh 1 q d h p ∧ Law.Calls prv p n := by
  unfold Vole.Plays
  congr! with c c c <;> cases c <;> rfl
/-- A host that answers oracle calls from one oracle call, and a request from `k` of them and one request. -/
theorem plays_serve [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] {p : Asker RG V S Unit P α} {q d h n k : ℕ} (hp : Vole.Plays 1 q d h n p)
    {host : (c : Ask G Z S Unit) → σ → Asker RG' V' S' Unit P' (c.Reply RG V P × σ)}
    (ho : ∀ c u, orc c → ∃ f, Reads orc hsh f (if hsh c then 1 else 0) ∧ host c u = (·, u) <$> f)
    (hk : ∀ s u, Law.Calls hsh (host (.prove s ()) u) k ∧ Law.Calls prv (host (.prove s ()) u) 1) (u : σ) :
    Vole.Plays 1 q d (h + n * k) n (Prod.fst <$> p.serve host u) := by
  rw [plays_iff] at hp ⊢
  have ne : ∀ c : Ask G Z S Unit, Nonempty (c.Reply RG V P) := fun c => by cases c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 p hp.1
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), u), host, fun a _ => pure a⟩ _ _ _ _
    1 q d h 1 0 (k * n) 0 played ho
    (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => (hk s l).1
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + k * n + 0 + 1 * h = h + n * k by ring] at this
  refine ⟨this, lawCalls_map _ (calls_serve_le (fun c l => ?_) hp.2 _)⟩
  have z {β} (f : Asker RG' V' S' Unit P' β) j (r : Reads orc hsh f j) : Law.Calls prv f 0 := by
    induction f generalizing j with
    | ret _ => trivial
    | draw => exact r.elim
    | ask x f ih =>
      refine ⟨?_, fun v => lawCalls_mono (ih v _ (r.2.2 v)) (Nat.zero_le _)⟩
      cases x; exacts [le_rfl, le_rfl, by cases r.1]
  cases c with
  | prove s _ => exact (hk s l).2
  | other g => obtain ⟨f, r, e⟩ := ho (.other g) l rfl; rw [e]; exact lawCalls_map _ (z f _ r)
  | hash g => obtain ⟨f, r, e⟩ := ho (.hash g) l rfl; rw [e]; exact lawCalls_map _ (z f _ r)
theorem reads_call (c : Ask G Z S Unit) (h : orc c) : Reads orc hsh (call (R := Ask.Reply RG V P) c) (if hsh c then 1 else 0) :=
  ⟨h, by cases hsh c <;> simp, fun _ => trivial⟩
theorem plays_kept [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] {p : Asker RG V S Unit P α} {q d h n : ℕ} (hp : Vole.Plays 1 q d h n p) (keep) :
    Vole.Plays 1 q d h n (kept keep p) := by
  cases keep; exact hp
  refine plays_serve (k := 0) hp (fun
    | .other g, u, _ => ⟨_, reads_call (.other g) rfl, rfl⟩
    | .hash z, u, _ => ⟨_, reads_call (.hash z) rfl, rfl⟩) (fun s u => ?_) []
  rw [Vole.remember]
  cases u.find? _
  exacts [⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, ⟨trivial, trivial⟩]
end Vrf.Transparency.Post.Ctr
