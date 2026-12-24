import Vrf.Symmetric.Crate.Proof.Desk
import Vrf.Vole.AesHide.Proof.Quantum.PaddedCounts
/-! # The counts of the player and of the predictor -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk Quantum
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
variable {In : Type} {u : Setting} {α β : Type}

theorem spends_of {G : Type} {RG : G → Type} {o : G → Bool} {p : Prog G RG α} {n : ℕ} {P : α → Prop} (h : Law.Calls o p n) (e : ∀ a, P a) :
    Law.Spends o p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact e a
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem counted_eq {G : Type} {RG : G → Type} {a o : G → Bool} {k q d h q' d' h' : ℕ} {p : Prog G RG α} (c : Counted a o k q d h p)
    (e₁ : q = q') (e₂ : d = d') (e₃ : h = h') : Counted a o k q' d' h' p := e₁ ▸ e₂ ▸ e₃ ▸ c
theorem serve_with {Q G J σ : Type} {R : Q → Type} {RG : G → Type} (h : J → (x : Q) → σ → Prog G RG (R x × σ)) (y : J) (p : Prog Q R α) (s) :
    p.serve (fun c (s : J × σ) => (fun r => (r.1, s.1, r.2)) <$> h s.1 c s.2) (y, s) = (fun r => (r.1, y, r.2)) <$> p.serve (h y) s := by
  induction p generalizing s with
  | ret => rfl
  | draw ω k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => simp only [Prog.serve, ← bind_eq, bind_map_left, ih]; exact (_root_.map_bind ..).symm
variable {A : Foe In u} {q d h n : ℕ} (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n)
abbrev opening : Oracle In u ⊕ In ⊕ In × Block → Bool | .inr (.inl _) => true | _ => false
include hA hn
theorem calls_open (pk t) : Law.Calls opening (watched pk t A) n := by
  have := watched_budget hA hn (p := opening) (x := 0) (y := 0) (z := 1) (by omega) (by omega)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) pk t
  exact calls_of_budget (by simpa using this) _
theorem counted_around {G J σ : Type} {RG : G → Type} [Nonempty β] {a' o' : G → Bool} {p : _ → Bool} {x y : ℕ} (x1 : x ≤ 1) (y1 : y ≤ 1)
    (hx : ∀ g, (p (.inr (.inr g))).toNat ≤ x) (hy : ∀ c, (p (.inl c)).toNat ≤ y) (hz : ∀ c, p (.inr (.inl c)) = false)
    (first : Prog G RG J) (i : J → PK × Own In) (H : J → (c : _) → σ → Prog G RG (Inner In u c × σ)) (s₀ : σ)
    (last : J → List (In × Block) × σ → Prog G RG β) {k n₁ w : ℕ} (h₁ : Law.Calls o' first n₁)
    (h₂ : ∀ j c s, wideI c → ∃ f, Reads a' o' f (if p c then k else 0) ∧ H j c s = (·, s) <$> f)
    (h₃ : ∀ j c s, Law.Calls o' (H j (.inr (.inl c)) s) w) (h₄ : ∀ j r, Law.Calls o' (last j r) 0) :
    Counted a' o' k ((2 * x + y) * q) ((2 * x + y) * d) (n₁ + w * n + k * ((x + y) * h))
      (first >>= fun j => (watched (i j).1 (i j).2 A).serve (H j) s₀ >>= last j) := by
  have ne : ∀ c, Nonempty (Inner In u c) := fun c => by
    rcases c with (c | c) | (c | c)
    · rcases c with c | c; cases c <;> infer_instance
      infer_instance
    · infer_instance
    · exact ⟨⟨⟨0, c, 0, 0, 0, ()⟩, none⟩⟩
    · infer_instance
  have played := (playing.1 (PK × Own In) _ _ _ wideI p 1 _ _ _).2.1 ⟨flagged A.S, Unrolled.beside unflag 0 A.start, fun y =>
    watching (front y.2) (guess y.1) (fun g => call (R := Inner In u) (.inr (.inr g))) (A.tree fun _ => y.1) []⟩
    ((Unrolled.mass_beside unflag 0 A.start).trans hA.1) fun y =>
      watched_budget hA hn (z := 0) x1 y1 hx hy (fun c => by rw [hz]; rfl) y.1 y.2
  have := playing.2.1 _ Unit _ _ _ β _ _ _ ⟨J × σ, fun _ => (fun j => (i j, j, s₀)) <$> first,
    fun c s => (fun r => (r.1, s.1, r.2)) <$> H s.1 c s.2, fun a s => last s.1 (a, s.2)⟩ _ _ a' o' 1 _ _ _ k n₁ (w * n) 0 played
    (fun c s hc => by obtain ⟨f, a, b⟩ := h₂ s.1 c s.2 hc; exact ⟨f, a, by simp only [b, Functor.map_map]⟩)
    (fun _ => spends_of (lawCalls_map _ h₁) fun y => Lifting.own_of_calls (m := opening)
      (by rintro (c | c | c) hc <;> first | rfl | exact (hc rfl).elim)
      (by rintro (c | c | c) s hc; exacts [(hc rfl).elim, lawCalls_map _ (h₃ ..), (hc rfl).elim]) (calls_open hA hn ..) _) fun _ _ => h₄ ..
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  simp only [Code.run, bind_map_left, serve_with, one_mul, zero_mul, add_zero] at this
  exact this
variable [Fintype In] [Fintype (St In)]
theorem plays_player (m k s) : Vole.Plays (St := St In) 1 q d (h + 1280) n (player m k A s) := by
  have up {α} {o : _ → Bool} {m : Oracle In u → Bool} (ho : ∀ c, Law.Calls o (lifts c) (1 * (m c).toNat))
      {p : World (Ans expand In) (V (params In u)) α} {j} (c : Law.Calls m p j) : Law.Calls o (p.via lifts) j :=
    lawCalls_mono (Hop.calls_via (k := 1) c ho) (by omega)
  have ver {o : Ask (Hash In) (Z (params In u)) (St In) Unit → Bool} (ho : ∀ g, o (.other g) = false) (pk r) : Law.Calls o (verdict (In := In) (u := u) m k pk r) 0 := by
    unfold verdict
    induction r.1.take m with
    | nil => trivial
    | cons g G ih => exact ⟨by rw [ho]; rfl, fun v => lawCalls_mono (lawCalls_map (fun w => (g.1 ∉ r.2 ∧ fn k v = g.2) ∨ w) ih) (by simp)⟩
  let first : Asking In u ((PK × Own In) × Data) := do
    let y ← (commits k s).via lifts; let d ← ((frameOf In u).read y.1).via lifts; let t ← sample (unif (Own In)); pure ((y.1, t), d)
  have e : player m k A s = first >>= fun j => (watched j.1.1 j.1.2 A).serve (desk k j.1.1 j.2) [] >>= verdict m k j.1.1 := by
    simp only [player, first, finder, LawfulMonad.bind_assoc, pure_bind]
  have f {o : _ → Bool} (j : Bool) (ho : ∀ c, Law.Calls o (lifts c) (1 * (Sum.elim (fun _ => false) (fun _ => j) c).toNat)) :
      Law.Calls o first (640 * j.toNat + (640 * j.toNat + 0)) :=
    lawCalls_bind (up ho (commits_free k s (fun _ => j) _ fun _ => le_rfl)) fun y =>
      lawCalls_bind (up ho (read_free (fun _ => j) _ (fun _ => le_rfl) _)) fun _ _ _ => trivial
  rw [e]
  constructor
  · refine counted_eq (counted_around hA hn (p := fun | .inl (.inr _) => true | _ => false)
      (x := 0) (y := 1) (by omega) le_rfl (fun _ => le_rfl) (fun _ => Bool.toNat_le _) (fun _ => rfl) first (·.1) (fun j => desk k j.1.1 j.2) []
      (fun j => verdict m k j.1.1) (k := 1) (w := 0) (f true (by rintro (c | c) <;> exact ⟨le_rfl, fun _ => trivial⟩))
      (by rintro j ((c | c) | c | c) X hc
          exacts [⟨lifts (.inl c), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨lifts (.inr c), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, (nomatch hc),
            ⟨(fun h => decide (fn k h = c.2)) <$> pointOf j.1.1 c.1, ⟨rfl, le_rfl, fun _ => trivial⟩, (Functor.map_map (fun h => decide (fn k h = c.2)) (·, X) _).symm⟩])
      (fun _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun j r => ver (fun _ => rfl) _ r) (by omega) (by omega) (by simp; omega)
  · refine lawCalls_mono (lawCalls_bind (f false (by rintro (c | c) <;> exact ⟨le_rfl, fun _ => trivial⟩)) fun j => lawCalls_bind
      (calls_serve_le (fun c X => ?_) (calls_open hA hn ..) _) (ver (fun _ => rfl) _)) (by simp)
    rcases c with (c | c) | c | c
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩]
omit hA hn
variable [Fintype (Pt (params In u))] {ν : ℕ}
omit [Fintype (St In)] [Fintype (Pt (params In u))] in
theorem reads_trials' {o : _ → Bool} {m : Padded.Call (params In u) (Hash In) → Bool}
    (h : ∀ c, Padded.onOracle c → Reads (probed In u).mark o (trials c) (m c).toNat) {p : Padded.Sim (params In u) (Ans expand In) α} {j}
    (r : Reads Padded.onOracle m p j) : Reads (probed In u).mark o (p.via trials) j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact r.elim
  | ask c f ih => exact reads_mono (reads_bind (h c r.1) fun v => ih v (r.2.2 v)) (by have := r.2.1; omega)
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem read_hashes {o : Oracle In u → Bool} (ho : ∀ z, o (.inr z) = false) (pk) : Law.Calls o ((frameOf In u).read pk) 3 := by
  have r {γ} (p : Prog _ (V (params In u)) γ) : Law.Calls o (right p : World (Ans expand In) _ γ) 0 :=
    calls_via_zero (g := fun z => call (R := Oracles In u) (.inr z)) (fun z => Hop.calls_call _ (by rw [ho]; rfl)) p
  have t (x) : Law.Calls o (run (In := In) (shared (params In u)) (expand.hash _ x)) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
  simp only [Keys.Expand.read, run_bind, run_right]
  exact lawCalls_bind (b := 2) (t _) fun _ => lawCalls_bind (b := 1) (t _) fun _ => lawCalls_bind (b := 0) (t _) fun _ =>
    lawCalls_bind (b := 0) (r _) fun _ => lawCalls_bind (b := 0) (r _) fun _ => trivial
theorem predictorLifts : PredictorLifts := fun In _ u _ _ ν A q d h n _ _ hν hA hn pk => by
  intro h'
  let first : Above In u (Data × Own In) := do let d ← left ((frameOf In u).read pk); let t ← sample (unif (Own In)); pure (d, t)
  have e : predictor ν A pk = first >>= fun j => (watched pk j.2 A).serve (back pk ν j.1) [] >>= fun r => pure r.1 := by
    simp only [predictor, first, LawfulMonad.bind_assoc, pure_bind]; simp only [bind_pure_comp]
  have f {o : _ → Bool} (j : Bool) (ho : ∀ c, (o (.inl c)).toNat ≤ (Sum.elim (fun _ => false) (fun _ => j) c).toNat) :
      Law.Calls o first (640 * j.toNat + 0) := lawCalls_bind (b := 0) (lawCalls_mono (Hop.calls_via (k := 1)
        (read_free (fun _ => j) _ (fun _ => le_rfl) pk) fun c => Hop.calls_call _ ((ho c).trans_eq (one_mul _).symm)) (by omega)) fun _ _ _ => trivial
  have opn {o : _ → Bool} {m : Padded.Call (params In u) (Hash In) → Bool} {a k : ℕ} (ho : ∀ x, (o (.inr (.output x))).toNat ≤ a)
      (hg : ∀ g, o (.inl (.inl g)) = false) (hs : ∀ s, m (.inl (.inr s)) = false)
      (ht : ∀ c, Padded.onOracle c → Reads (probed In u).mark o (trials c) (m c).toNat)
      (hq : ∀ l z, Reads Padded.onOracle m (Padded.answer (RG := Ans expand In) ν l z) k) (D x l) :
      Law.Calls o (back pk ν D (.inr (.inl x)) l) (a + k * (2 * nvHide (params In u))) := by
    refine lawCalls_bind (Hop.calls_call _ (ho x)) fun y => ⟨by rw [hg]; exact Nat.zero_le _, fun _ => ?_⟩
    rw [hg]
    refine lawCalls_map _ (lawCalls_mono (Hop.calls_via (k := 1) (Padded.calls_request (a := 0) (fun s => by rw [hs]; rfl) hq _ l) fun c => ?_) (by simp))
    rcases c with (c | c) | c
    exacts [by simpa using reads_calls (ht _ rfl), trivial, by simpa using reads_calls (ht _ rfl)]
  have t₁ (c) (_ : Padded.onOracle c) : Reads (probed In u).mark tests (trials c) (Padded.onTrial c).toNat := by
    rcases c with ((c | c) | c) | c | c <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
  have t₂ (c) (_ : Padded.onOracle c) : Reads (probed In u).mark onZ (trials c) (Padded.onPlain c).toNat := by
    rcases c with ((c | c) | c) | c | c <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
  have t₃ (c) (_ : Padded.onOracle c) : Reads (probed In u).mark asks (trials c) ((fun _ => false) c).toNat := by
    rcases c with ((c | c) | c) | c | c <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
  have none (l z) : Reads Padded.onOracle (fun _ => false) (Padded.answer (P := params In u) (RG := Ans expand In) ν l z) 0 :=
    reads_mono (Padded.reads_answer (c := 0) (e := 0) (fun _ => le_rfl) (fun _ => le_rfl) l ν z (.inl hν)) (by have := price_eq 0 0 ν; omega)
  have pos : 1 ≤ 2 ^ (ν + 1) - 2 := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ ν + 1 by omega); omega
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine counted_eq (counted_around hA hn (a' := (probed In u).mark) (o' := tests) (p := fun | .inr (.inl _) => false | _ => true)
      (x := 1) (y := 1) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) first (fun j => (pk, j.2)) (fun j => back pk ν j.1) []
      (fun _ r => pure r.1) (k := 2 ^ (ν + 1) - 2) (f false (by rintro (c | c) <;> exact le_rfl))
      (by rintro j ((c | c) | c | c) l hc
          exacts [⟨left (call (R := Oracles In u) (.inl c)), ⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl⟩,
            ⟨_, reads_trials' t₁ (Padded.reads_trials hν l c), via_map ..⟩, (nomatch hc),
            ⟨ask (.peek (.inr c)), ⟨rfl, pos, fun _ => trivial⟩, rfl⟩])
      (fun j => opn (a := 0) (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) t₁ (Padded.reads_trials hν) j.1) fun _ _ => trivial)
      (by omega) (by omega) (by simp only [h', Bool.toNat_false]; ring)
  · refine counted_eq (counted_around hA hn (a' := (probed In u).mark) (o' := onZ) (p := fun | .inl (.inr _) => true | _ => false)
      (x := 0) (y := 1) (by omega) le_rfl (fun _ => le_rfl) (fun _ => Bool.toNat_le _) (fun _ => rfl) first (fun j => (pk, j.2)) (fun j => back pk ν j.1) []
      (fun _ r => pure r.1) (k := 2 ^ ν) (f true (by rintro (c | c) <;> exact le_rfl))
      (by rintro j ((c | c) | c | c) l hc
          exacts [⟨left (call (R := Oracles In u) (.inl c)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
            ⟨_, reads_trials' t₂ (Padded.reads_plain hν l c), via_map ..⟩, (nomatch hc),
            ⟨ask (.peek (.inr c)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩])
      (fun j => opn (a := 0) (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) t₂ (Padded.reads_plain hν) j.1) fun _ _ => trivial)
      (by omega) (by omega) (by simp only [h', Bool.toNat_true]; ring)
  · refine lawCalls_mono (lawCalls_bind (f false (by rintro (c | c) <;> exact le_rfl)) fun j => lawCalls_bind (b := 0)
      (calls_serve_le (fun c l => ?_) (calls_open hA hn ..) _) fun _ => trivial) (by simp)
    rcases c with (c | c) | c | c
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact (congrArg (Law.Calls asks · 0) (via_map ..)).mpr (lawCalls_map _ (reads_calls (reads_trials' t₃ (none l c))))
    · simpa using opn (a := 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) t₃ none j.1 c l
    · exact ⟨le_rfl, fun _ => trivial⟩
  · let o : Oracle In u ⊕ (probed In u).Ask → Bool := (· matches .inl (.inl _) | .inr (.output _) | .inr (.peek (.inr _)))
    let m : Padded.Call (params In u) (Hash In) → Bool := Padded.onSide
    have t₄ (c) (_ : Padded.onOracle c) : Reads (probed In u).mark o (trials c) (m c).toNat := by
      rcases c with ((c | c) | c) | c | c <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
    have side (l z) : Reads Padded.onOracle m (Padded.answer (P := params In u) (RG := Ans expand In) ν l z) 0 :=
      reads_mono (Padded.reads_answer (c := 0) (e := 0) (fun _ => le_rfl) (fun _ => le_rfl) l ν z (.inl hν)) (by have := price_eq 0 0 ν; omega)
    refine counted_eq (counted_around hA hn (a' := (probed In u).mark) (o' := o) (p := fun | .inr (.inl _) => false | _ => true)
      (x := 1) (y := 1) le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) first (fun j => (pk, j.2)) (fun j => back pk ν j.1) []
      (fun _ r => pure r.1) (k := 1) (n₁ := 3) (w := 2) (lawCalls_bind (b := 0) (lawCalls_mono (Hop.calls_via (k := 1)
        (read_hashes (o := Sum.isLeft) (fun _ => rfl) pk) (by rintro (c | c) <;> exact ⟨le_rfl, fun _ => trivial⟩)) (by omega)) fun _ _ _ => trivial)
      (by rintro j ((c | c) | c | c) l hc
          exacts [⟨left (call (R := Oracles In u) (.inl c)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
            ⟨_, reads_mono (reads_trials' t₄ (side l c)) zero_le_one, via_map ..⟩, (nomatch hc),
            ⟨ask (.peek (.inr c)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩])
      (fun j x l => ⟨one_le_two, fun y => ⟨le_rfl, fun _ => lawCalls_map _ (lawCalls_mono (Hop.calls_via (k := 1)
        (Padded.calls_request (a := 0) (fun s => le_rfl) side _ l) fun c => ?_) (by simp))⟩⟩) fun _ _ => trivial)
      (by omega) (by omega) (by ring)
    rcases c with (c | c) | c
    exacts [by simpa using reads_calls (t₄ _ rfl), trivial, by simpa using reads_calls (t₄ _ rfl)]
end Vrf.Symmetric.AsconVrf
