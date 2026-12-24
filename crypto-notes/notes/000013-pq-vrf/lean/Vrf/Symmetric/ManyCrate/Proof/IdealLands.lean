import Vrf.Symmetric.ManyCrate.Statement.Ideal
import Vrf.Symmetric.ManyCrate.Proof.Counts
import Vrf.Symmetric.ManyQuantum.Proof.Ascon
import Vrf.Symmetric.Crate.Proof.IdealLands
/-! # The predictor with the calls of the permutation passed on: its chance and its counts -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Vrf.Core Function Vole Vole.Cipher Nizk Quantum
open Qrom hiding fixed_map
open Common hiding right
variable {In : Type} {u : Setting} {N : ℕ} {α β : Type} {A : Caller In u N} {q d h n : ℕ}

abbrev Wider (In : Type) (u : Setting) (N : ℕ) := Two (Inner In u N) fun _ : Bool × Block => Block
abbrev wideP : (Oracle In u ⊕ (Fin N × In) ⊕ (Fin N × In) × Block) ⊕ Bool × Block → Bool := Sum.elim wideI all
abbrev openP : (Oracle In u ⊕ (Fin N × In) ⊕ (Fin N × In) × Block) ⊕ Bool × Block → Bool := Sum.elim opening fun _ => false
theorem played_via {I Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool} {p : I → Prog Q R α} {j q d h}
    (c : Qrom.Played a o j q d h p) {f : (x : Q) → Prog Q' R' (R x)} (pw : ∀ x, a x → Reads a' o' (f x) (o x).toNat)
    (u : ∀ x, Law.Calls o' (f x) (o x).toNat) : Qrom.Played a' o' j q d h fun i => (p i).via f := by
  obtain ⟨B, k, e⟩ := c
  let host (x : Q) (s : Unit) := (·, s) <$> f x
  have pw' x s (hx : a x) : ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host x s = (·, s) <$> g :=
    ⟨f x, by cases ho : o x <;> simpa [ho] using pw x hx, rfl⟩
  have key {t : Quantum.Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · j) q d h) :
      (t.serve host (fun a _ => .ret a) ()).Caps o' (Reads a' o' · j) q d h := by
    induction t generalizing q d h with
    | ret a => trivial
    | draw p k ih => exact fun b hb => ih b (ht b hb)
    | ask x k ih =>
      exact Quantum.caps_after.2 (Law.spends_of_calls (Law.calls_map.2 (u x)) ht.1 fun r m hm => (ih r.1 (ht.2 _)).mono (fun _ u => u) le_rfl le_rfl hm)
    | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l f k ih => exact ⟨fun x => ((Reads.served pw' (ht.1 x)).2 ()).mono (mul_one _).le, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine ⟨⟨B.S, B.start, fun i => (B.tree i).serve host (fun a _ => .ret a) ()⟩, ⟨k.1, fun i => key (k.2 i)⟩, fun i τ g t => ?_⟩
  refine .trans ?_ ((Quantum.shadow_serve (fun a _ => .ret a) (k.2 i) (fun f v => (Reads.served pw' v).1) B.start ()).lawWith_eq g t)
  rw [serve_still, Law.map_bind, bind_ret, lawWith_via, lawWith_via]
  exact e i ..
section
variable (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (hn : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n)
include hA hn
theorem budgetP {p : _ → Bool} {x y z : ℕ} (x1 : x ≤ 1) (y1 : y ≤ 1) (hx : ∀ g, (p (.inl (.inr (.inr g)))).toNat ≤ x)
    (hy : ∀ c, (p (.inl (.inl c))).toNat ≤ y) (hp : ∀ m, (p (.inr m)).toNat ≤ y) (hz : ∀ c, (p (.inl (.inr (.inl c)))).toNat ≤ z) (pk t) :
    Qrom.Budget wideP p 1 (watching (RG := Wider In u N) (onward (front pk t)) (fun L => Sum.elim (guess pk L) fun _ => none)
      (fun g => left (call (R := Inner In u N) (.inr (.inr g)))) (A.tree pk) [])
      ((2 * x + y) * q) ((2 * x + y) * d) ((x + y) * h + z * n) := by
  refine budget_watching (check := fun g => left (call (R := Inner In u N) (.inr (.inr g)))) x1 y1 (fun g => ⟨rfl, hx g, fun _ => trivial⟩)
    (fun c L hc => ?_) (fun c L hc => ?_) (hA.2 _) (by convert hn pk using 2 with c; rcases c with (c | c) | c <;> rfl) _
  · rcases c with c | m
    swap; · exact ⟨right (call m), ⟨rfl, hp m, fun _ => trivial⟩, rfl⟩
    have one (c : Oracle In u) : Reads wideP p (left (call (R := Inner In u N) (.inl c)) : Prog _ (Wider In u N) _) y :=
      ⟨rfl, hy c, fun _ => trivial⟩
    rcases c with (c | z) | c; swap; exact ⟨pure _, trivial, rfl⟩; swap; cases hc
    rcases c with c | (z | z); exact ⟨_, one _, rfl⟩; swap; exact ⟨_, one _, rfl⟩
    cases z <;> try exact ⟨_, one _, rfl⟩
    refine ⟨_, ?_, via_map ..⟩
    rcases List.find? _ L with _ | s; exacts [trivial, one _]
  · rcases c with (c | (e | a | a)) | m
    · exact (hc rfl).elim
    · exact ⟨trivial, rfl⟩
    · cases a; exacts [⟨⟨hz _, fun _ => trivial⟩, rfl⟩, ⟨trivial, rfl⟩]
    · exact a.elim
    · exact (hc rfl).elim
theorem calls_openP (pk t) : Law.Calls openP (A.watched pk t) n := by
  have := budgetP hA hn (p := openP) (x := 0) (y := 0) (z := 1) (by omega) (by omega)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) pk t
  exact calls_of_budget (by simpa using this) _
theorem aroundP {I G J σ : Type} {RG : G → Type} {a' o' : G → Bool} {p : _ → Bool} (hz : ∀ c, p (.inl (.inr (.inl c))) = false)
    (first : I → Prog G RG J) (i : J → (Fin N → PK) × Own In N) (H : J → (c : _) → σ → Prog G RG (Wider In u N c × σ)) (s₀ : σ)
    {k n₁ w : ℕ} (h₁ : ∀ y, Law.Calls o' (first y) n₁)
    (h₂ : ∀ j c s, wideP c → ∃ f, Reads a' o' f (if p c then k else 0) ∧ H j c s = (·, s) <$> f)
    (h₃ : ∀ j c s, Law.Calls o' (H j (.inl (.inr (.inl c))) s) w) :
    Qrom.Played a' o' k (3 * q) (3 * d) (n₁ + w * n + k * (2 * h))
      (fun y => first y >>= fun j => (A.watched (i j).1 (i j).2).serve (H j) s₀ >>= fun r => pure r.1) := by
  have ne : ∀ c, Nonempty (Wider In u N c) := fun c => by
    rcases c with ((c | c) | (c | c)) | c
    · rcases c with c | c; cases c <;> infer_instance
      infer_instance
    · infer_instance
    · exact ⟨⟨⟨0, c.2, 0, 0, 0, ()⟩, none⟩⟩
    · infer_instance
    · infer_instance
  have played := (playing.1 ((Fin N → PK) × Own In N) _ _ _ wideP p 1 _ _ _).2.1 ⟨flagged A.S, Unrolled.beside unflag 0 A.start, fun y =>
    watching (RG := Wider In u N) (onward (front y.1 y.2)) (fun L => Sum.elim (guess y.1 L) fun _ => none)
      (fun g => left (call (R := Inner In u N) (.inr (.inr g)))) (A.tree y.1) []⟩
    ((Unrolled.mass_beside unflag 0 A.start).trans hA.1) fun y =>
      budgetP hA hn (x := 1) (y := 1) (z := 0) le_rfl le_rfl (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _)
        (fun c => by rw [hz]; rfl) y.1 y.2
  have := playing.2.1 _ I _ _ _ (List ((Fin N × In) × Block)) _ _ _ ⟨J × σ, fun y => (fun j => (i j, j, s₀)) <$> first y,
    fun c s => (fun r => (r.1, s.1, r.2)) <$> H s.1 c s.2, fun a s => pure a⟩ _ _ a' o' 1 _ _ _ k n₁ (w * n) 0 played
    (fun c s hc => by obtain ⟨f, a, b⟩ := h₂ s.1 c s.2 hc; exact ⟨f, a, by simp only [b, Functor.map_map]⟩)
    (fun _ => spends_of (lawCalls_map _ (h₁ _)) fun y => Lifting.own_of_calls (m := openP)
      (by rintro ((c | c | c) | c) hc <;> first | rfl | exact (hc rfl).elim)
      (by rintro ((c | c | c) | c) s hc; exacts [(hc rfl).elim, lawCalls_map _ (h₃ ..), (hc rfl).elim, (hc rfl).elim])
      (calls_openP hA hn ..) _) fun _ _ => trivial
  simp only [one_mul, zero_mul, add_zero] at this
  refine Eq.mp (congrArg _ (funext fun y => ?_)) this
  simp only [Code.run, bind_map_left, serve_with]; rfl
end
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] {ν : ℕ}
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem computed_reorder (p : Prog _ (Two (Two (Oracles In u) (probed In u N).Reply) fun _ : Bool × Block => Block) α) :
    computed expand In (p.via reorder) = p.via (solving (both Ascon.P)) := by
  rw [computed, via_via]; congr 1; funext c; rcases c with (c | c) | c <;> rfl
theorem same_predictor (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (pk) :
    Same (computed expand In (predictorOn A ν pk)) (predictor ν A.real pk) := by
  rw [predictorOn, computed_reorder]
  simp only [predictor, via_bind, via_map, left_solving, via_sample, serve_onward]
  refine same_then _ fun D => same_then _ fun t _ m s => ?_
  rw [lawWith_map, lawWith_map, lawWith_serve, lawWith_serve]
  exact congrArg (fun x => PMF.map _ (PMF.map _ x)) (watching_solve (both Ascon.P) (hA.2 pk) [] _ _ _ _)
/-- The counts for a mark that the further calls and the owner's code charge as stated. -/
theorem counted_on (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h)
    (hn : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n)
    {o : (Oracle In u ⊕ (probed In u N).Ask) ⊕ Bool × Block → Bool} {m : Padded.Call (params In u) (Hash In) → Bool} {k k' a b : ℕ} (k1 : 1 ≤ k) (kk : k' ≤ k)
    (hs : ∀ s, m (.inl (.inr s)) = false) (ht : ∀ sd c, Padded.onOracle c → Reads (probed In u N).mark (o ∘ .inl) (trials sd c) (m c).toNat)
    (hq : ∀ l z, Reads Padded.onOracle m (Padded.answer (RG := Ans expand In) ν l z) k')
    (hb : ∀ pk, Law.Calls (o ∘ .inl ∘ .inl) ((frameOf In u).read pk) b)
    (ha : ∀ x y, (o (.inl (.inr (.output x)))).toNat + (o (.inl (.inl (.inl (.inr y))))).toNat ≤ a) :
    Qrom.Played (Sum.elim (probed In u N).mark all) o k (3 * q) (3 * d) (N * b + (a + k' * (2 * nvHide (params In u))) * n + k * (2 * h)) (fun pk => do
      let d ← left (left (allRead pk)); let t ← sample (unif (Own In N))
      Prod.fst <$> (A.watched pk t).serve (onward (back pk ν d)) []) := by
  have one (c) : (o c).toNat ≤ k := (Bool.toNat_le _).trans k1
  have := aroundP hA hn (a' := Sum.elim (probed In u N).mark all) (o' := o) (p := fun c => !openP c) (fun _ => rfl)
    (fun pk : Fin N → PK => do let d ← left (left (allRead pk)); let t ← sample (unif (Own In N)); pure ((pk, t), d)) (·.1)
    (fun j => onward (back j.1.1 ν j.2)) [] (k := k) (n₁ := N * b) (w := a + k' * (2 * nvHide (params In u)))
    (fun _ => lawCalls_bind (b := 0) (calls_left (calls_left (Hop.calls_each fun _ => hb _))) fun _ _ _ => trivial)
    (by rintro j (((c | c) | c | c) | c) l hc
        exacts [⟨left (left (call (R := Oracles In u) (.inl c))), ⟨rfl, one _, fun _ => trivial⟩, rfl⟩,
          ⟨_, reads_left (reads_mono (reads_trials' (ht _) (hq l c)) kk), (congrArg left (via_map ..)).trans (via_map ..)⟩, (nomatch hc),
          ⟨left (ask (.peek (.inr c))), ⟨rfl, one _, fun _ => trivial⟩, rfl⟩, ⟨right (call c), ⟨rfl, one _, fun _ => trivial⟩, rfl⟩])
    (fun j x l => calls_left (by
      refine ⟨by have := ha x (j.1.1 x.1, x.2); simp only [comp]; omega, fun y => ⟨by have := ha x (j.1.1 x.1, x.2); simp only [comp]; omega, fun _ => ?_⟩⟩
      refine lawCalls_map _ (lawCalls_mono (Hop.calls_via (k := 1) (Padded.calls_request (a := 0) (fun s => by rw [hs]; rfl) hq _ l) fun c => ?_)
        (by have := ha x (j.1.1 x.1, x.2); simp only [comp]; omega))
      rcases c with (c | c) | c
      exacts [by simpa using reads_calls (ht _ _ rfl), trivial, by simpa using reads_calls (ht _ _ rfl)]))
  simpa only [LawfulMonad.bind_assoc, pure_bind, bind_pure_comp, bind_map_left] using this
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
def placed : (Oracle In u ⊕ (probed In u N).Ask) ⊕ Bool × Block → Calls In (Z (params In u)) ⊕ (probedOn In u N).Ask
  | .inl (.inl c) => .inl (.inl c) | .inr a => .inl (.inr a) | .inl (.inr m) => .inr m
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem played_reorder {I : Type} {o' : _ → Bool} {j q d h}
    {p : I → Prog _ (Two (Two (Oracles In u) (probed In u N).Reply) fun _ : Bool × Block => Block) α}
    (c : Qrom.Played (Sum.elim (probed In u N).mark all) (o' ∘ placed) j q d h p) :
    Qrom.Played (probedOn In u N).mark o' j q d h fun i => (p i).via reorder :=
  played_via c (by rintro ((x | x | x | x) | x) hx <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx)
    (by rintro ((x | x) | x) <;> exact ⟨le_rfl, fun _ => trivial⟩)
omit [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem probed_ascon {Z Z' B Pk : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z)) (he h₁ h₂)
    [Fintype B] [Nonempty B] {Seen : Pk → Type} (E : Env _ (Two (Ans X In) V)) (see g p) :
    let S := Ideal.probedBy (A := B) (Seen := Seen) ((keyedOn X In e).crowd N) see
    let S' := Ideal.probedBy ((frame X In e he h₁ h₂).keyed.crowd N) see
    S.chance (beside E (.fixed (both Ascon.P))) (S.predicts g) p = S'.chance E (S'.predicts g) fun pk => computed X In (p pk) := by
  intro S S'
  have law {α : Type} (p : Prog _ (OnP (V := V) X In) α) : (beside E (.fixed (both Ascon.P))).law p = _ := law_ascon E p
  have key := keygen_ascon (In := In) X e he h₁ h₂
  have start : S.start.via (Ideal.drop (both Ascon.P)) = S'.start := by simp only [S, S', via_bind, via_map, via_each, via_sample, via_pure, key]
  simp only [System.chance, Env.Pr, law, System.game, Quantum.Code.run, via_bind, via_map, start, Common.via_serve, computed, serve_via]
  refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) ?_))
  · funext x s
    rcases x with (_ | _) | _ | a | _ | _ <;> first | rfl | exact a.elim
  · funext r
    have F (x) : Core.System.Fresh (S := S) r.2.2.2 x = Core.System.Fresh (S := S') r.2.2.2 x := by simp [Core.System.Fresh, System.Opened, S, S']
    simp only [System.predicts, F]
    induction r.1.take g with
    | nil => rfl
    | cons a w ih => simp only [anyOf, List.foldr, via_bind, via_map, via_pure] at ih ⊢; rw [ih]; rfl
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem probed_eq (E g B) : (probed In u N).chance E ((probed In u N).predicts g) B =
    (Ideal.probedBy ((frameOf In u).keyed.crowd N) (padded (In := In) (Gp := Padded.Group (params In u)))).chance E (System.predicts _ g) B := by
  have : (probed In u N).host = (Ideal.probedBy ((frameOf In u).keyed.crowd N) (padded (In := In) (Gp := Padded.Group (params In u)))).host :=
    funext₂ fun c s => by
      rcases c with _ | _ | a | (_ | _) | _
      iterate 2 rfl
      · exact a.elim
      all_goals simp only [System.host, padded, AsconVrf.padded, Option.map_some, Option.bind_some, Sum.elim_inl, Sum.elim_inr]
      all_goals congr!
  have w : (probed In u N).predicts g = System.predicts (Ideal.probedBy ((frameOf In u).keyed.crowd N) (padded (In := In)
      (Gp := Padded.Group (params In u)))) g := funext₂ fun l t => by
    simp [System.predicts, Core.System.Fresh, System.Opened]
  simp only [System.chance, System.game, Quantum.Code.run]
  rw [this, w]
attribute [local irreducible] NoDraw in
theorem chance_on (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (g) :
    (probed In u N).chance (aesWorld In u) ((probed In u N).predicts g) (predictor ν A.real) =
      (probedOn In u N).chance (beside (aesWorld In u) (.fixed (both Ascon.P))) ((probedOn In u N).predicts g) (predictorOn A ν) := by
  rw [probed_eq]
  refine .trans ?_ (probed_ascon expand (shared _) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream
    (aesWorld In u) padded g (predictorOn A ν)).symm
  simp only [System.chance, System.game, Quantum.Code.run, Env.Pr, Env.law, lawWith_seq, lawWith_serve, same_predictor hA _ _ _ _]
theorem lands (hν : 0 < ν) (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h)
    (hn : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) : let S := probedOn In u N; let r := 2 ^ (ν + 1) - 2
    Qrom.Played S.mark onP r (3 * q) (3 * d) (r * (2 * h + n * (2 * nvHide (params In u)))) (predictorOn A ν) ∧
    Qrom.Played S.mark onChecksAny 1 (3 * q) (3 * d) (2 * h + 2 * n + 3 * N) (predictorOn A ν) ∧ ∀ pk, Law.Calls requests (predictorOn A ν pk) n := by
  intro S r
  have pos : 1 ≤ r := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ ν + 1 by omega); omega
  have none (m : Padded.Call (params In u) (Hash In) → Bool) (a : ∀ g, m (.inr g) = false) (b : ∀ z, m (.inl (.inl (.inr z))) = false) (l z) :
      Reads Padded.onOracle m (Padded.answer (P := params In u) (RG := Ans expand In) ν l z) 0 :=
    reads_mono (Padded.reads_answer (c := 0) (e := 0) (fun _ => by rw [a]; rfl) (fun _ => by rw [b]; rfl) l ν z (.inl hν))
      (by have := price_eq 0 0 ν; omega)
  refine ⟨played_reorder (Many.more (counted_on hA hn (m := Padded.onTrial) (a := 0) (b := 0) pos le_rfl (fun _ => rfl) ?_ (Padded.reads_trials hν)
      ?_ fun _ _ => le_rfl) (le_of_eq (by ring))),
    played_reorder (Many.more (counted_on hA hn (m := fun | .inl (.inl (.inl _)) => true | _ => false) (k' := 0) (a := 2) (b := 3) le_rfl zero_le_one
      (fun _ => rfl) ?_ (none _ (fun _ => rfl) fun _ => rfl) ?_ fun _ _ => le_rfl) (le_of_eq (by ring))), fun pk => ?_⟩
  · rintro sd (((c | c) | c) | c | c) _ <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩ |
      (simp only [trials]; rcases holder sd c.1.pk.1 with _ | i; exacts [trivial, ⟨rfl, le_rfl, fun _ => trivial⟩])
  · exact fun pk => (congrArg (Law.Calls · _ 0) (funext fun c => by cases c <;> rfl)).mp (read_free (fun _ => false) 0 (fun _ => le_rfl) pk)
  · rintro sd (((c | c) | c) | c | c) _ <;> first | trivial | exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩ | exact ⟨rfl, le_rfl, fun _ => trivial⟩ |
      (simp only [trials]; rcases holder sd c.1.pk.1 with _ | i; exacts [trivial, ⟨rfl, le_rfl, fun _ => trivial⟩])
  · exact read_hashes fun _ => rfl
  · have opn := calls_openP hA hn pk
    refine Nizk.calls_via_one (o := requests (S := S) ∘ placed) (by rintro ((x | x) | x) <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_
    refine lawCalls_mono (lawCalls_bind (a := N * 0) (b := n) (calls_left (calls_left (Hop.calls_each fun i => (congrArg (Law.Calls · _ 0) (funext fun c => by
      cases c <;> rfl)).mp (read_free (fun _ => false) 0 (fun _ => le_rfl) (pk i))))) fun D t _ =>
      lawCalls_map _ (calls_serve_le (fun c l => ?_) (opn t) _)) (by omega)
    have t₃ (sd c) (_ : Padded.onOracle c) : Reads (probed In u N).mark ((requests (S := S) ∘ placed) ∘ .inl) (trials sd c) ((fun _ => false) c).toNat := by
      rcases c with ((c | c) | c) | c | c <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩ |
        (simp only [trials]; rcases holder sd c.1.pk.1 with _ | i; exacts [trivial, ⟨rfl, le_rfl, fun _ => trivial⟩])
    rcases c with ((c | c) | c | c) | c
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_left ((congrArg (Law.Calls _ · 0) (via_map ..)).mpr
        (lawCalls_map _ (reads_calls (reads_trials' (t₃ _) (none _ (fun _ => rfl) (fun _ => rfl) l c)))))
    · refine calls_left ⟨le_rfl, fun y => ⟨le_rfl, fun _ => lawCalls_map _ (lawCalls_mono (Hop.calls_via (k := 1)
        (Padded.calls_request (a := 0) (m := fun _ => false) (fun s => le_rfl) (none _ (fun _ => rfl) fun _ => rfl) _ l) fun c => ?_) (by simp))⟩⟩
      rcases c with (c | c) | c
      exacts [by simpa using reads_calls (t₃ _ _ rfl), trivial, by simpa using reads_calls (t₃ _ _ rfl)]
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
end Vrf.Symmetric.AsconVrf.Owners
