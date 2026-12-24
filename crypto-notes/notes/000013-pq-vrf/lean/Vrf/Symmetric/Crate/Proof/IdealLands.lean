import Vrf.Symmetric.Crate.Proof.IdealSolve
import Vrf.Symmetric.Crate.Proof.Counts
import Vrf.Symmetric.Predict.Proof.Crate
import Vrf.Symmetric.Predict.Proof.Ascon
import Vrf.Vole.Quantum.Proof.Pinned
/-! # The predictor with the calls of the permutation passed on: its chance and its counts -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk Quantum
open Qrom hiding fixed_map
open Common hiding right
variable {In : Type} {u : Setting} {α β : Type} {A : Caller' In u} {q d h n : ℕ}

abbrev Wider (In : Type) (u : Setting) := Two (Inner In u) fun _ : Bool × Block => Block
abbrev wideP : (Oracle In u ⊕ In ⊕ In × Block) ⊕ Bool × Block → Bool := Sum.elim wideI all
abbrev openP : (Oracle In u ⊕ In ⊕ In × Block) ⊕ Bool × Block → Bool := Sum.elim opening fun _ => false
theorem reads_left {G M : Type} {RG : G → Type} {RM : M → Type} {a o : G ⊕ M → Bool} {p : Prog G RG α} {j}
    (r : Reads (a ∘ .inl) (o ∘ .inl) p j) : Reads a o (left p : Prog _ (Two RG RM) α) j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact r.elim
  | ask c f ih => exact ⟨r.1, r.2.1, fun v => ih v (r.2.2 v)⟩
theorem calls_left {G M : Type} {RG : G → Type} {RM : M → Type} {o : G ⊕ M → Bool} {p : Prog G RG α} {j}
    (r : Law.Calls (o ∘ .inl) p j) : Law.Calls o (left p : Prog _ (Two RG RM) α) j := by
  induction p generalizing j with
  | ret => trivial
  | draw l f ih => exact fun b hb => ih b (r b hb)
  | ask c f ih => exact ⟨r.1, fun v => ih v (r.2 v)⟩
section
variable (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (hn : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n)
include hA hn
theorem budgetP {p : _ → Bool} {x y z : ℕ} (x1 : x ≤ 1) (y1 : y ≤ 1) (hx : ∀ g, (p (.inl (.inr (.inr g)))).toNat ≤ x)
    (hy : ∀ c, (p (.inl (.inl c))).toNat ≤ y) (hp : ∀ m, (p (.inr m)).toNat ≤ y) (hz : ∀ c, (p (.inl (.inr (.inl c)))).toNat ≤ z) (pk t) :
    Qrom.Budget wideP p 1 (watching (RG := Wider In u) (onward (front t)) (fun L => Sum.elim (guess pk L) fun _ => none)
      (fun g => left (call (R := Inner In u) (.inr (.inr g)))) (A.tree fun _ => pk) [])
      ((2 * x + y) * q) ((2 * x + y) * d) ((x + y) * h + z * n) := by
  refine budget_watching (check := fun g => left (call (R := Inner In u) (.inr (.inr g)))) x1 y1 (fun g => ⟨rfl, hx g, fun _ => trivial⟩)
    (fun c L hc => ?_) (fun c L hc => ?_) (hA.2 _) (by convert hn (fun _ => pk) using 2 with c; rcases c with (c | c) | c <;> rfl) _
  · rcases c with c | m
    swap; · exact ⟨right (call m), ⟨rfl, hp m, fun _ => trivial⟩, rfl⟩
    have one (c : Oracle In u) : Reads wideP p (left (call (R := Inner In u) (.inl c)) : Prog _ (Wider In u) _) y :=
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
theorem aroundP {G J σ : Type} {RG : G → Type} {a' o' : G → Bool} {p : _ → Bool} (hz : ∀ c, p (.inl (.inr (.inl c))) = false)
    (first : Prog G RG J) (i : J → PK × Own In) (H : J → (c : _) → σ → Prog G RG (Wider In u c × σ)) (s₀ : σ)
    {k n₁ w : ℕ} (h₁ : Law.Calls o' first n₁)
    (h₂ : ∀ j c s, wideP c → ∃ f, Reads a' o' f (if p c then k else 0) ∧ H j c s = (·, s) <$> f)
    (h₃ : ∀ j c s, Law.Calls o' (H j (.inl (.inr (.inl c))) s) w) :
    Counted a' o' k (3 * q) (3 * d) (n₁ + w * n + k * (2 * h))
      (first >>= fun j => (A.watched (i j).1 (i j).2).serve (H j) s₀ >>= fun r => pure r.1) := by
  have ne : ∀ c, Nonempty (Wider In u c) := fun c => by
    rcases c with ((c | c) | (c | c)) | c
    · rcases c with c | c; cases c <;> infer_instance
      infer_instance
    · infer_instance
    · exact ⟨⟨⟨0, c, 0, 0, 0, ()⟩, none⟩⟩
    · infer_instance
    · infer_instance
  have played := (playing.1 (PK × Own In) _ _ _ wideP p 1 _ _ _).2.1 ⟨flagged A.S, Unrolled.beside unflag 0 A.start, fun y =>
    watching (RG := Wider In u) (onward (front y.2)) (fun L => Sum.elim (guess y.1 L) fun _ => none)
      (fun g => left (call (R := Inner In u) (.inr (.inr g)))) (A.tree fun _ => y.1) []⟩
    ((Unrolled.mass_beside unflag 0 A.start).trans hA.1) fun y =>
      budgetP hA hn (x := 1) (y := 1) (z := 0) le_rfl le_rfl (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _)
        (fun c => by rw [hz]; rfl) y.1 y.2
  have := playing.2.1 _ Unit _ _ _ (List (In × Block)) _ _ _ ⟨J × σ, fun _ => (fun j => (i j, j, s₀)) <$> first,
    fun c s => (fun r => (r.1, s.1, r.2)) <$> H s.1 c s.2, fun a s => pure a⟩ _ _ a' o' 1 _ _ _ k n₁ (w * n) 0 played
    (fun c s hc => by obtain ⟨f, a, b⟩ := h₂ s.1 c s.2 hc; exact ⟨f, a, by simp only [b, Functor.map_map]⟩)
    (fun _ => spends_of (lawCalls_map _ h₁) fun y => Lifting.own_of_calls (m := openP)
      (by rintro ((c | c | c) | c) hc <;> first | rfl | exact (hc rfl).elim)
      (by rintro ((c | c | c) | c) s hc; exacts [(hc rfl).elim, lawCalls_map _ (h₃ ..), (hc rfl).elim, (hc rfl).elim])
      (calls_openP hA hn ..) _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  simp only [Code.run, bind_map_left, serve_with, one_mul, zero_mul, add_zero] at this
  exact this
end
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] {ν : ℕ}
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem computed_reorder (p : Prog _ (Two (Two (Oracles In u) (probed In u).Reply) fun _ : Bool × Block => Block) α) :
    computed expand In (p.via reorder) = p.via (solving (both Ascon.P)) := by
  rw [computed, via_via]; congr 1; funext c; rcases c with (c | c) | c <;> rfl
theorem same_predictor (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (pk) :
    Same (computed expand In (predictorOn A ν pk)) (predictor ν A.real pk) := by
  rw [predictorOn, computed_reorder]
  simp only [predictor, via_bind, via_map, left_solving, via_sample, serve_onward]
  refine same_then _ fun D => same_then _ fun t _ m s => ?_
  rw [lawWith_map, lawWith_map, lawWith_serve, lawWith_serve]
  exact congrArg (fun x => PMF.map _ (PMF.map _ x)) (watching_solve (both Ascon.P) (hA.2 fun _ => pk) [] _ _ _ _)
/-- The counts for a mark that the further calls and the owner's code charge as stated. -/
theorem counted_on (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h)
    (hn : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) (pk)
    {o : (Oracle In u ⊕ (probed In u).Ask) ⊕ Bool × Block → Bool} {m : Padded.Call (params In u) (Hash In) → Bool} {k k' a b : ℕ} (k1 : 1 ≤ k) (kk : k' ≤ k)
    (hs : ∀ s, m (.inl (.inr s)) = false) (ht : ∀ c, Padded.onOracle c → Reads (probed In u).mark (o ∘ .inl) (trials c) (m c).toNat)
    (hq : ∀ l z, Reads Padded.onOracle m (Padded.answer (RG := Ans expand In) ν l z) k')
    (hb : Law.Calls (o ∘ .inl ∘ .inl) ((frameOf In u).read pk) b)
    (ha : ∀ x y, (o (.inl (.inr (.output x)))).toNat + (o (.inl (.inl (.inl (.inr y))))).toNat ≤ a) :
    Counted (Sum.elim (probed In u).mark all) o k (3 * q) (3 * d) (b + (a + k' * (2 * nvHide (params In u))) * n + k * (2 * h)) (do
      let d ← left (left ((frameOf In u).read pk)); let t ← sample (unif (Own In))
      Prod.fst <$> (A.watched pk t).serve (onward (back pk ν d)) []) := by
  have one (c) : (o c).toNat ≤ k := (Bool.toNat_le _).trans k1
  have := aroundP hA hn (a' := Sum.elim (probed In u).mark all) (o' := o) (p := fun c => !openP c) (fun _ => rfl)
    (do let d ← left (left ((frameOf In u).read pk)); let t ← sample (unif (Own In)); pure (d, t)) (fun j => (pk, j.2))
    (fun j => onward (back pk ν j.1)) [] (k := k) (n₁ := b) (w := a + k' * (2 * nvHide (params In u)))
    (lawCalls_bind (b := 0) (calls_left (calls_left hb)) fun _ _ _ => trivial)
    (by rintro j (((c | c) | c | c) | c) l hc
        exacts [⟨left (left (call (R := Oracles In u) (.inl c))), ⟨rfl, one _, fun _ => trivial⟩, rfl⟩,
          ⟨_, reads_left (reads_mono (reads_trials' ht (hq l c)) kk), (congrArg left (via_map ..)).trans (via_map ..)⟩, (nomatch hc),
          ⟨left (ask (.peek (.inr c))), ⟨rfl, one _, fun _ => trivial⟩, rfl⟩, ⟨right (call c), ⟨rfl, one _, fun _ => trivial⟩, rfl⟩])
    (fun j x l => calls_left (by
      refine ⟨by have := ha x (pk, x); simp only [comp]; omega, fun y => ⟨by have := ha x (pk, x); simp only [comp]; omega, fun _ => ?_⟩⟩
      refine lawCalls_map _ (lawCalls_mono (Hop.calls_via (k := 1) (Padded.calls_request (a := 0) (fun s => by rw [hs]; rfl) hq _ l) fun c => ?_)
        (by have := ha x (pk, x); simp only [comp]; omega))
      rcases c with (c | c) | c
      exacts [by simpa using reads_calls (ht _ rfl), trivial, by simpa using reads_calls (ht _ rfl)]))
  simpa only [LawfulMonad.bind_assoc, pure_bind, bind_pure_comp, bind_map_left] using this
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
def placed : (Oracle In u ⊕ (probed In u).Ask) ⊕ Bool × Block → Calls In (Z (params In u)) ⊕ (probedOn In u).Ask
  | .inl (.inl c) => .inl (.inl c) | .inr a => .inl (.inr a) | .inl (.inr m) => .inr m
omit [Fintype (Pt (params In u))] [Fintype (St In)] in
theorem counted_reorder {o' : _ → Bool} {j q d h} {p : Prog _ (Two (Two (Oracles In u) (probed In u).Reply) fun _ : Bool × Block => Block) α}
    (c : Counted (Sum.elim (probed In u).mark all) (o' ∘ placed) j q d h p) : Counted (probedOn In u).mark o' j q d h (p.via reorder) := by
  have b (x : Bool) : x.toNat ≤ if x then 1 else 0 := by cases x <;> decide
  have := counted_via (a' := (probedOn In u).mark) (o' := o') (f := reorder) (k := 1) c
    (by rintro ((x | x) | x) <;> exact ⟨b _, fun _ => trivial⟩)
    (by rintro ((x | x | x | x) | x) hx
        exacts [⟨rfl, b _, fun _ => trivial⟩, (nomatch hx), (nomatch hx), ⟨rfl, b _, fun _ => trivial⟩, ⟨rfl, b _, fun _ => trivial⟩])
  rwa [mul_one, one_mul] at this
attribute [local irreducible] NoDraw in
theorem chance_on (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (g) :
    (probed In u).chance (aesWorld In u) ((probed In u).predicts g) (predictor ν A.real) =
      (probedOn In u).chance (beside (aesWorld In u) (.fixed (both Ascon.P))) ((probedOn In u).predicts g) (predictorOn A ν) := by
  rw [probed_eq]
  refine .trans ?_ (predictsAtAscon _ _ _ _ expand In (shared _) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream
    (aesWorld In u) _ _ _ padded g (predictorOn A ν)).symm
  simp only [System.chance, System.game, Quantum.Code.run, Env.Pr, Env.law, lawWith_seq, lawWith_serve, same_predictor hA _ _ _ _]
theorem crateLands : CrateLands := fun In _ u _ _ ν A q d h n _ _ hν hA hn => by
  beta_reduce; intro S B r
  refine ⟨⟨⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩, fun k => calls_solve _ (hn k)⟩, fun g => ?_, fun pk => ?_⟩
  · exact chance_on hA g
  have pos : 1 ≤ r := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ ν + 1 by omega); omega
  have none (m : Padded.Call (params In u) (Hash In) → Bool) (a : ∀ g, m (.inr g) = false) (b : ∀ z, m (.inl (.inl (.inr z))) = false) (l z) :
      Reads Padded.onOracle m (Padded.answer (P := params In u) (RG := Ans expand In) ν l z) 0 :=
    reads_mono (Padded.reads_answer (c := 0) (e := 0) (fun _ => by rw [a]; rfl) (fun _ => by rw [b]; rfl) l ν z (.inl hν))
      (by have := price_eq 0 0 ν; omega)
  refine ⟨counted_reorder (counted_eq (counted_on hA hn pk (m := Padded.onTrial) (a := 0) (b := 0) pos le_rfl (fun _ => rfl) ?_ (Padded.reads_trials hν)
      ?_ fun _ _ => le_rfl) rfl rfl (by ring)),
    counted_reorder (counted_eq (counted_on hA hn pk (m := fun | .inl (.inl (.inl _)) => true | _ => false) (k' := 0) (a := 2) (b := 3) le_rfl zero_le_one
      (fun _ => rfl) ?_ (none _ (fun _ => rfl) fun _ => rfl) ?_ fun _ _ => le_rfl) rfl rfl (by ring)), ?_⟩
  · rintro (((c | c) | c) | c | c) _ <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact (congrArg (Law.Calls · _ 0) (funext fun c => by cases c <;> rfl)).mp (read_free (fun _ => false) 0 (fun _ => le_rfl) pk)
  · rintro (((c | c) | c) | c | c) _ <;> first | trivial | exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩ | exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact read_hashes (fun _ => rfl) pk
  · have opn := calls_openP hA hn pk
    refine Nizk.calls_via_one (o := requests (S := S) ∘ placed) (by rintro ((x | x) | x) <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_
    refine lawCalls_mono (lawCalls_bind (a := 0) (b := n) (calls_left (calls_left ((congrArg (Law.Calls · _ 0) (funext fun c => by
      cases c <;> rfl)).mp (read_free (fun _ => false) 0 (fun _ => le_rfl) pk)))) fun D t _ =>
      lawCalls_map _ (calls_serve_le (fun c l => ?_) (opn t) _)) (by omega)
    have t₃ (c) (_ : Padded.onOracle c) : Reads (probed In u).mark ((requests (S := S) ∘ placed) ∘ .inl) (trials c) ((fun _ => false) c).toNat := by
      rcases c with ((c | c) | c) | c | c <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
    rcases c with ((c | c) | c | c) | c
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_left ((congrArg (Law.Calls _ · 0) (via_map ..)).mpr
        (lawCalls_map _ (reads_calls (reads_trials' t₃ (none _ (fun _ => rfl) (fun _ => rfl) l c)))))
    · refine calls_left ⟨le_rfl, fun y => ⟨le_rfl, fun _ => lawCalls_map _ (lawCalls_mono (Hop.calls_via (k := 1)
        (Padded.calls_request (a := 0) (m := fun _ => false) (fun s => le_rfl) (none _ (fun _ => rfl) fun _ => rfl) _ l) fun c => ?_) (by simp))⟩⟩
      rcases c with (c | c) | c
      exacts [by simpa using reads_calls (t₃ _ rfl), trivial, by simpa using reads_calls (t₃ _ rfl)]
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
end Vrf.Symmetric.AsconVrf
