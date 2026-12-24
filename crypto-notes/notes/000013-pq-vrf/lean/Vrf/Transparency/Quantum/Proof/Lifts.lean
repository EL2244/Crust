import Vrf.Transparency.Quantum.Statement.Links
import Vrf.Transparency.Quantum.Proof.Rounds
import Vrf.Transparency.Proof.Block
import Vrf.Vole.Proof.Val
import Vrf.Qrom.Played
import Vrf.Qrom.Counted
import Vrf.Nizk.Proof.Lift
/-! # The reductions keep superposition -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Function Labelling
section General
variable {Q Q' α β σ : Type} {A : Q → Type} {A' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool} {j q d h n n₁ : ℕ}
  {host : (x : Q) → σ → Prog Q' A' (A x × σ)} {p : Prog Q A α}
/-- The host answers an oracle call from oracles below, with at most one marked call for a marked one and none for the others. -/
def Passes (a o : Q → Bool) (a' o' : Q' → Bool) (host : (x : Q) → σ → Prog Q' A' (A x × σ)) : Prop :=
  ∀ x s, a x → ∃ f, Reads a' o' f (if o x then 1 else 0) ∧ host x s = (·, s) <$> f
theorem reads_call {x : Q'} {b : Bool} (ha : a' x) (ho : o' x → b) : Reads a' o' (call x : Prog Q' A' _) (if b then 1 else 0) :=
  ⟨ha, by cases e : o' x; simp; simp [ho e], fun _ => trivial⟩
variable [∀ x, Nonempty (A x)]
theorem counted_after (c : Counted a o j q d h p) (pt : Passes a o a' o' host) (first : Prog Q' A' σ) (f : α → σ → β) [Nonempty β]
    (hf : Law.Calls o' first n₁) (own : ∀ s, Law.Own a o' host p s n) :
    Counted a' o' j q d (h + (n₁ + n)) (first >>= fun s => (fun r => f r.1 r.2) <$> p.serve host s) := by
  have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p c
  have := playing.2.1 Unit Unit _ _ α β _ _ _ ⟨σ, fun _ => ((), ·) <$> first, host, fun a s => pure (f a s)⟩ _ _ a' o'
    j q d h 1 n₁ n 0 played pt (fun _ => Law.spends_of_calls (Law.calls_map.2 hf) (le_refl (n₁ + 0)) fun y _ _ => own y.2) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show n₁ + n + 0 + 1 * h = h + (n₁ + n) by ring] at this
  simp only [Quantum.Code.run, bind_map_left] at this
  exact this
theorem counted_serve (c : Counted a o j q d h p) (pt : Passes a o a' o' host) (s : σ) (own : ∀ s, Law.Own a o' host p s n) :
    Counted a' o' j q d (h + n) (p.serve host s) := by
  have : Nonempty (α × σ) := ⟨Vole.val (fun _ => Classical.arbitrary _) p, s⟩
  simpa using counted_after (n₁ := 0) c pt (pure s) Prod.mk trivial own
omit [∀ x, Nonempty (A x)]
theorem own_bar {c bar : Q → Bool} {k : ℕ} (hc : ∀ x, a x → c x = false ∧ bar x = false)
    (hh : ∀ x s, ¬ a x → ¬ bar x → Law.Calls o' (host x s) (k * (c x).toNat)) (hp : Law.Calls c p n) (hb : Law.Calls bar p 0) (s : σ) :
    Law.Own a o' host p s (k * n) := by
  induction p generalizing s n with
  | ret a => trivial
  | draw d f ih => exact fun b h => ih b (hp b h) (hb b h) s
  | ask x f ih =>
    unfold Law.Own
    split <;> rename_i hx
    · exact fun r => ih r (by simpa [hc x hx] using hp.2 r) (by simpa using hb.2 r) s
    · have e : k * n = k * (c x).toNat + k * (n - (c x).toNat) := by rw [← mul_add, Nat.add_sub_cancel' hp.1]
      exact Law.spends_of_calls (hh x s hx (by simpa using hb.1)) (by omega) fun r l hl =>
        (ih r.1 (hp.2 r.1) (by simpa using hb.2 r.1) r.2).mono (by omega)
theorem calls_none (p : Prog Q A α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem calls_loop {f : α → Prog Q A β} {k : ℕ} (h : ∀ x, Law.Calls o (f x) k) : ∀ l : List α, Law.Calls o (l.mapM f) (k * l.length)
  | [] => trivial
  | x :: l => by
    rw [List.mapM_cons, List.length_cons, mul_add, mul_one, add_comm]
    exact Hop.calls_add (h x) fun _ => Hop.calls_add (m := 0) (calls_loop h l) fun _ => trivial
theorem z_bind {f : α → Prog Q A β} (h : Law.Calls o p 0) (h' : ∀ x, Law.Calls o (f x) n) : Law.Calls o (p >>= f) n :=
  (Nat.zero_add n) ▸ Hop.calls_add h h'
theorem z_loop {f : α → Prog Q A β} {l : List α} (h : ∀ x, Law.Calls o (f x) 0) : Law.Calls o (l.mapM f) 0 := by simpa using calls_loop h l
theorem z_call {x : Q} (h : o x = false) : Law.Calls o (call x : Prog Q A _) 0 := ⟨by simp [h], fun _ => trivial⟩
theorem spends_none {w : α → ℕ} (h : Law.Calls o p 0) (l : Leaves (w · ≤ n) p) : Law.Spends o p n fun r m => w r ≤ m := by
  induction p with
  | ret a => exact l
  | draw _ _ ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x f ih =>
    have : (o x).toNat = 0 := Nat.le_zero.1 h.1
    exact ⟨this ▸ Nat.zero_le _, fun r => this ▸ ih r (by simpa using h.2 r) (l r)⟩
theorem calls_of_reads (h : Reads a o p n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem spends_ask {x : Q} {f : A x → Prog Q A α} {T} (h : (o x).toNat ≤ n) (h' : ∀ r, Law.Spends o (f r) (n - (o x).toNat) T) :
    Law.Spends o (call x >>= f) n T := ⟨h, h'⟩
theorem own_zero (hh : ∀ x s, ¬ a x → Law.Calls o' (host x s) 0) (s : σ) : Law.Own a o' host p s 0 := by
  simpa using own_sum (o := a) (o' := o') (h := host) (∅ : Finset Unit) (fun _ _ => false) (fun _ => 0) nofun (by simpa using hh) (p := p)
    (j := fun _ => 0) nofun s
end General
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
theorem own_three {Q' σ : Type} {A' : Q' → Type} {o' : Q' → Bool} {o q d h a m n} {F : Front R X U Y Key Pub V P S N α}
    (f : Fronts o q d h a m n F) {host : (c : Back ((G ⊕ X) ⊕ Z) X S N) → σ → Prog Q' A' (c.Reply (Hashes R X U V) Y Key Pub P × σ)} {k k' k'' : ℕ}
    (h₁ : ∀ j l s, Law.Calls o' (host (.pub j l) s) k) (h₂ : ∀ j l x s, Law.Calls o' (host (.label j l x) s) k')
    (h₃ : ∀ j s, Law.Calls o' (host (.key j) s) 0) (h₄ : ∀ σ j j' l s, Law.Calls o' (host (.prove σ j j' l) s) k'') (s) :
    Law.Own onPass o' host F s (k * a + k' * m + k'' * n) := by
  simpa [Fin.sum_univ_three] using own_sum (o := onPass) (o' := o') (h := host) (Finset.univ : Finset (Fin 3))
    ![onPub, onLabel, onProve] ![k, k', k'']
    (fun i _ x hx => by cases x <;> first | (fin_cases i <;> rfl) | cases hx)
    (fun x s hx => by cases x <;> first | exact (hx rfl).elim | simp [Fin.sum_univ_three, onPub, onLabel, onProve, *]) (p := F) (j := ![a, m, n])
    (fun i _ => by fin_cases i; exacts [f.pubs, f.labels, f.proofs]) s
variable [∀ g, Nonempty (R g)] [Nonempty U] [∀ z, Nonempty (V z)]
instance (c : (G ⊕ X) ⊕ Z) : Nonempty (Hashes R X U V c) := by rcases c with (_ | _) | _ <;> infer_instance
instance (c : Call ((G ⊕ X) ⊕ Z) X N) : Nonempty (c.Reply (Hashes R X U V) Y Key Pub P) := by cases c <;> infer_instance

theorem run_counted [NeZero N] (cut b) {A : Attacker R X U Y Key Pub V P N} {o q d h i l D} (hA : Queries o q d h A)
    (hi : ∀ x, (o (.inl (.inr x))).toNat ≤ i)
    (hl : i ≠ 0 → Law.Calls (· matches .lookup _) A l ∧ Law.Calls (fun | .lookup xs => D < xs.length | _ => false) A 0) :
    Counted onPass (onMark o) 1 q d (h + i * D * l) (run cut b A) := by
  have step (c : Call ((G ⊕ X) ⊕ Z) X N) (t : Books X Y Pub N) (hc : ¬ c matches .pass _) :
      Law.Calls (onMark o) (front (R := R) (U := U) (Key := Key) (V := V) (P := P) cut b c t) (i * match c with | .lookup xs => xs.length | _ => 0) := by
    cases c <;> simp only [front] <;> (try split) <;> (try trivial)
    case lookup.isFalse =>
      refine Hop.calls_add (m := 0) (calls_loop (fun x => ?_) _) fun _ => z_bind (z_call rfl) fun _ => trivial
      exact Hop.calls_add (m := 0) (Hop.calls_call _ (hi x)) fun _ => z_bind (z_call rfl) fun _ => trivial
    case rotate.isTrue =>
      exact z_bind (z_call rfl) fun _ => z_bind (z_loop fun _ => z_bind (z_call rfl) fun _ => trivial) fun _ =>
        z_bind (z_loop fun _ => z_call rfl) fun _ => trivial
    all_goals exact ⟨Nat.zero_le _, fun _ => trivial⟩
  have := counted_after (a' := onPass) (o' := onMark o) (n₁ := 0) (n := i * D * l) hA (host := front cut b)
    (fun | .pass c, s, _ => ⟨_, reads_call rfl id, rfl⟩)
    ((fun p => ⟨0, false, p, [], [], [], [], none⟩) <$> call (Back.pub 0 false)) (fun r t => (r, t.first))
    (Law.calls_map.2 (Hop.calls_call _ le_rfl)) fun s => by
      by_cases z : i = 0
      · subst z; rw [zero_mul, zero_mul]; exact own_zero (fun c t hc => Law.calls_mono (step c t hc) (Nat.zero_mul _).le) s
      refine own_bar (fun x hx => by cases x <;> first | exact ⟨rfl, rfl⟩ | cases hx) (fun c t hc hb => Law.calls_mono (step c t hc) ?_)
        (hl z).1 (hl z).2 s
      cases c <;> simp at hb ⊢
      exact Nat.mul_le_mul_left _ hb
  simpa [run] using this
theorem runLifts : RunLifts := by
  intro G X U Y Key Pub Z P R V _ _ _ N _ cut b A o q d h i l D m n hA hi hl hm hn
  refine ⟨run_counted cut b hA hi hl, ?_, hm, hn⟩
  · have step (c : Call ((G ⊕ X) ⊕ Z) X N) (t : Books X Y Pub N) (k : ℕ) : Law.Spends onPub
        (front (R := R) (U := U) (Key := Key) (V := V) (P := P) cut b c t) (k + (false).toNat + (N - 1 - t.gen)) fun r m => k + (N - 1 - r.2.gen) ≤ m := by
      cases c <;> simp only [front] <;> (try split) <;> (try exact le_rfl)
      case rotate.isTrue lt =>
        refine spends_ask (show 1 ≤ _ by omega) fun p => spends_none ?_ ?_
        · exact z_bind (z_loop fun _ => z_bind (z_call rfl) fun _ => trivial) fun _ => z_bind (z_loop fun _ => z_call rfl) fun _ => trivial
        · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
          show k + (N - 1 - (t.gen + 1)) ≤ _ - 1
          omega
      case lookup.isFalse =>
        exact spends_none (z_bind (z_loop fun _ => z_bind (z_call rfl) fun _ => z_bind (z_call rfl) fun _ => trivial) fun _ =>
          z_bind (z_call rfl) fun _ => trivial) (Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => le_rfl)
      all_goals exact spends_none (Law.calls_map.2 (z_call rfl)) fun _ => le_rfl
    refine ⟨Nat.pos_of_ne_zero (NeZero.ne N), fun p => Law.calls_map.2 ?_⟩
    exact Law.calls_mono (Transparency.calls_serve (o := fun _ => false) (fun t : Books X Y Pub N => N - 1 - t.gen) step (m := 0) _ (calls_none A))
      (show 0 + (N - 1 - _) ≤ N - 1 by omega)
variable [Nonempty Y] [Nonempty Pub]
instance (c : Back ((G ⊕ X) ⊕ Z) X S N) : Nonempty (c.Reply (Hashes R X U V) Y Key Pub P) := by cases c <;> infer_instance
theorem Fronts.layer {ω : Type} {o q d h a m n} {F : Front R X U Y Key Pub V P S N α} (f : Fronts o q d h a m n F)
    {host : (c : Back ((G ⊕ X) ⊕ Z) X S N) → ω → Front R X U Y Key Pub V P S N (c.Reply (Hashes R X U V) Y Key Pub P × ω)}
    (h₁ : ∀ c w, host (.pass c) w = (·, w) <$> call (Back.pass c)) (h₂ : ∀ (e : _ → Bool) c w, Law.Calls e (host c w) (e c).toNat) (w) :
    Fronts o q d h a m n (F.serve host w) :=
  ⟨counted_serve (n := 0) f.counted (fun | .pass c, s, _ => ⟨_, reads_call rfl id, h₁ c s⟩) w
    (own_zero fun c w hc => by cases c <;> first | exact h₂ _ _ _ | exact (hc rfl).elim),
    calls_serve_le (h₂ _) f.pubs w, calls_serve_le (h₂ _) f.labels w, calls_serve_le (h₂ _) f.proofs w⟩
theorem Fronts.map {β o q d h a m n} {F : Front R X U Y Key Pub V P S N α} (f : Fronts o q d h a m n F) (g : α → β) :
    Fronts o q d h a m n (g <$> F) := ⟨Counted.map f.counted g, Law.calls_map.2 f.pubs, Law.calls_map.2 f.labels, Law.calls_map.2 f.proofs⟩
theorem Fronts.stored {o q d h a m n} {F : Front R X U Y Key Pub V P S N α} (f : Fronts o q d h a m n F) (keep) :
    Fronts o q d h a m n (stored keep F) := by
  cases keep; exact f
  rw [stored_true]
  refine (f.layer (fun _ _ => rfl) (fun e c w => ?_) _).map _
  cases c <;> simp only [store]
  case prove => cases w.find? _; exacts [Law.calls_map.2 (Hop.calls_call _ le_rfl), trivial]
  all_goals exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
theorem Fronts.noting {o q d h a m n} {F : Front R X U Y Key Pub V P S N α} (f : Fronts o q d h a m n F) :
    Fronts o q d h a m n (noting F) := by
  rw [noting_eq]
  exact f.layer (fun _ _ => rfl) (fun e c w => by cases c <;> exact Law.calls_map.2 (Hop.calls_call _ le_rfl)) _
theorem calls_key {Q' : Type} {A' : Q' → Type} {o' : Q' → Bool} {o k i} {L : Labelling R U Y Key Pub} (t : Takes (X := X) (Z := Z) L o k i)
    {f : (g : G) → Prog Q' A' (R g)} (hf : ∀ g, Law.Calls o' (f g) (o (.inl (.inl g))).toNat) (j) :
    (∀ s, Law.Calls o' ((L.key j s).via f) k) ∧ ∀ s, Law.Calls o' ((L.keyless j s).via f) k :=
  ⟨fun | none => calls_via_one hf (t.1 j).1 | some _ => trivial, fun | none => calls_via_one hf (t.1 j).2 | some _ => trivial⟩
theorem draw_calls {Q' : Type} {A' : Q' → Type} (o' : Q' → Bool) (L : Labelling R U Y Key Pub) (p x) (T : List (X × Y)) :
    Law.Calls o' (L.draw p x T : Prog Q' A' _) 0 := by
  unfold draw; split; trivial; exact fun _ _ => trivial
variable (L : Labelling R U Y Key Pub) (T : Tester S (Key × Key) P V) (two : Bool) (t : ℕ)
/-- The calls of the distinguisher's back at messages. -/
theorem back_calls {μ : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key → Bool} {o k i ns} (tk : Takes L o k i) (hμ : ∀ c, μ (.inl (.pass c)) = o c)
    (hs : ∀ s u, Law.Calls (o <| .inr ·) (T.simulate s u) ns) :
    (∀ j l s, Law.Calls μ (back (N := N) L T two t (.pub j l) s) (k + (μ (.inl .pub)).toNat)) ∧
    (∀ j l x s, Law.Calls μ (back (N := N) L T two t (.label j l x) s) (k + max i (μ (.inl (.label x))).toNat)) ∧
    (∀ j s, Law.Calls μ (back (N := N) L T two t (.key j) s) 0) ∧ ∀ σ j j' l s, Law.Calls μ (back (N := N) L T two t (.prove σ j j' l) s) ns := by
  have key := calls_key (o' := μ) tk (f := fun g => call (R := Two (Tell.Reply (Hashes R X U V) Y Pub) fun _ : Key => Bool)
    (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))) fun g => Hop.calls_call _ (by rw [hμ])
  refine ⟨fun j l s => ?_, fun j l x s => ?_, fun _ _ => trivial, fun σ j j' l s =>
    Law.calls_map.2 (calls_via_one (fun z => Hop.calls_call _ (by rw [hμ])) (hs _ _))⟩ <;> simp only [back] <;> split
  · exact Law.calls_map.2 (Law.calls_mono ((key j).1 _) (by omega))
  · exact Law.calls_map.2 (Law.calls_mono ((key j).2 _) (by omega))
  · exact Law.calls_map.2 (Hop.calls_call _ (by omega))
  · exact Hop.calls_add ((key j).1 _) fun _ => ⟨by rw [hμ]; exact (tk.2 x).trans (le_max_left ..), fun _ => trivial⟩
  · exact Hop.calls_add ((key j).2 _) fun _ => Law.calls_map.2 (Law.calls_mono (draw_calls ..) (Nat.zero_le _))
  · exact Law.calls_map.2 (Hop.calls_call _ (by omega))
theorem reads_bind {Q β γ : Type} {A : Q → Type} {a o : Q → Bool} {p : Prog Q A β} {f : β → Prog Q A γ} {m n}
    (h : Reads a o p m) (h' : ∀ x, Reads a o (f x) n) : Reads a o (p >>= f) (m + n) := by
  have mono {δ} {p : Prog Q A δ} : ∀ {m n}, Reads a o p m → m ≤ n → Reads a o p n := by
    induction p with
    | ret => intros; trivial
    | draw => exact fun h => h.elim
    | ask x k ih => exact fun h e => ⟨h.1, h.2.1.trans e, fun r => ih r (h.2.2 r) (Nat.sub_le_sub_right e _)⟩
  induction p generalizing m with
  | ret a => exact mono (h' a) (Nat.le_add_left ..)
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, h.2.1.trans (Nat.le_add_right ..), fun r => mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem back_passes {μ : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key → Bool} {o} (h : (∀ c, μ (.inl (.pass c)) = o c) ∧ (∀ k, μ (.inr k) = false) ∨
      (∀ c, μ (.inl (.pass c)) = false) ∧ ∀ z, o (.inr z)) :
    Passes onPass (onMark o) Prober.oracle μ (back (N := N) L T two t) := by
  rintro ((c | z) | _ | _ | _ | _) s hx <;> try cases hx
  · exact ⟨_, reads_call rfl (h.elim (fun h => by simp [h.1, onMark]) fun h => by simp [h.1]), rfl⟩
  let e : ℕ := (∃ k, μ (.inr k) : Bool).toNat
  have key (j : Fin N) k : Reads Prober.oracle μ (isKey (R := R) (U := U) (V := V) t s.1 j k) (if j = t then e else 0) := by
    unfold isKey; split; trivial; split
    · rename_i c; rw [if_pos c.2]
      exact ⟨rfl, by cases m : μ (.inr k); simp; simp [e, show ∃ k, μ (.inr k) from ⟨k, m⟩], fun _ => trivial⟩
    · trivial
  have ans (b) : Reads Prober.oracle μ ((T.answer s.2.1 b z).via fun z => call (R := Two (Tell.Reply (Hashes R X U V) Y Pub) fun _ : Key => Bool)
      (Sum.inl (Tell.pass (Sum.inr z)))) (μ (.inl (.pass (.inr z)))).toNat := by
    unfold Tester.answer; cases T.set s.2.1 b z; exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
  refine ⟨_ >>= _, ?_, by rw [back, _root_.map_bind]⟩
  have : (if onMark (X := X) (S := S) (N := N) o (.pass (.inr z)) then 1 else 0) = e + (μ (.inl (.pass (.inr z)))).toNat + ((if o (.inr z) then 1 else 0) - (e + (μ (.inl (.pass (.inr z)))).toNat)) := by
    refine (Nat.add_sub_cancel' ?_).symm
    rcases h with h | h
    · by_cases c : o (.inr z) <;> simp [e, h.1, h.2, onMark, c]
    · simpa [e, h.1, h.2, onMark] using Bool.toNat_le _
  rw [this, add_assoc]
  refine reads_bind ?_ fun b => by simpa using reads_bind (ans b) (f := pure) fun _ => trivial
  cases (T.guess s.2.1 z).bind _; trivial
  simp only [Option.elim_some]
  split <;> rename_i x c
  · have := reads_bind (key x.2.1 x.1.1) (f := fun b => pure (x.1.1 = x.1.2 && b)) (n := e - if x.2.1 = t then e else 0) fun _ => trivial
    rwa [Nat.add_sub_cancel' (by split <;> simp)] at this
  · have := reads_bind (key x.2.1 x.1.1) fun b => reads_bind (key x.2.2 x.1.2) (f := fun b' => pure (b && b'))
      (n := e - ((if x.2.1 = t then e else 0) + if x.2.2 = t then e else 0)) fun _ => trivial
    rwa [← add_assoc, Nat.add_sub_cancel' (by split <;> split <;> first | exact (c (Fin.ext (by omega))).elim | simp)] at this

def oraC : Ask G Z S Unit → Bool | .prove .. => false | _ => true
def hashC : Ask G Z S Unit → Bool | .hash _ => true | _ => false
def proveC : Ask G Z S Unit → Bool | .prove .. => true | _ => false
theorem plays_of {G : Type} {RG : G → Type} {p : Asker RG V S Unit P α} {j q d h n} (a : Counted oraC hashC j q d h p) (b : Law.Calls proveC p n) :
    Vole.Plays j q d h n p := by
  constructor
  · convert a using 2 with c c <;> cases c <;> rfl
  · convert b using 2 with c; cases c <;> rfl
theorem asker_lifts (pubs : S → List Pub) {F : Front R X U Y Key Pub V P S N Prop} {q d h n}
    (c : Counted onPass (onMark Sum.isRight) 1 q d h F) (hn : Law.Calls onProve F n) : Vole.Plays 1 q d h n (asker L pubs F) := by
  have c' : Counted onPass (onMark Sum.isRight) 1 q d h (noting F) := noting_eq F ▸ counted_serve (n := 0) c
    (fun | .pass c, s, _ => ⟨_, reads_call rfl id, rfl⟩) _
    (own_zero fun c w hc => by cases c <;> first | exact (hc rfl).elim | exact Law.calls_map.2 (z_call rfl))
  have n' : Law.Calls onProve (noting F) n :=
    noting_eq F ▸ calls_serve_le (fun c w => by cases c <;> exact Law.calls_map.2 (Hop.calls_call _ le_rfl)) hn _
  have z (o : Ask (G ⊕ X) Z S Unit → Bool) (ho : ∀ g, o (.other g) = false) (p : Prog G R (Key × Pub)) :
      Law.Calls o (p.via fun g => call (R := Ask.Reply (Pubs R X U) V P) (Ask.other (Sum.inl g))) 0 := calls_via_zero (fun _ => z_call (ho _)) _
  refine plays_of (Counted.map (counted_serve (n := 0) c' (fun | .pass (.inl c), _, _ | .pass (.inr c), _, _ => ⟨_, reads_call rfl id, rfl⟩) _
    (own_zero fun c s hc => ?_)) _) (Law.calls_map.2 (calls_serve_le (fun c s => ?_) n' _))
  · rcases c with (_ | _ | _ | _ | _)
    exacts [(hc rfl).elim, Law.calls_map.2 (z _ (fun _ => rfl) _), z_bind (z _ (fun _ => rfl) _) fun _ => z_bind (z_call rfl) fun _ => trivial,
      trivial, Law.calls_map.2 (z_call rfl)]
  · rcases c with ((_ | _) | _ | _ | _ | _)
    exacts [Law.calls_map.2 (z_call rfl), Law.calls_map.2 (z_call rfl), Law.calls_map.2 (z _ (fun _ => rfl) _),
      z_bind (z _ (fun _ => rfl) _) fun _ => z_bind (z_call rfl) fun _ => trivial, trivial, Law.calls_map.2 (Hop.calls_one _)]
theorem lifts : Lifts := by
  intro G X U Y Key Pub Z P K S α R V _ _ _ _ _ _ N L rel Γ T pubs keep two t q d h a m n
  have nil {o : (G ⊕ X) ⊕ Z → Bool} (e : ∀ c, o (.inl c) = false) : Takes L o 0 0 :=
    ⟨fun j => by simp only [e]; exact ⟨calls_none _, calls_none _⟩, by simp [e]⟩
  have rest μ (h₁ : ∀ c, μ (.inl (.pass c)) = false) (h₂ : ∀ k, μ (.inr k) = false) := And.intro
    (back_calls (N := N) L T two t (μ := μ) (o := fun _ => false) (nil fun _ => rfl) h₁ fun _ _ => calls_none _)
    (show ∀ c s, Law.Calls μ (back (N := N) L T two t (.pass c) s) 0 from fun c s => by
      obtain ⟨f, r, e⟩ := back_passes (N := N) L T two t (o := fun _ => false) (.inl ⟨h₁, h₂⟩) (.pass c) s rfl
      exact e ▸ Law.calls_map.2 (calls_of_reads r))
  refine ⟨fun F o f => f.stored keep, fun F f => asker_lifts L pubs f.counted f.proofs, fun F => ⟨fun f => ?_, fun o k i f tk => ⟨fun np hp => ?_, fun ns r hs hr => ?_, ?_, ?_⟩⟩⟩
  · have c := back_calls (N := N) L T two t (μ := Sum.isRight) (o := fun _ => false) (nil fun _ => rfl) (fun _ => rfl) fun _ _ => calls_none _
    simpa [teller] using Counted.map (counted_serve f.counted (back_passes L T two t (.inr ⟨fun _ => rfl, fun _ => rfl⟩)) _
      (own_three f c.1 c.2.1 c.2.2.1 c.2.2.2)) Prod.fst
  · have g := f.noting.stored keep
    have key := calls_key (o' := o) tk (f := fun g => call (R := Hashes R X U V) (.inl (.inl g))) fun _ => Hop.calls_call _ le_rfl
    have := counted_serve (a' := all) (o' := o) g.counted (host := L.realBack Γ) (fun | .pass c, _, _ => ⟨_, reads_call rfl id, rfl⟩) (fun _ => none)
      (own_three g (k := k) (k' := k + i) (k'' := np) (fun j l s => Law.calls_map.2 (by simpa only [left, via_via, via_call] using (key j).1 _))
        (fun j l x s => Hop.calls_add (by simpa only [left, via_via, via_call] using (key j).1 _) fun _ => ⟨tk.2 x, fun _ => trivial⟩) (fun _ _ => trivial)
        fun σ j j' l s => by
          simp only [realBack]; split
          exacts [Law.calls_map.2 (calls_via_one (fun _ => Hop.calls_call _ le_rfl) (hp _ _)), trivial])
    simp only [add_assoc] at this ⊢
    exact Counted.map (Counted.map this Prod.fst) _
  · have c := back_calls (N := N) L T two t (μ := toMark o r) tk (fun _ => rfl) hs
    have := counted_serve f.counted (back_passes L T two t (μ := toMark o r) (.inl ⟨fun _ => rfl, fun _ => rfl⟩)) (Held.empty, T.start, [])
      (own_three f (k := k) (k' := k + i) c.1 (fun j l x s => (max_eq_left hr : max i r.toNat = i) ▸ c.2.1 j l x s) c.2.2.1 c.2.2.2)
    simp only [add_assoc] at this ⊢
    exact Counted.map this Prod.fst
  · have c := rest toPub (fun _ => rfl) fun _ => rfl
    refine Law.calls_map.2 (calls_serve_le (fun x s => ?_) f.pubs _)
    cases x; exacts [c.2 .., c.1.1 .., c.1.2.1 .., c.1.2.2.1 .., c.1.2.2.2 ..]
  · have c := rest (toMark (fun _ => false) true) (fun _ => rfl) fun _ => rfl
    refine Law.calls_map.2 (calls_serve_le (fun x s => ?_) f.labels _)
    cases x; exacts [c.2 .., c.1.1 .., c.1.2.1 .., c.1.2.2.1 .., c.1.2.2.2 ..]
end Vrf.Transparency.Post
