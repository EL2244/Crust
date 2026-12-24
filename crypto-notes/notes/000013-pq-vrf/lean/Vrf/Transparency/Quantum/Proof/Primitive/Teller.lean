import Vrf.Transparency.Quantum.Statement.Primitive
import Vrf.Transparency.Quantum.Proof.Lifts
import Vrf.Transparency.Proof.Costs
/-! # The distinguisher with calls to the primitive -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Labelling
variable {Ω C Q Q' G X U Y Key Pub Z P S α β σ : Type} {CA : C → Type} {A : Q → Type} {A' : Q' → Type} {R : G → Type} {V : Z → Type} {N : ℕ}
section Fix
variable (g : (c : C) → CA c)
theorem fix_right (p : Prog Q A α) : fix g (Core.right p) = p := by simp only [fix, Core.right, via_via, via_call]; exact via_self _
theorem fix_map (f : α → β) (p : Prog (C ⊕ Q) (Two CA A) α) : fix g (f <$> p) = f <$> fix g p := via_map ..
theorem fix_bind (p : Prog (C ⊕ Q) (Two CA A) α) (f : α → Prog _ _ β) : fix g (p >>= f) = fix g p >>= fun a => fix g (f a) := via_bind ..
theorem fix_pure (a : α) : fix g (pure a : Prog (C ⊕ Q) (Two CA A) α) = pure a := rfl
theorem fix_left (c : C) : fix g (call (Sum.inl c) : Prog (C ⊕ Q) (Two CA A) _) = pure (g c) := via_call ..
theorem fix_call (x : Q) : fix g (call (Sum.inr x) : Prog (C ⊕ Q) (Two CA A) _) = call x := via_call ..
theorem fix_serve {Q₀ : Type} {A₀ : Q₀ → Type} (p : Prog Q₀ A₀ α) (h : (x : Q₀) → σ → Prog (C ⊕ Q) (Two CA A) (A₀ x × σ)) (s : σ) :
    fix g (p.serve h s) = p.serve (fun x s => fix g (h x s)) s := via_serve ..
theorem fix_raise (p : Prog (C ⊕ G) (Two CA R) α) : fix g (raise p : Calls CA R X U Y Key Pub V α) =
    (fix g p).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g)))) := by
  simp only [fix, raise, via_via]; congr 1; funext c; cases c <;> simp; rfl
end Fix
theorem reads_right {a o : Q → Bool} {u : C → Bool} {p : Prog Q A α} {n} (h : Reads a o p n) :
    Reads (Sum.elim all a) (Sum.elim u o) (Core.right (R := CA) p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem calls_right' {o : Q → Bool} {u : C → Bool} {p : Prog Q A α} {n} (h : Law.Calls o p n) :
    Law.Calls (Sum.elim u o) (Core.right (R := CA) p) n := calls_via_one (fun _ => Hop.calls_call _ le_rfl) h
section
variable {L : Ω → Labelling R U Y Key Pub} {tab : Ω → (c : C) → CA c} {k : ℕ} (O : Calling CA L tab k) (ω₀ : Ω)
  (T : Tester S (Key × Key) P V) (two : Bool) (t : ℕ)
theorem Calling.fix_key (ω j) (s : Option (Key × Pub)) : fix (tab ω) (s.elim (raise (O.keygen j)) pure : Calls CA R X U Y Key Pub V _) =
    ((L ω).key j s).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g)))) := by
  cases s; exacts [by rw [Option.elim, fix_raise, O.keygen_eq]; rfl, rfl]
theorem Calling.fix_back (ω) (c : Back ((G ⊕ X) ⊕ C ⊕ Z) X S N) (s) :
    fix (tab ω) (O.back ω₀ T two t c s) = (fixFront (tab ω) (call c)).serve (Post.back (L ω) T two t) s := by
  obtain ⟨s, u⟩ := s
  rcases c with ((x | x | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [Calling.back, fixFront, via_call, serve_call, fix_right]
  · rfl
  · rw [fix_map, fix_left]; rfl
  · rfl
  · split <;> rename_i e
    · simp only [fix_map, O.fix_key, Post.back, e]
    · rw [fix_right]; simp only [Post.back, keyless, (O.same ω₀ ω).1]; cases e' : source two t j l <;> first | rfl | exact (e e').elim
  · split <;> rename_i e
    · simp only [fix_map, fix_bind, O.fix_key, Post.back, e, fix_raise, O.label_eq]; rfl
    · rw [fix_right]; simp only [Post.back, keyless, draw, (O.same ω₀ ω).1, (O.same ω₀ ω).2]
      cases e' : source two t j l <;> first | rfl | exact (e e').elim
  all_goals rfl
theorem Calling.fix_teller (ω) (F : Front R X U Y Key Pub (Two CA V) P S N α) :
    fix (tab ω) (O.teller ω₀ T two t F) = Post.teller (L ω) T two t (fixFront (tab ω) F) := by
  rw [Calling.teller, Post.teller, fix_map, fix_serve, fixFront, serve_via]
  simp only [O.fix_back, fixFront, via_call]
variable [∀ c, Nonempty (CA c)] [∀ g, Nonempty (R g)] [Nonempty U] [∀ z, Nonempty (V z)] [Nonempty Y] [Nonempty Pub]
instance (c : C ⊕ Z) : Nonempty (Two CA V c) := by cases c <;> infer_instance
/-- The calls at messages, for a mark `μ` that counts no call for keys or proofs, and `u` on the primitive. -/
theorem Calling.calls {μ : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key → Bool} (u : Bool) (i : ℕ) (hp : μ (.inl .pub) = false)
    (hk : ∀ g, μ (.inl (.pass (.inl (.inl g)))) = false) (hz : ∀ z, μ (.inl (.pass (.inr z))) = false)
    (hi : ∀ x, (μ (.inl (.pass (.inl (.inr x))))).toNat ≤ i ∧ (μ (.inl (.label x))).toNat ≤ i) : let ν := Sum.elim (fun _ => u) μ
    (∀ j l s, Law.Calls ν (O.back (N := N) ω₀ T two t (.pub j l) s) (k * u.toNat)) ∧
    (∀ j l x s, Law.Calls ν (O.back (N := N) ω₀ T two t (.label j l x) s) ((k + 1) * u.toNat + i)) ∧
    (∀ j s, Law.Calls ν (O.back (N := N) ω₀ T two t (.key j) s) 0) ∧
    ∀ σ j j' l s, Law.Calls ν (O.back (N := N) ω₀ T two t (.prove σ j j' l) s) 0 := by
  intro ν
  have b := back_calls (N := N) (L ω₀) T two t (μ := μ) (o := fun c => μ (.inl (.pass c))) (k := 0) (i := i) (ns := 0)
    ⟨fun j => by simp only [hk]; exact ⟨calls_none _, calls_none _⟩, fun x => (hi x).1⟩ (fun _ => rfl) fun _ _ => by simp only [hz]; exact calls_none _
  have r {β} {p : Prog (C ⊕ G) (Two CA R) β} {n} (h : Law.Calls Sum.isLeft p n) : Law.Calls ν (raise p : Calls CA R X U Y Key Pub V β) (n * u.toNat) := by
    cases u
    · exact calls_via_zero (fun c => by cases c <;> exact z_call (by simp [ν, hk])) _
    · rw [Bool.toNat_true, mul_one]; exact calls_via_one (fun c => by cases c <;> exact Hop.calls_call _ (by simp [ν, hk])) h
  have key j (s : Option (Key × Pub)) : Law.Calls ν (s.elim (raise (O.keygen j)) pure : Calls CA R X U Y Key Pub V _) (k * u.toNat) := by
    cases s; exacts [r (O.keygen_calls j), trivial]
  refine ⟨fun j l s => ?_, fun j l x s => ?_, fun _ _ => trivial, fun σ j j' l s => calls_right' (b.2.2.2 ..)⟩ <;> simp only [Calling.back] <;> split
  · exact Law.calls_map.2 (key ..)
  · exact calls_right' (Law.calls_mono (b.1 ..) (by simp [hp]))
  · exact Law.calls_mono (Hop.calls_add (key ..) fun _ => Hop.calls_add (m := 1 * u.toNat) (Hop.calls_call _ (hi x).1) fun _ =>
      Law.calls_map.2 (r (O.label_calls ..))) (by ring_nf; rfl)
  · exact calls_right' (Law.calls_mono (b.2.1 ..) (by have := (hi x).2; omega))
theorem Calling.passes {μ : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key → Bool} {o : (G ⊕ X) ⊕ C ⊕ Z → Bool} (u : Bool) (hu : ∀ c, u → o (.inr (.inl c)))
    (h : (∀ c, μ (.inl (.pass c)) = o (c.map id .inr)) ∧ (∀ k, μ (.inr k) = false) ∨
      (∀ c, μ (.inl (.pass c)) = false) ∧ ∀ z, o (.inr (.inr z))) :
    Passes onPass (onMark o) (Sum.elim all Prober.oracle) (Sum.elim (fun _ => u) μ) (O.back (N := N) ω₀ T two t) := by
  have b := back_passes (N := N) (L ω₀) T two t (μ := μ) (o := fun c => o (c.map id .inr)) h
  rintro ((x | c | z) | _ | _ | _ | _) s hx <;> try cases hx
  · obtain ⟨f, r, e⟩ := b (.pass (.inl x)) s rfl
    exact ⟨Core.right f, reads_right r, by rw [Calling.back, e]; exact via_map ..⟩
  · exact ⟨_, reads_call rfl (hu c), rfl⟩
  · obtain ⟨f, r, e⟩ := b (.pass (.inr z)) s rfl
    exact ⟨Core.right f, reads_right r, by rw [Calling.back, e]; exact via_map ..⟩
end
theorem callingTeller : CallingTeller := by
  intro Ω C G X U Y Key Pub Z P S CA R V _ _ _ _ _ _ N L tab k O ω₀ T two t F D
  refine ⟨fun ω => O.fix_teller ω₀ T two t ω F, fun q d h a m n => ⟨fun f => ⟨?_, ?_⟩, fun f => ?_⟩⟩
  · have c := O.calls (N := N) (X := X) ω₀ T two t (μ := isTest) true 0 rfl (fun _ => rfl) (fun _ => rfl) fun _ => ⟨le_rfl, le_rfl⟩
    have := counted_serve f.counted (O.passes ω₀ T two t (μ := isTest) true (fun _ _ => rfl) (.inr ⟨fun _ => rfl, fun _ => rfl⟩))
      (Held.empty, T.start, []) (own_three f c.1 c.2.1 c.2.2.1 c.2.2.2)
    simp only [Bool.toNat_true, mul_one, add_zero, zero_mul, ← add_assoc] at this
    exact this.map Prod.fst
  · have c := O.calls (N := N) (X := X) ω₀ T two t (μ := isLabel) false 1 rfl (fun _ => rfl) (fun _ => rfl) fun _ => ⟨Nat.zero_le _, le_rfl⟩
    refine Law.calls_map.2 (calls_serve_le (fun x s => ?_) f.labels _)
    cases x
    case pass x =>
      obtain ⟨f, r, e⟩ := O.passes (N := N) ω₀ T two t (μ := isLabel) (o := fun _ => false) false nofun (.inl ⟨fun _ => rfl, fun _ => rfl⟩) (.pass x) s rfl
      exact e ▸ Law.calls_map.2 (calls_of_reads r)
    exacts [by simpa [onLabel] using c.1 .., by simpa [onLabel] using c.2.1 .., c.2.2.1 .., c.2.2.2 ..]
  · have c := O.calls (N := N) (X := X) ω₀ T two t (μ := fun c => isInput c || isLabel c) false 1 rfl (fun _ => rfl) (fun _ => rfl)
      fun _ => ⟨le_rfl, le_rfl⟩
    have := counted_serve f.counted (O.passes ω₀ T two t (μ := fun c => isInput c || isLabel c) false nofun
      (.inl ⟨fun c => by rcases c with (_ | _) | _ <;> rfl, fun _ => rfl⟩)) (Held.empty, T.start, []) (own_three f c.1 c.2.1 c.2.2.1 c.2.2.2)
    simp only [Bool.toNat_false, mul_zero, zero_mul, zero_add, add_zero, one_mul] at this
    exact this.map Prod.fst
end Vrf.Transparency.Post
