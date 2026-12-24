import Vrf.Transparency.Statement.Intruder
import Vrf.Transparency.Statement.HiddenMany
import Vrf.Transparency.Statement.Agreement
import Vrf.Transparency.Statement.Rooted
import Vrf.Transparency.Statement.CascadeSimulator
/-! # The crate's shards, and pins for the wrappers around the games -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Core
/-- Shards of `n` rows, where a short one is filled by repeating the last row. -/
def filled {α : Type} (n : ℕ) (l : List α) : List (List α) :=
  ((List.finRange l.length).filter fun i => n ∣ i.val).map fun i : Fin l.length => List.ofFn fun j : Fin n =>
    l.get ⟨min (i + j) (l.length - 1), by have := i.2; omega⟩
/-- Witness: these shards are full, and meet the premises on shards of privacy and of correctness. -/
theorem filled_cuts {α : Type} (n : ℕ) (h : 0 < n) (l : List α) :
    (∀ s ∈ filled n l, s.length = n ∧ s ⊆ l) ∧ (∀ a, a ∈ l ↔ ∃ s ∈ filled n l, a ∈ s) ∧ filled 2 [0, 1, 2] = [[0, 1], [2, 2]] := by
  have sub : ∀ s ∈ filled n l, s.length = n ∧ s ⊆ l := fun s m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact ⟨List.length_ofFn, fun a m => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 m; exact List.get_mem ..⟩
  refine ⟨sub, fun a => ⟨fun m => ?_, fun ⟨s, m, e⟩ => (sub s m).2 e⟩, by decide⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.1 m
  have e := Nat.div_add_mod k n
  have := k.2
  refine ⟨_, List.mem_map.2 ⟨⟨n * (k / n), by omega⟩, by simp, rfl⟩, List.mem_ofFn.2 ⟨⟨k % n, Nat.mod_lt _ h⟩, congrArg _ (Fin.ext ?_)⟩⟩
  simp only; omega
/-- Witness: their number is at most that of full shards and one more. -/
theorem filled_count {α : Type} (n : ℕ) (l : List α) : (filled n l).length ≤ l.length / n + 1 := by
  have d : (((List.finRange l.length).filter fun i => n ∣ i.val).map fun i => i.val / n).Nodup :=
    ((List.nodup_finRange _).filter _).map_on fun a x b y e => Fin.ext <| by
      rw [← Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.1 x).2), e,
        Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.1 y).2)]
  have := (List.subperm_of_subset d (l₂ := List.range (l.length / n + 1)) fun a m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact List.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le))).length_le
  simpa [filled] using this
open Merkle in
/-- Pin: the points of a path are those that the client hashes, and the keys tried are those extracted. -/
theorem points_pin {Pk Y D N : Type} (T : Tree Pk Y D N) (pk : Pk) (π : Merkle.Path Y D N) :
    T.points pk π = .root pk (T.climb π (T.bits.zip π.sibs)).1 :: (T.climb π (T.bits.zip π.sibs)).2 ∧
    (∀ b s l, (T.climb π ((b, s) :: l)).2 =
      (if b π.y then .node s (T.climb π l).1 else .node (T.climb π l).1 s) :: (T.climb π l).2) ∧
    (T.climb π []).2 = (match π.leaf, π.other with
      | some d, _ => [.leaf π.y (T.hash (.wrap d)), .wrap d] | none, some o => [.leaf o.1 o.2] | none, none => []) ∧
    ∀ {Key : Type} (w : List (Key × Key)) k, k ∈ keys w ↔ ∃ x ∈ w, k = x.1 ∨ k = x.2 :=
  ⟨rfl, fun _ _ _ => rfl, by unfold Tree.climb Tree.bottom; cases π.leaf <;> cases π.other <;> rfl, by simp [keys]⟩
section
open Labelling
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K)
/-- Pin: the real back, call by call, and the real world around it. -/
theorem real_back : (L.realBack (X := X) (N := N) Γ = fun
      | .pass c, s => (·, s) <$> call c
      | .pub j _, s => (fun k => (k.2, Function.update s j (some k))) <$> left (left (L.key j (s j)))
      | .label j _ x, s => do
          let k ← left (left (L.key j (s j))); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, s)
      | .key j, s => pure ((s j).map (·.1), s)
      | .prove σ j j' _, s => match s j, s j' with
        | some k, some k' => (·, s) <$> own (Γ.prove σ (k.1, k'.1))
        | _, _ => pure (none, s)) ∧
    (∀ F : Front R X U Y Key Pub V P S N α, L.real Γ F = Prod.fst <$> F.serve (L.realBack Γ) fun _ => none) ∧
    ∀ (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z)), world E νX ν = rom (beside E (.random νX)) ν :=
  ⟨by funext c s; cases c <;> rfl, fun _ => rfl, fun _ _ _ => rfl⟩
/-- Pin: the game of one generation. -/
theorem fresh_pin (E : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V)) (j : ℕ) (D : Teller R X U Y Pub V Prop) : L.fresh E j D =
      E.Pr (Prod.fst <$> D.serve (fun
        | .pass c, s => (·, s) <$> call c
        | .pub, s => (fun k => (k.2, some k)) <$> left (left (L.key j s))
        | .label x, s => do
          let k ← left (left (L.key j s)); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, some k)) none) -
      E.Pr (Prod.fst <$> D.serve (fun
        | .pass c, s => (·, s) <$> call c
        | .pub, s => (fun p => (p, some p, s.2)) <$> left (left (L.keyless j s.1))
        | .label x, s => do
          let p ← left (left (L.keyless j s.1)); (fun r => (r.1, some p, r.2)) <$> L.draw p x s.2) (none, [])) := rfl
end
/-- Pin: the games of the assumptions. -/
theorem assumptions_pin {Q Key F : Type} {A : Q → Type} {r d : ℕ} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] (E : Env Q A)
    (f : Key → F → F) (π : Key → Equiv.Perm F) :
    (∀ D, weakPrf E f D =
      E.Pr (do let k ← sample (unif Key); D.via fun | .inl c => call c | .inr _ => (fun a => (a, f k a)) <$> sample (unif F)) -
      E.Pr (D.via fun | .inl c => call c | .inr _ => sample (unif (F × F)))) ∧
    (∀ D : Prog (Q ⊕ Unit) (Two A fun _ => Fin r → F × F) Prop, manyWeak E f D =
      E.Pr (D.via fun
        | .inl c => call c
        | .inr _ => sample ((unif Key).bind fun k => (unif (Fin r → F)).map fun a i => (a i, f k (a i)))) -
      E.Pr (D.via fun | .inl c => call c | .inr _ => sample (unif (Fin r → F × F)))) ∧
    (∀ D : Prog (Q ⊕ Plant F d) (Two A (Plant.Reply r)) Prop, planted E π D =
      E.Pr (D.via fun | .inl c => call c | .inr c => sample (c.real π r)) -
      E.Pr (D.via fun | .inl c => call c | .inr c => sample (unif (c.Reply r)))) ∧
    ∀ c : Plant F d, c.real π r = (unif Key).bind fun k => (unif (Fˣ × F)).bind fun a => (unif (Fin r → F)).bind fun x =>
      .pure (a, fun u : c.2.1 => label π ⟨c.1, k, a.1, a.2⟩ u, fun i => (x i, π k (x i))) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- Pin: a server wins if all its proofs verify and the claim fails, and each audit game is of this form. -/
theorem wins_pin {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type} (L : Labelling R₀ U Y Key Pub)
    (pub : Pk → Pub) (T : Merkle.Tree Pk Y D N) (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V)) :
    (∀ {S W α} {rel : S → W → Prop} (Γ : System rel V P K) (B : World R V α) l win, wins Γ E B l win =
      E.Pr (B >>= fun a => Γ.verdicts (l a) >>= fun ok => pure ((∀ v ∈ ok, v = true) ∧ win a))) ∧
    (∀ B, Agreement.Twice.forks L pub T Γ E B = wins Γ E B (·.proofs) fun o =>
      Agreement.Looks pub T (o.proofs.map (·.1)) o.root o.u o.a ∧ Agreement.Looks pub T (o.proofs.map (·.1)) o.root o.u o.a' ∧
        o.a.2.leaf ≠ o.a'.2.leaf) ∧
    ∀ B, Agreement.Run.forks L pub T Γ E B = wins Γ E B (·.proofs) fun o => o.Passes pub T (o.proofs.map (·.1)) ∧ ¬ o.Agrees :=
  ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
open Anchored in
/-- Pin: the same for Theorem 3, where the challenges are hashed from the server's output. -/
theorem forks_pin {X Key S F Sh C Sd A P K Z G N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
    (c : Cipher Key F Sh) (H : Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N) (Γ : System (c.rel (S := S)) V P K)
    (E : Env ((G ⊕ Closing S F C A) ⊕ Z) (Two (Others R S F C A Sd) V)) (m : ℕ) :
    (∀ {O} (f : O → Fork X Key S F Sh C A P n) (B : World (Others R S F C A Sd) V O), challenged f B =
      B >>= fun o => (o, ·) <$> each n fun i => call (Sum.inl (Sum.inr (closing ((f o).g i.castSucc) ((f o).g i.succ))))) ∧
    (∀ B : World _ V (Fork X Key S F Sh C A P n), forks c H Γ E B m = wins Γ E (challenged id B) (·.1.proofs) fun r =>
      (∀ i, 2 * (r.1.g i).entries.length ≤ m) ∧ r.1.Passes c H (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees c H) ∧
    ∀ B : World _ V (Rooted X Key S F Sh C A P N n), Rooted.forks c H T Γ E B m =
      wins Γ E (challenged Rooted.toFork B) (·.1.proofs) fun r =>
        (∀ i, 2 * (r.1.g i).entries.length ≤ m) ∧ r.1.Passes c H T (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees c H :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
open Anchored in
/-- Pin: an entry is sealed under the key cut from the generation's value at its first point. -/
theorem sealed_pin {X Key S F Sh C Sd Z P α : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} (c : Cipher Key F Sh) :
    (∀ T : Server X Key S F Sh C P Sd V N α, sealed c T = T.via fun
      | .inl q => call q
      | .inr (j, late, _, p, y) => points p y >>= sealAt c j late p y) ∧
    ∀ j late p y h, (sealAt c j late p y h : Below X Key S F Sh C P Sd V N _) = firstPoint p y >>= fun h₀ =>
      call (Transparency.Back.label j late (Arg.entry p y)) >>= fun z : F => pure (c.cut z, Fin.cons h₀ h, fun i => c.E (c.cut z) (h i)) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
open Cascade Quantum in
/-- Pin: the real and the simulated world of the cascade, and the two side terms of its bounds. -/
theorem cascade_worlds {Q J : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} [NeZero N] (asked : Bool) (tag : Fin N → S.PK → J)
    (μ : PMF S.In) (b : Bool) (A : Cascade.Attacker S N J) (E : Env Q R) :
    Cascade.real asked tag μ b A E = (Keys S N asked).real E (fun k => Prod.fst <$> aside (fun _ => μ)
      ((Cascade.run asked tag k b A).via (Cascade.back asked tag μ k false))) ∧
    simulated asked tag μ A = (fun k => aside (fun _ => μ)
      (Prod.fst <$> (Prod.fst <$> (A k).serve leaks ⟨0, [], [], [], []⟩).serve (simulator asked tag μ k) ([], fun _ => none))) ∧
    plain A = (fun k => (A k).via fun | .challenge .. => pure none | c => call c) ∧
    gap asked tag μ b A E = (Keys S N asked).chance E
      (fun r s => anyOf r.2.hidden fun e => (· = none) <$> (Keys S N asked).output s.1 e s.2.1) (play asked tag μ b A true) ∧
    clash asked tag E = E.Pr ((fun y => ¬ Function.Injective fun j => tag j (y.1 j)) <$> (Keys S N asked).start) ∧
    users S N asked = S.lasting N true asked ∧ One S asked = S.system (S.lasting 1 true asked) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Vrf.Transparency.Witness
