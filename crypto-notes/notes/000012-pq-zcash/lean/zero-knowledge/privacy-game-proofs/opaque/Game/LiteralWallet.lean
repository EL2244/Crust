import Game.LiteralWitnesses
import Game.RecursivePasses
/-! # The bound for the wallet with the literal tests, up to a collision that the finder finds -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {H : Hash Nat} {ws ws' : List Wit} {ch : Chain}
  {ω : K Tag Nat → Nat} {b held : Bool} {C : Pub (sig U)} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ER" => envR (U := U) S ω
local notation "HH" => Env.H (envR (U := U) S ω)
local notation "SC" => scheme (U := U) P S R
local notation "LT" => lit (U := U) P S R held
variable {X : Pub (sig U) → Query (sig U) → Bool} {N Q : Nat} {Z : Bool → Nat}
theorem game_eq (hP : P.Ok) (hX : ∀ C q, X C q → Xs P [0] C q) (A : Adv G) : ∀ {C σ ws}, Sound A → LInv P S ws ω b C σ →
    Clean HH (trace P S R X ω b A C σ ws) → game P.E P.M LT X ω b A C σ = game P.E P.M SC X ω b A C σ := by
  induction A with
  | out => intros; rfl
  | call c k ih =>
    intro C σ ws s I g
    refine ih _ (s.2 _) (I.grow (List.subset_append_left ..) (x := fun x m => ?_)) g
    cases c <;> simp only [lit, scheme, Box.addV, Box.addS] at m
    · exact .inl m
    · refine (Multiset.mem_add.1 m).symm.imp_right fun m => ?_
      split at m; swap; cases m
      cases List.mem_singleton.1 m; exact .inl ⟨_, List.mem_append_right _ (.head _), And.right ‹_›⟩
    · refine .inl ((Multiset.mem_add.1 m).resolve_left ?_)
      split <;> nofun
    · split at m; swap; exact .inl m
      rename_i c
      refine (Multiset.mem_add.1 m).symm.imp_right fun m => ?_
      cases List.mem_singleton.1 m
      exact Known.mono' (.inr ((I.box _ c.1).at c.2.1)) (List.subset_append_left ..)
    · exact absurd rfl (s.1 _ _ _)
  | query q k ih =>
    intro C σ ws s I g
    simp only [game, trace] at g ⊢
    split
    · rename_i al
      rw [if_pos al] at g
      obtain ⟨e, J⟩ := step_eq (R := R) (held := held) hP I
        (hX C q (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 al).1).1) al fun l e =>
          g.mono (by rw [e]; simp)
      rw [e]; exact ih _ (s _) J (g.mono (List.subset_append_right ..))
    · rw [if_neg ‹_›] at g
      exact ih _ (s _) (LInv.after (I.grow (List.subset_append_left ..))) (g.mono (List.subset_append_right ..))
/-- **The two wallets play alike**, or the finder names two calls of its list that collide, or one with value 0. -/
theorem lit_eq (hP : P.Ok) (hL : P.L + 1 < 2 ^ P.d') (hX : ∀ C q, X C q → Xs P [0] C q) (A : Adv G) (hA : Sound A) :
    UpTo HH (found P S R X ω b A) (play P.E P.M LT X ω b A = play P.E P.M SC X ω b A) := by
  have f : forms (fullChain P []) = [] := List.eq_nil_iff_forall_not_mem.2 fun x m => by
    obtain ⟨b, hb, hY⟩ := mem_forms.1 m
    have := List.mem_of_getElem? hb
    simp [fullChain] at this; simp [this] at hY
  exact upTo_iff.2 (game_eq hP hX A hA ⟨show Mined P _ _ (fullChain P []) from ⟨⟨by simpa [fullChain] using hL, by simp [fullChain, leaves],
    by rw [f]; nofun, by rw [N4, shown, f]; exact .nil⟩, by rw [N6, f]; exact .nil, by rw [f]; nofun⟩, nofun, nofun,
    fun _ => none, [], ⟨nofun, .nil⟩, nofun⟩)
/-- the tests of lit's Pay are those of Plan -/
theorem ok_iff {K q} : (q.ins.map (cmOf H ·.2)).Nodup ∧ Ok' P H K q ↔ q.Ok P H K := by
  simp only [Ok', Req.Ok, cmOf]; tauto
variable (P S R X N) in
/-- the probability that the finder succeeds on side b -/
def wins (l : List (K Tag Nat)) (A : Adv G) (b : Bool) : ℚ :=
  Ex N l fun ω => if (finder (envR (U := U) S ω).H (found P S R X ω b A)).isSome then 1 else 0
theorem lit_le (hP : P.Ok) (hL : P.L + 1 < 2 ^ P.d') (hX : ∀ C q, X C q → Xs P [0] C q) (A : Adv G) (hA : Sound A) (l) :
    advantage P.E P.M LT X N l A ≤ advantage P.E P.M SC X N l A + wins P S R X N l A false + wins P S R X N l A true := by
  have one : ∀ (S₁ S₂ : Scheme G) b, (∀ ω, UpTo (envR (U := U) S ω).H (found P S R X ω b A)
      (play P.E P.M S₁ X ω b A = play P.E P.M S₂ X ω b A)) → Ex N l (fun ω => if play P.E P.M S₁ X ω b A = b then 1 else 0) ≤
      Ex N l (fun ω => if play P.E P.M S₂ X ω b A = b then 1 else 0) + wins P S R X N l A b := fun S₁ S₂ b h => by
    rw [wins, ← Ex_add]
    refine Ex_mono l fun ω => ?_
    rcases h ω with e | ⟨_, e, -⟩ <;> rw [e] <;> split <;> split <;> simp
  have a := fun b => one LT SC b fun ω => lit_eq hP hL hX A hA
  have c := fun b => one SC LT b fun ω => (lit_eq hP hL hX A hA).imp_left .symm
  have := a false; have := a true; have := c false; have := c true
  have := le_abs_self (Ex N l (fun ω => if play P.E P.M SC X ω false A = false then 1 else 0) +
    Ex N l (fun ω => if play P.E P.M SC X ω true A = true then 1 else 0) - 1)
  have := neg_abs_le (Ex N l (fun ω => if play P.E P.M SC X ω false A = false then 1 else 0) +
    Ex N l (fun ω => if play P.E P.M SC X ω true A = true then 1 else 0) - 1)
  simp only [advantage, Ex_add, abs_le]; constructor <;> linarith
theorem owner_of {c : List (Fin 3)} (h : 0 ∈ c) (C : Pub G) (q) (x : Xs P c C q) : Xs P [0] C q := by
  cases q <;> simp only [Xs, decide_eq_true_eq, List.forall_mem_singleton] at x ⊢
  exacts [fun d y m => x d y m 0 h, fun y m => x y m 0 h]
/-- **The plain wallet with the literal tests**: One owner, Ground, Age; A makes no free call. -/
theorem lit_plain (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv G) (hA : Sound A)
    (h1 : R.last = fun _ => none) (h2 : R.grid = none)
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M LT (Xs P [0, 1, 2]) N l A ≤ 2 * Q * (Z false + Z true) / N +
      wins P S R (Xs P [0, 1, 2]) N l A false + wins P S R (Xs P [0, 1, 2]) N l A true :=
  (plain hP hS hL hN A h1 h2 hb hc).imp fun _ g l hl => (lit_le hP hL (owner_of (.head _)) A hA l).trans (by
    have := g l hl; linarith)
/-- the same for every host, with its clauses -/
theorem lit_passes (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv G) (hA : Sound A)
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M LT (Recursive.X P R) N l A ≤ 2 * Q * (Z false + Z true) / N +
      wins P S R (Recursive.X P R) N l A false + wins P S R (Recursive.X P R) N l A true :=
  (passes hP hS hL hN A hb hc).imp fun _ g l hl => (lit_le (X := Recursive.X P R) hP hL (fun C q x =>
    owner_of (.head _) C q (Bool.and_eq_true_iff.1 x).1) A hA l).trans (by have := g l hl; linarith)
#print axioms lit_plain
#print axioms lit_passes
end PrivacyGame.Recursive
