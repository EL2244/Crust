import HashSignerSecurity.SignerCorrect
import HashSignerSecurity.DerivedSeeds
import Games.N000012.Served
/-! Note 000012, the signer of the recursive design with random functions: `eufW` bounds EUF-CMA under the random oracle, for the quantum forgers from note 000005. -/
open Sylvanite Sylvanite.Quantum ENNReal Finset Classical HashSigs QuantumVerifier BigOperators TowerField Leaf CompiledCircuits
open HashSigs.OracleWorlds
open HashSigs.QuantumForgery (Hs prob nq nc)
open WordSigSet (Sig)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Wide
variable (c : Cf) (S : WordSigSet.Set) {U : Type}

/-- The oracle: the hash `H` and the keyed function `B`. -/
abbrev Oracle : (Dg × Pt) ⊕ Dg × Xb → Type := fun _ => QuantumVerifier.Out

/-- The oracle and the seeds as a world of the note. -/
def world : (∀ q, Oracle q) × (U → Dg) ≃ W1 U where
  toFun ω := (ω.2, fun x => ω.1 (.inr x), fun x => ω.1 (.inl x))
  invFun ω := (Sum.elim ω.2.2 ω.2.1, ω.1)
  left_inv ω := Prod.ext (funext fun q => by cases q <;> rfl) rfl
  right_inv _ := rfl

/-- The scheme for the keys `U`: a public key is the parameter with the root. The signer takes no option. -/
def functions (U : Type) : Functions Oracle (U → Dg) U (Dg × Dg) Unit (U × Dg) (Sig K) where
  pub f t u := (((world (f, t)).sub c S u 1).1, (world (f, t)).ak c S u)
  sign f t _ m := (world (f, t)).sg c S m.1 m.2
  ok f pk m σ := verify c S (fun p l => f (.inl (p, pt l))) (pk m.1).2 m.2 σ

/-- Signatures verify. -/
theorem verifies (o : S.Ok) (f t m σ) (h : (functions c S U).sign f t () m = some σ) : (functions c S U).ok f ((functions c S U).pub f t) m σ :=
  sign_ok' o (fun _ _ => WordSigSet.thr_len ..) h

def calls : Calls Oracle U (Dg × Dg) Unit (U × Dg) (Sig K) (Q1 U) A1 where
  hash | .inl x => .evH x | .inr x => .evB x
  value | _, .out o => o | _, _ => Classical.arbitrary _
  key := .pub
  pub | .pub p k => (p, k) | _ => Classical.arbitrary _
  sign _ m := .sign m.1 m.2
  sig | .sig σ => σ | _ => none
  msg | .sign u m => some (u, m) | _ => none
  msg_hash q := by cases q <;> rfl
  msg_key _ := rfl
  msg_sign _ _ := rfl

variable {c S} [Fintype U] {Z : Scheme _ Oracle (U × Dg) _ _ _} (hZ : (functions c S U).Computes (PMF.pure ()) Z) {G : Quantum.Reg _}
  (B : QuantumForger _ G _ (U × Dg) _) {q e s : ℕ} (hq : ∀ pk, (B pk).Cost (weight 1 fun _ => 0) q)
  (he : ∀ pk, (B pk).Cost (weight 0 hashes) e) (hs : ∀ pk, (B pk).Cost (weight 0 signs) s)
include hZ hq he hs

/-- The note's game contains EUF-CMA, with the same counts. -/
theorem contains (σ₀ : Sig K) : ∃ (G' : QuantumForgery.Reg _ _) (p : QuantumForgery.Prog G' _) (ψ : G'.St), (∀ x, (G'.pt x).isEval = true) ∧ ‖ψ‖ = 1 ∧
    nq p q ∧ nc (·.isEval = true) p e ∧
    (rom (unif _) (Z.euf (meaning B)) true).toReal ≤ 𝔼 ω : W1 U, prob (fun _ => ω.ans c S) (ω.Wins c S fun _ => s) p [] ψ := by
  obtain ⟨p, ψ, a, b, d, le⟩ := N000012.contains (C := calls) hZ world (g := fun ω => ω.ans c S)
    (fun _ => ⟨fun q => by cases q <;> rfl, fun _ => rfl, fun _ _ => rfl⟩) σ₀ (·.isEval = true) (fun _ => nofun) (fun _ _ => nofun)
    (fun o => (o.1.1, o.1.2, o.2)) (fun ω => ω.Wins c S fun _ => s) (fun ω o θ ok fresh few made _ =>
      ⟨ok, fun ⟨_, h⟩ => (by rcases made _ h with ⟨_ | _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h),
        fun ⟨_, h⟩ => fresh (List.mem_filterMap.2 ⟨_, h, rfl⟩),
        (ncard_le θ (Q1.sign o.1.1) (fun _ _ h => by cases h; rfl) fun _ => rfl).trans few⟩) B hq he hs
  exact ⟨_, p, ψ, fun _ => (fun y => by cases y <;> rfl : ∀ y, Q1.isEval (calls.hash y) = true) _, a, b, d, le⟩

/-- The note's bound, for `q` quantum queries, `e` classical ones and `s` signatures. -/
theorem bound [Fact (Fit S)] (σ₀ : Sig K) : √(rom (unif _) (Z.euf (meaning B)) true).toReal ≤ QuantumVerifier.bound S U q (e + nVf S) fun _ => s := by
  obtain ⟨G', p, ψ, a, b, d, f, le⟩ := contains hZ B hq he hs σ₀
  exact (Real.sqrt_le_sqrt le).trans (eufW a b id d f _)

omit hZ hq he hs
/-- At the note's parameters, for up to `2 ^ 30` keys and `2 ^ 64` signatures. -/
theorem bits (ctx) (hU : crd U ≤ 2 ^ 30) {Z} (hZ : (functions c (.of c ctx WordSigSet.std) U).Computes (PMF.pure ()) Z) (σ₀ : Sig K)
    (hq : ∀ pk, (B pk).Cost (weight 1 fun _ => 0) q) (he : ∀ pk, (B pk).Cost (weight 0 hashes) e)
    (hs : ∀ pk, (B pk).Cost (weight 0 signs) (2 ^ 64)) : √(rom (unif _) (Z.euf (meaning B)) true).toReal ≤
      q * (10053 / 10000 / 2 ^ 75) + √((e + 3072) * (1011 / 1000 / 2 ^ 152) + crd U ^ 2 / 2 * (5 / 2 ^ 256)) := by
  obtain ⟨G', p, ψ, a, b, d, f, le⟩ := contains hZ B hq he hs σ₀
  exact (Real.sqrt_le_sqrt le).trans (by
    simpa using eufW_std (c := c) a b id d f ctx univ (by exact_mod_cast hU) (hU.trans (by norm_num)))

section seeds
open SeedDerive
variable {D C S₀ Lab A B : Type} [Fintype D] [Fintype C] [Nonempty C] [Fintype S₀] [Nonempty S₀] [Fintype Lab] [Nonempty Lab] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] {r : ℕ} (law : D → C → S₀) (label : Fin r ↪ Lab)

/-- The oracle has two more functions, which derive a key from a master and a label, and a seed from the key. -/
abbrev Derive (S₀ Lab A B : Type) : (((Dg × Pt) ⊕ Dg × Xb) ⊕ Dg) ⊕ S₀ → Type :=
  SumR (SumR Oracle fun _ => (Unit → Dg) × B) fun _ => (Lab → Dg) × A

instance : ∀ q, Fintype (Derive S₀ Lab A B q) | .inl (.inl _) => inferInstance | .inl (.inr _) => inferInstance | .inr _ => inferInstance
instance : ∀ q, Nonempty (Derive S₀ Lab A B q) | .inl (.inl _) => inferInstance | .inl (.inr _) => inferInstance | .inr _ => inferInstance

/-- The game of the note for these seeds. -/
abbrev game (c S) (S₀ Lab A B : Type) [Fintype S₀] [Nonempty S₀] [Fintype Lab] [Nonempty Lab] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (r s : ℕ) :=
  ((base c S s).derive Dg Unit B 1).derive S₀ Lab A r

def tables : (∀ q, Derive S₀ Lab A B q) × (D → C) ≃
    ((((Dg × Xb → QuantumVerifier.Out) × (Dg × Pt → QuantumVerifier.Out)) × (Dg → (Unit → Dg) × B)) × (S₀ → (Lab → Dg) × A)) × (D → C) where
  toFun ω := ((((fun x => ω.1 (.inl (.inl (.inr x))), fun x => ω.1 (.inl (.inl (.inl x)))), fun x => ω.1 (.inl (.inr x))), fun x => ω.1 (.inr x)), ω.2)
  invFun ω := (fun | .inl (.inl (.inl x)) => ω.1.1.1.2 x | .inl (.inl (.inr x)) => ω.1.1.1.1 x | .inl (.inr x) => ω.1.1.2 x | .inr x => ω.1.2 x, ω.2)
  left_inv ω := Prod.ext (funext fun q => by rcases q with ((_ | _) | _) | _ <;> rfl) rfl
  right_inv _ := rfl

/-- Account `j` of device `d` has the seed that the master of `d` and the label of `j` give. -/
def seeds (f : ∀ q, Derive S₀ Lab A B q) (t : D → C) (u : D × Fin r) : Dg := (f (.inl (.inr ((f (.inr (law u.1 (t u.1)))).1 (label u.2))))).1 ()

variable (c S) in
/-- The scheme for `r` accounts on each device. -/
def derived : Functions (Derive S₀ Lab A B) (D → C) (D × Fin r) (Dg × Dg) Unit ((D × Fin r) × Dg) (Sig K) where
  pub f t := (functions c S _).pub (fun q => f (.inl (.inl q))) (seeds law label f t)
  sign f t := (functions c S _).sign (fun q => f (.inl (.inl q))) (seeds law label f t)
  ok f := (functions c S _).ok fun q => f (.inl (.inl q))

variable (c S) in
def uses (s : ℕ) : Calls (Derive S₀ Lab A B) (D × Fin r) (Dg × Dg) Unit ((D × Fin r) × Dg) (Sig K)
    (Qy D (game c S S₀ Lab A B r s).X (game c S S₀ Lab A B r s).Y) ((game c S S₀ Lab A B r s).A ⊕ S₀) where
  hash := .ev
  value
    | .inl (.inl _), .inl (.inr (.inl (.inr (.inl (.out o))))) => o
    | .inl (.inr _), .inl (.inr (.inl (.inr (.inr o)))) => o
    | .inr _, .inl (.inr (.inr o)) => o
    | _, _ => Classical.arbitrary _
  key u := .use u.1 (label u.2, (), none)
  pub | .inl (.inl (.inl (.pub p k, _), _)) => (p, k) | _ => Classical.arbitrary _
  sign _ m := .use m.1.1 (label m.1.2, (), some m.2)
  sig | .inl (.inl (.inl (.sig σ, _), _)) => σ | _ => none
  msg | .use d (l, _, some m) => if h : ∃ j, label j = l then some ((d, h.choose), m) else none | _ => none
  msg_hash _ := rfl
  msg_key _ := rfl
  msg_sign _ m := (dif_pos ⟨_, rfl⟩).trans (by rw [label.injective (Exists.choose_spec (⟨_, rfl⟩ : ∃ j, label j = label m.1.2))])

/-- `euf_seeds` for labels fixed in advance: masters are guessed with chance at most `μ`. -/
theorem seeds_bound (ctx) [Nonempty (D × Fin r)] (hU : crd (D × Fin r) ≤ 2 ^ 30) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun y => law d y = x) ≤ μ)
    {Z} (hZ : (derived (A := A) (B := B) c (.of c ctx WordSigSet.std) law label).Computes (PMF.pure ()) Z) (σ₀ : Sig K) {G}
    (F : QuantumForger _ G _ ((D × Fin r) × Dg) _) {q e} (hq : ∀ pk, (F pk).Cost (weight 1 fun _ => 0) q) (he : ∀ pk, (F pk).Cost (weight 0 hashes) e)
    (hs : ∀ pk, (F pk).Cost (weight 0 signs) (2 ^ 64)) : let a := crd (D × Fin r) * (1 / crd Dg)
    √(rom (unif _) (Z.euf (meaning F)) true).toReal ≤ 2 * q * (√(crd D * μ) + (√a + 10053 / 10000 / 2 ^ 76)) +
      √(e * (crd D * μ + (a + 1011 / 1000 / 2 ^ 152)) + (1 / 2 ^ 140 + crd (D × Fin r) ^ 2 * (1 / crd Dg) + crd D ^ 2 * μ)) := by
  intro a
  let X := game c (.of c ctx WordSigSet.std) S₀ Lab A B r (2 ^ 64)
  obtain ⟨p, ψ, h₁, h₂, h₃, le⟩ := N000012.contains (C := uses c _ label (2 ^ 64)) hZ tables (g := fun ω => X.ans ω.1 fun u => law u (ω.2 u))
    (fun _ => ⟨fun q => by rcases q with ((_ | _) | _) | _ <;> rfl, fun _ => rfl, fun _ _ => rfl⟩) σ₀ Qy.isEv (fun _ => id) (fun _ _ => id)
    (fun o => (o.1.1.1, label o.1.1.2, (), o.1.2, o.2)) (fun ω => X.Wins ω.1 fun u => law u (ω.2 u)) (fun ω o θ ok fresh few made keys => by
      have no (d) {η} (s : η ⊆ θ) : ¬ asked η (.corrupt d) := fun ⟨_, h⟩ => by rcases made _ (s h) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      have mem {d l x} (h : asked θ (.use d (l, x))) : l ∈ Set.range label := by
        obtain ⟨_, h⟩ := h; rcases made _ h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h <;> exact ⟨_, rfl⟩
      refine ⟨⟨⟨⟨ok, fun ⟨_, h⟩ => fresh (List.mem_filterMap.2 ⟨_, h, (uses c _ label _).msg_sign () o.1⟩)⟩, none, keys o.1.1⟩, _, keys o.1.1⟩,
        no _ fun _ => id, fun d => ⟨?_, fun l => ⟨(Set.ncard_le_card _).trans (by simp), fun _ => ?_⟩⟩, fun η _ _ _ s => no _ fun _ m => s.subset (.tail _ m)⟩
      · refine (Set.ncard_le_ncard (t := Set.range label) ?_ (Set.finite_range _)).trans (by rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp))
        rintro l ⟨_, h⟩; exact mem h
      · by_cases k : l ∈ Set.range label
        · obtain ⟨j, rfl⟩ := k
          exact (ncard_le (C := uses c _ label (2 ^ 64)) θ (fun m => .use d (label j, (), some m)) (fun _ _ h => by cases h; rfl)
            fun m => congrArg Option.isSome ((uses c _ label _).msg_sign () ((d, j), m))).trans few
        · exact (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun m h => k (mem h))).trans_le (by simp)) F hq he hs
  exact (Real.sqrt_le_sqrt le).trans (by convert euf_seeds c ctx r hU law μ h0 hμ _ p ψ q e (fun _ => trivial) h₁ h₂ h₃)
end seeds

end Games.N000012.Wide
