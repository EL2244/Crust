import EKEX.Ends.Tools
import EKEX.Ends.Listing
import EKEX.Geometry.Typical

/-! # From two lists of parity checks to the permutation

If the lists of the two codes have about twenty checks in common, we can afford to try every way of pairing them. The right
pairing tells most coordinates apart. The others are linear combinations of those, which gives their images too. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Complexity
variable {p : ℕ} [Modulus p] {I κ : Type} [Coordinates I] {X : Code p I} {π : Equiv.Perm I} {k r s w : ℕ}

/-- No nonzero codeword has weight `w` or less. -/
def Heavy (w : ℕ) (X : Code p I) : Prop := ∀ B : Finset I, #B ≤ w → ∀ c ∈ X, c ∈ space p B → c = 0

/-- The vectors `z t` tell each coordinate from all others, with at most `w` exceptions. -/
def TellApart (w : ℕ) (z : κ → I → ZMod p) : Prop := ∃ B : Finset I, #B ≤ w ∧ ∀ i, i ∉ B → ∀ j, (∀ t, z t j = z t i) → j = i

open Classical in
/-- The coordinates of the second code that have exactly one partner in the first. -/
def known (Alike : I → I → Prop) : Finset I := {b | ∀ a a', Alike a b → Alike a' b → a = a'}

open Classical in
/-- The coordinate of `X` that is the same combination of known coordinates as `j` is in `X'`. -/
def extended (X X' : Code p I) (Alike : I → I → Prop) (j : I) : I :=
  pick (fun i : I => (fun a => (if a = i then 1 else 0) -
    ∑ b, if Alike a b then correction X' (known Alike) (Pi.single j 1) b else 0) ∈ X.dual) (fun i => i) j

/-- Rightly paired checks that tell most coordinates apart give the whole permutation. -/
theorem extended_eq {z : κ → I → ZMod p} (heavy : Heavy w X) (ind : Independent 2 X) (apart : TellApart w z) :
    extended X (X.restrict π) (fun a b => ∀ t, z t a = z t (π b)) = π := by
  classical
  obtain ⟨B, few, alone⟩ := apart
  generalize hA : (fun a b => ∀ t, z t a = z t (π b)) = Alike
  have partner (b) : Alike (π b) b := hA ▸ fun _ => rfl
  have spans : space p (known Alike) ⊔ (X.restrict π).dual = ⊤ := dual_injective <| by
    rw [dual_sup, dual_dual, dual_space, dual_top]
    refine bot_unique fun c' m => ?_
    obtain ⟨c, mc, rfl⟩ := mem_restrict.1 m.2
    rw [heavy B few c mc <| mem_space.2 fun i n => by
      simpa using mem_space.1 m.1 (π.symm i) (notMem_compl.2 (by
        simp only [known, ← hA, mem_filter, Equiv.apply_symm_apply]
        exact ⟨mem_univ _, fun a a' x y => (alone i n a x).trans (alone i n a' y).symm⟩))]
    exact zero_mem _
  funext j
  obtain ⟨y, my, c, mc, e⟩ := Submodule.mem_sup.1 (spans.ge (Submodule.mem_top (x := Pi.single j 1)))
  have check := sub_correction_mem (X := X.restrict π) (z := Pi.single j 1) my (by rwa [← e, add_sub_cancel_left])
  have on := mem_space.1 (correction_mem_space (X := X.restrict π) (B := known Alike) (z := Pi.single j 1))
  unfold extended
  generalize correction (X.restrict π) (known Alike) (Pi.single j 1) = v at *
  have moved (a) : (∑ b, if Alike a b then v b else 0) = v (π.symm a) := by
    rw [sum_eq_single (π.symm a) (fun b _ n => ite_eq_right_iff.2 fun k => on b fun m => n ?_) (by simp),
      ite_eq_left (by simpa using partner (π.symm a))]
    unfold known at m; rw [mem_filter] at m
    rw [m.2 a (π b) k (partner b), Equiv.symm_apply_apply]
  have right : (fun a => (if a = π j then 1 else 0) - v (π.symm a)) ∈ X.dual := by
    rw [← Geometry.smul_mem_smul (g := .ofPerm π), smul_dual]
    rw [Isom.ofPerm_smul_code, Isom.ofPerm_smul]
    convert check using 1; ext b; simp [Pi.single_apply]
  simp only [moved]
  rcases pick_spec (fun i : I => (fun a => (if a = i then 1 else 0) - v (π.symm a)) ∈ X.dual) (fun i => i) j with ⟨i, m, e⟩ | ⟨n, -⟩
  · refine e.trans (not_not.1 fun ne => ?_)
    simpa [ne] using congrFun (detects_iff.1 (ind {i, π j} card_le_two) _ (mem_space.2 fun a n => by simp at n; simp [n]) (sub_mem m right)) i
  · exact (n _ right).elim

/-- A way of pairing `s` entries of one list with entries of another, each with a sign. -/
abbrev Pairing (k s : ℕ) : Type := {M : Finset (Fin k × Fin k × Bool) // M ∈ powersetCard s univ}

/-- Two codes, each with its list. -/
abbrev Lists (p : ℕ) [Modulus p] (I : Type) (k : ℕ) : Type := (Code p I × Code p I) × (Fin k → I → ZMod p) × (Fin k → I → ZMod p)

def proposal (x : Lists p I k) (M : Pairing k s) : I → I :=
  extended x.1.1 x.1.2 fun a b => ∀ t, t ∈ M.1 → x.2.1 t.1 a = sign t.2.2 * x.2.2 t.2.1 b

/-- `f` is a permutation from the first code to the second. -/
def Solves (x : Code p I × Code p I) (f : I → I) : Prop := (∀ i j, f i = f j → i = j) ∧ x.1.restrict f = x.2

/-- Try all pairings. -/
def matched (s : ℕ) (x : Lists p I k) : I → I := pick (fun M : Pairing k s => Solves x.1 (proposal x M)) (proposal x) fun i => i

/-- Any `2 s - 1` vectors of `Z` include `s` that tell nearly all coordinates apart, no two of them equal up to sign. -/
def Rich (s w : ℕ) (Z : Finset (I → ZMod p)) : Prop := ∀ C ⊆ Z, 2 * s ≤ #C + 1 →
  ∃ z : Fin s → I → ZMod p, (∀ t, z t ∈ C) ∧ (∀ t t' (c : ZMod p), z t = c • z t' → t = t') ∧ TellApart w z

/-- The matching succeeds if each list misses at most `r` of the checks. -/
theorem solves_matched {Z Z' : Finset (I → ZMod p)} {list list' : Fin k → I → ZMod p} (heavy : Heavy w X) (ind : Independent 2 X)
    (rich : Rich s w Z) (maps : ∀ z ∈ Z, z ∘ π ∈ Z') (many : 2 * s + 2 * r ≤ #Z + 1) (most : #(missing Z list) ≤ r)
    (most' : #(missing Z' list') ≤ r) : Solves (X, X.restrict π) (matched s ((X, X.restrict π), list, list')) := by
  classical
  have listed {list : Fin k → I → ZMod p} {z} (n : ¬New list z) : ∃ t b, list t = (sign b : ZMod p) • z := by
    simp only [New, not_forall, not_and_or, not_not] at n
    obtain ⟨t, e | e⟩ := n
    exacts [⟨t, false, by simp [sign, e]⟩, ⟨t, true, by simp [sign, e]⟩]
  obtain ⟨z, common, distinct, apart⟩ := rich (Z \ (missing Z list ∪ (missing Z' list').image (· ∘ π.symm))) sdiff_subset (by
    have := le_card_sdiff (missing Z list ∪ (missing Z' list').image (· ∘ π.symm)) Z
    have := card_union_le (missing Z list) ((missing Z' list').image (· ∘ π.symm))
    have := card_image_le (s := missing Z' list') (f := (· ∘ π.symm)); omega)
  simp only [mem_sdiff, mem_union, not_or] at common
  choose i b first using fun t => listed (list := list) (z := z t) fun n => (common t).2.1 (mem_missing.2 ⟨(common t).1, n⟩)
  choose j c second using fun t => listed (list := list') (z := z t ∘ π) fun n =>
    (common t).2.2 (mem_image.2 ⟨_, mem_missing.2 ⟨maps _ (common t).1, n⟩, by ext; simp⟩)
  have inj : Function.Injective fun t => (i t, j t, xor (b t) (c t)) := fun t t' e => distinct t t' (sign (b t) * sign (b t')) <| by
    rw [mul_smul, ← first, ← (Prod.mk.inj e).1, first]; cases b t <;> simp [sign]
  have works : Solves (X, X.restrict π) (proposal ((X, X.restrict π), list, list')
      (⟨univ.map ⟨_, inj⟩, mem_powersetCard.2 ⟨subset_univ _, by simp⟩⟩ : Pairing k s)) := by
    refine (congrArg (Solves (X, X.restrict π)) (Eq.trans ?_ (extended_eq (π := π) heavy ind apart))).mpr ⟨fun _ _ e => π.injective e, rfl⟩
    refine congrArg (extended X (X.restrict π)) (funext₂ fun x y => propext ?_)
    refine Iff.trans forall_mem_map (forall_congr' fun t => (imp_iff_right (mem_univ t)).trans ?_)
    show list (i t) x = sign (xor (b t) (c t)) * list' (j t) y ↔ _
    rw [first, second]; cases b t <;> cases c t <;> simp [sign]
  rcases pick_spec (fun M : Pairing k s => Solves (X, X.restrict π) (proposal ((X, X.restrict π), list, list') M))
    (proposal ((X, X.restrict π), list, list')) fun i => i with ⟨M, m, e⟩ | ⟨n, -⟩
  exacts [(congrArg (Solves _) e).mpr m, (n _ works).elim]

theorem circuit_extended (size : Fintype.card I ≤ 2 ^ 14) :
    HasCirc (fun x : Code p I × Code p I × (I → I → Prop) => extended x.1 x.2.1 x.2.2) (2 ^ 97) := by
  have mend := circuit_correction (p := p) size
  exact (Circuit.table _ size fun j => circuit_pick (s := 3 * 2 ^ 66) j size (by circuit) (fun i => by circuit [known])
    fun i => by circuit).mono (by norm_num)

theorem circuit_matched (size : Fintype.card I ≤ 2 ^ 14) (few : k ≤ 1000) :
    HasCirc (matched s : Lists p I k → I → I) ((k * (k * 2)).choose s * 2 ^ 100) := by
  have extend := circuit_extended (p := p) size
  have each (M : Pairing k s) : HasCirc (fun x : Lists p I k => proposal x M) (2 ^ 97 + 2 ^ 80) := by circuit [proposal]
  have test : HasCirc (fun y : Lists p I k × (I → I) => Solves y.1.1 y.2) (2 ^ 80) := by clear each extend; circuit [Solves]
  exact (circuit_pick (s := 2 ^ 98) (n := (k * (k * 2)).choose s) _ (by rw [Fintype.card_coe, card_powersetCard]; simp) (by circuit)
    (fun M => ((each M).share test).mono (by norm_num)) fun M => (each M).mono (by norm_num)).mono (Nat.mul_le_mul_left _ (by norm_num))

end EKEX.Ends
