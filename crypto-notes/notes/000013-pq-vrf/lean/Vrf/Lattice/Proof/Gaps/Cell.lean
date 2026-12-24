import Vrf.Lattice.Proof.Gaps.Attempt
import Vrf.Math.Regroup
/-! # The cell of an input: all answers of H that the owner reads for it -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Vrf.Core Function
open scoped ENNReal
variable (P : Params)

/-- A bound on the data that Evaluate and Prove hash. -/
def room : ℕ := 66 + P.m * P.β / 8 + (2 + P.longest + P.cell * (256 * P.bind) * P.T + P.logQ / 8 * P.m * P.T)
/-- A tag with short data. -/
def Place := {u : Fin 256 × Bytes // u.2.length ≤ room P}
instance : Finite (Place P) :=
  have := (List.finite_length_le (Fin 256) (room P)).to_subtype
  .of_injective (fun u : Place P => ((u.1.1, ⟨u.1.2, u.2⟩) : Fin 256 × {l : Bytes | l.length ≤ room P})) fun _ _ e =>
    Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e))
abbrev Cell := Place P → P.Stream
instance : Fintype (Cell P) := .ofFinite _
def place (t : Fin 256) (d : Bytes) : Place P := if h : d.length ≤ room P then ⟨(t, d), h⟩ else ⟨(0, []), Nat.zero_le _⟩
variable {P}
theorem place_val {d : Bytes} (h : d.length ≤ room P) (t : Fin 256) : (place P t d).1 = (t, d) :=
  congrArg Subtype.val (dif_pos h)
/-- The data of H(3, ·). -/
def coins (k : SecretKey P) (rnd : Seed) (a : ℕ) : Bytes := List.ofFn k.seed ++ List.ofFn rnd ++ toLE 2 a
theorem coins_le (k : SecretKey P) (rnd a) : (coins k rnd a).length ≤ room P := by simp [coins, room]; omega
theorem message_room (y : State P) (K K7 b) {claim : Bytes} (h : claim.length ≤ P.longest) :
    (y.message K K7 b claim).length ≤ room P := by rw [message_length, room]; omega
/-- The point of H(1, ·) that an attempt's stream names. -/
def next (k : SecretKey P) (b : Vec P.n6) (claim : Bytes) (s : P.Stream) : Place P :=
  place P 1 ((drawState P s).message k.K k.K7 b claim)
/-- All attempts under rnd fail on the cell c. -/
def Spent (rule : Rule) (k : SecretKey P) (b : Vec P.n6) (claim : Bytes) (rnd : Seed) (c : Cell P) : Prop :=
  ∀ a ∈ List.range 4096, let s := c (place P 3 (coins k rnd a)); ¬ (verdict rule k b claim s (c (next k b claim s))).body.isSome
/-- The cell has no clear claim, or all attempts fail under some rnd. -/
def Fails (rule : Rule) (k : SecretKey P) (c : Cell P) : Prop := let b := inputVec P (c (place P 0 []))
  ∀ claim ∈ claimOf P (dot P b k.S.k), ∃ rnd, Spent rule k b claim rnd c
def share (rule : Rule) (k : SecretKey P) : ℝ≥0∞ := mean (unif (Cell P)) fun c => ind (Fails rule k c)
/-- The events that the lemmas on keys and on b exclude. -/
def Bad (r : ℝ) (h : ℝ≥0∞) (S : Secrets P) (K : Head P) (K7 : Binding P) (b : Vec P.n6) : Prop :=
  (¬ S.Short P.a ∨ claimOf P (dot P b S.k) = none) ∨ (∃ claim, ClaimOk P claim ∧ rate K K7 b claim < r) ∨ h < heaviest K K7

theorem union_le {ι α : Type} [Fintype ι] {p : PMF α} {E : ι → α → Prop} {c : ℝ≥0∞} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ c) :
    mean p (fun a => ind (∃ i, E i a)) ≤ Fintype.card ι * c := by
  simpa using (mean_ind_exists_le Finset.univ p E).trans (Finset.sum_le_sum fun i _ => h i)
/-- Under one rnd, all attempts fail with a chance at most β^4096, whatever the answer v that gives b. -/
theorem all_fail_le (hW : WalkEnds P) {η₁ η₂ r : ℝ} (h₁ : Draw.Close P η₁) {rule : Rule} {k : SecretKey P} (short : k.S.Short P.a)
    (h₂ : ∀ ch y, statDist ((each P.T fun _ => Streams.anyWord P.coin).map fun u => walk rule k.S ch u y) (exactWalk k.S ch y) ≤ η₂)
    {h β : ℝ≥0∞} (hβ : 8193 * h + .ofReal η₁ + (.ofReal (1 - r) + .ofReal η₂ + .ofReal η₁) ≤ β) (hh : heaviest k.K k.K7 ≤ h)
    {b claim} (ok : ClaimOk P claim) (hr : r ≤ rate k.K k.K7 b claim) (v : P.Stream) (rnd : Seed) :
    mean (unif (Cell P)) (fun c => ind (Spent rule k b claim rnd (update c (place P 0 []) v))) ≤ β ^ 4096 := by
  let T : Place P → Option P.Stream := update (fun _ => none) (place P 0 []) (some v)
  have u c : update c (place P 0 []) v = Regroup.under T c := Regroup.under_update (T := fun _ => none) rfl c v
  have one := Regroup.tries (pt := fun a => place P 3 (coins k rnd a)) (next := next k b claim)
    (ok := fun s ch => (verdict rule k b claim s ch).body.isSome) (β := β) (M := 8193)
    (fun a s e => by
      have := congrArg (·.1.1) e
      simp only [next, place_val (coins_le ..), place_val (message_room _ _ _ _ ok.2.1)] at this
      exact absurd this (by decide))
    (fun U hU => by
      refine le_trans (add_le_add ?_ (fail_le hW h₁ short h₂ hr)) hβ
      refine (mean_ind_mono _ fun s _ hs => ?_).trans ((message_le h₁ k.K k.K7 b claim (U.image (·.1.2))).trans ?_)
      · exact Finset.mem_image.2 ⟨_, hs, by rw [next, place_val (message_room _ _ _ _ ok.2.1)]⟩
      · gcongr; exact_mod_cast Finset.card_image_le.trans hU)
    (List.range 4096)
    (List.Nodup.map_on (fun a ha b hb e => by
      have := congrArg (·.1.2) e
      simp only [place_val (coins_le ..)] at this
      rw [List.mem_range] at ha hb
      exact toLE_inj (n := 2) (by omega) (by omega) (List.append_cancel_left this)) List.nodup_range)
    T {place P 0 []} (fun z hz => update_of_ne (Finset.notMem_singleton.1 hz) ..)
    (fun a _ => update_of_ne (fun e => by
      have := congrArg (·.1.1) e
      simp only [place_val (coins_le ..), place_val (d := []) (Nat.zero_le _)] at this
      exact absurd this (by decide)) ..)
    (by simp)
  rw [List.length_range] at one
  simp only [u]; exact one
theorem share_le (hP : P.Sized) (hW : WalkEnds P) {η₁ η₂ r : ℝ} (h₁ : Draw.Close P η₁) {rule : Rule} {k : SecretKey P}
    (h₂ : k.S.Short P.a → ∀ ch y,
      statDist ((each P.T fun _ => Streams.anyWord P.coin).map fun u => walk rule k.S ch u y) (exactWalk k.S ch y) ≤ η₂)
    {h β : ℝ≥0∞} (hβ : 8193 * h + .ofReal η₁ + (.ofReal (1 - r) + .ofReal η₂ + .ofReal η₁) ≤ β) :
    share rule k ≤ mean (inputLaw P) (fun b => ind (Bad r h k.S k.K k.K7 b)) + 2 ^ 256 * β ^ 4096 := by
  rw [share, Regroup.mean_update (place P 0 []), inputLaw, mean_map, ← mean_add_const]
  refine mean_mono _ fun v _ => ?_
  by_cases bad : Bad r h k.S k.K k.K7 (inputVec P v)
  · exact (mean_ind_le_one ..).trans (ind_pos bad ▸ le_self_add)
  simp only [Bad, not_or, not_not, not_exists, not_and, not_lt] at bad
  obtain ⟨⟨short, clear⟩, hr, hh⟩ := bad
  obtain ⟨claim, e⟩ := Option.ne_none_iff_exists'.1 clear
  have ok := claimOf_ok hP.value.2.1 e
  refine le_trans ?_ le_add_self
  refine le_trans (mean_ind_mono _ fun c _ f => ?_)
    ((union_le (all_fail_le hW h₁ short (h₂ short) hβ hh ok (hr claim ok) v)).trans_eq ?_)
  · have e' : update c (place P 0 []) v (place P 0 []) = v := update_self ..
    obtain ⟨rnd, f⟩ := f claim (by rw [e']; exact e)
    rw [e'] at f
    exact ⟨rnd, f⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
end Vrf.Lattice.Gaps
