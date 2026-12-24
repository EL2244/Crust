import OneWayActions.Actions.Encoded

/-!
# Inverting the action within a subgroup

The program searches the subgroup for an element that takes the class of one point to the class of the other. If the classes
miss the subgroup, then three quarters of the voters find exactly the elements that work for the true points, and so these
voters all choose the same one.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter

namespace Blueprint
variable {M G Ω : Type} [Group M] [Group G] [MulAction M Ω] (B : Blueprint M G Ω) (H : Subgroup G)

/-- The classes miss every subgroup of `M` that is conjugate into `H`. These subgroups `H` form the paper's set `𝒞`. -/
def IsMissed (T : Tower Ω) : Prop := ∀ (t : G) (K : Subgroup M), (∀ m ∈ K, t * B.embed m * t⁻¹ ∈ H) → T.Misses K

/-- The members of `H` that take `x` to `y`, up to the hash function `r`. -/
def transporters (r : Ω → Ω) (x y : B.Point) : Set G := {h | h ∈ H ∧ Prod.map r id (B.act h x) = y}

/-- The members of `M` by which `H` can move a position while it keeps the coset `b`. -/
def atCoset (b : B.Coset) : Subgroup M :=
  H.comap (MonoidHom.mk' (fun m => B.lift m b b) fun _ _ => by simp [lift, mul_assoc])

variable {B H}

/-- The members of `H` that take the coset `b` to `b'` move the position by members of one coset of that subgroup. -/
theorem rest_mul_inv_mem {h h₀ : G} {b b' : B.Coset} (mem : h ∈ H) (mem₀ : h₀ ∈ H) (moves : h • b = b')
    (moves₀ : h₀ • b = b') : B.rest h b * (B.rest h₀ b)⁻¹ ∈ B.atCoset H b' := by
  simpa [atCoset, lift, embed_rest, moves, moves₀, mul_assoc] using H.mul_mem mem (H.inv_mem mem₀)

variable {T : Tower Ω} {j : ℕ} {x y : B.Point} {h : G}

theorem mem_transporters_id : h ∈ B.transporters H id x y ↔ h ∈ H ∧ B.rest h x.2 • x.1 = y.1 ∧ h • x.2 = y.2 := by
  simp only [transporters, act, Prod.map, id, Prod.ext_iff, Set.mem_ofPred_eq]

theorem mem_transporters_rep (invariant : T.Invariant M) (ω : (T.level j).Key) :
    h ∈ B.transporters H ((T.level j).rep ω) (x.map ((T.level j).rep ω) id) (y.map ((T.level j).rep ω) id) ↔
      h ∈ H ∧ (T.level j).hash ω (B.rest h x.2 • x.1) = (T.level j).hash ω y.1 ∧ h • x.2 = y.2 := by
  have hashed (m : M) : (T.level j).hash ω (m • (T.level j).rep ω x.1) = (T.level j).hash ω (m • x.1) :=
    invariant j ω m _ _ (RandomHash.hash_rep _ ω _)
  simp only [transporters, act, Prod.map, id, Prod.ext_iff, RandomHash.rep_eq_rep, hashed, Set.mem_ofPred_eq]

/-- Usually the transporters of the hashed points are those of the true points. -/
theorem IsMissed.le_pr (missed : B.IsMissed H T) (invariant : T.Invariant M) (pos : 0 < j) (le : j ≤ T.height)
    (x y : B.Point) : 3 / 4 ≤ (T.level j).keys.pr fun ω => let r := (T.level j).rep ω
      B.transporters H r (x.map r id) (y.map r id) = B.transporters H id x y := by
  simp only [Set.ext_iff, mem_transporters_rep invariant, mem_transporters_id]
  by_cases! unreachable : ∀ h ∈ H, h • x.2 ≠ y.2
  · rw [Law.pr_eq_one _ fun _ h => and_congr_right fun mem => by simp [unreachable h mem]]
    norm_num
  obtain ⟨h₀, mem₀, moves₀⟩ := unreachable
  -- A false transporter `h` would give the member `rest h * (rest h₀)⁻¹` of a subgroup that the classes usually miss.
  have rare := missed y.2.out (B.atCoset H y.2) (fun _ => id) j pos le (B.rest h₀ x.2 • x.1) y.1
  rw [← not_lt, ← sub_lt_sub_iff_left 1, ← Law.pr_not, not_lt]
  refine le_trans (Law.pr_mono _ fun ω => not_imp_comm.1 fun misses h => ?_) (rare.trans (by norm_num))
  refine and_congr_right fun mem => and_congr_left fun moves => ⟨fun same => ?_, congrArg _⟩
  by_contra ne
  exact misses ⟨_, rest_mul_inv_mem mem mem₀ moves moves₀, by simpa [mul_smul] using And.intro same ne⟩

end Blueprint

namespace Blueprints
variable {Ω M G : ℕ → Type} [∀ n, Finite (Ω n)] {T : Towers Ω} [∀ n, Group (M n)] [∀ n, MulAction (M n) (Ω n)]
  [∀ n, Group (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)] [∀ n, Finite (G n)] (B : Blueprints T M G) {n : ℕ}
  (s s' : Str (B.length n)) (H : Subgroup (G n))

/-- The members of `H` that take the string `s` to `s'` up to the hash function `r`, given the points that they stand for. -/
def search (r : Ω n → Ω n) : Option (B.nth n).Point → Option (B.nth n).Point → Set (G n)
  | some x, some y => (B.nth n).transporters H r x y
  | _, _ => {h | h ∈ H ∧ s = s'}

theorem search_id (w : T.hashing.World) :
    B.search s s' H id (B.read w n s) (B.read w n s') = {h | h ∈ H ∧ B.act w n h s = s'} := by
  rcases first : B.read w n s with _ | x
  · simp [search, act, first]
  obtain rfl := B.write_of_read first
  rcases second : B.read w n s' with _ | y
  · have invalid (y) : B.write w n y ≠ s' := fun eq => by simp [← eq] at second
    simp [search, act, invalid]
  · simp [search, act, ← B.write_of_read second, Blueprint.transporters]

/-- A chosen member of a set, if it has one. -/
def pick {α : Type} (S : Set α) : Option α := (Option.choice S).map Subtype.val

/-- The program of the transporter algorithm. It declines any subgroup that the classes do not miss. -/
def transport : Operation (Ω n) (Option (G n)) := fun r p p' =>
  .inl (if (B.nth n).IsMissed H (T.tower n) then pick (B.search s s' H r (B.point n s p) (B.point n s' p')) else none)

theorem passes_transport : (T.tower n).Passes (B.transport s s' H) := fun j pos le p p' => by
  have hashed (r : Ω n → Ω n) (s) (p : Option (Ω n)) : B.point n s (p.map r) = (B.point n s p).map (Prod.map r id) := by
    simp only [point]
    split_ifs <;> cases p <;> rfl
  simp only [transport, hashed, Sum.map_inl, id, Sum.inl.injEq]
  split_ifs with missed
  · rcases B.point n s p with _ | x <;> rcases B.point n s' p' with _ | y
    case some.some => exact (missed.le_pr (B.invariant n) pos le x y).trans (Law.pr_mono _ fun _ => congrArg pick)
    all_goals norm_num [search]
  · norm_num

/-- **The transporter algorithm** of Theorem 6.3. -/
theorem eventually_invertsWithin {C : ∀ n, Subgroup (G n) → Prop}
    (missed : ∀ n H, C n H → (B.nth n).IsMissed H (T.tower n)) :
    ∀ᶠ w in T.hashing.worlds, Action.InvertsWithin w.oracle (B.action w) C := by
  have parameter : PTime enc fun a : Σ n, Str (B.length n) × Str (B.length n) × List (G n) => a.1 := PTime.self.sigmaFst
  have operates := T.eventually_operates parameter (B.short.code.pull _ parameter).option
    (passes := fun a => B.passes_transport a.2.1 a.2.2.1 (.closure {g | g ∈ a.2.2.2}))
    (y := fun a => (B.split a.1 a.2.1).1) (y' := fun a => (B.split a.1 a.2.2.1).1)
    (finish := fun _ => Sum.elim id fun _ => none)
  filter_upwards [operates] with w efficient
  let find {n} (s s' : Str (B.length n)) (H : Subgroup (G n)) : Option (G n) :=
    if (B.nth n).IsMissed H (T.tower n) then pick (B.search s s' H id (B.read w n s) (B.read w n s')) else none
  refine ⟨fun _ a => find a.1 a.2.1 (.closure {g | g ∈ a.2.2}), efficient, ?_⟩
  rintro n s s' generators H rfl easy
  dsimp only [find]
  rw [ite_eq_left (missed n _ easy), search_id, pick]
  rcases found : Option.choice {h | h ∈ Subgroup.closure {g | g ∈ generators} ∧ B.act w n h s = s'} with _ | h
  · exact fun h mem eq => Option.choice_eq_none_iff_not_nonempty.1 found ⟨h, mem, eq⟩
  · exact h.2

end Blueprints
end OneWayActions
