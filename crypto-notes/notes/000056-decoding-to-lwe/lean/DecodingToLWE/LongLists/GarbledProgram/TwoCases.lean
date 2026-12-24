import DecodingToLWE.LongLists.GarbledProgram.Loop
import DecodingToLWE.LongLists.GarbledProgram.PlantedSolution
import DecodingToLWE.LongLists.Pads.Definition

/-! # The two cases (Lemmas 9.5 and 9.6)

The reduction encrypts the seeds of pass 0, garbles the program that decrypts them, and publishes the lists as an instance of
subset sum. Given the ciphertext, it never needs the key.

If the ciphertext is empty, then every seed is hidden and the instance looks uniform. If it is real, then the seeds for the wrong
values of each segment are hidden. What remains are the entries that agree with the key, and these are uniform apart from the one
relation that says that the loop closes. -/

noncomputable section
namespace DecodingToLWE.Garbling
open Classical
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2

/-! ## Drawing the seeds in two lots -/

section
variable {A Seed : Type}

/-- The seeds in `known` may come from one uniform lot, and the others from a second. -/
theorem ex_unif_piecewise [Fintype A] [Finite Seed] [Nonempty Seed] (known : Set A) (F : (A → Seed) → ℝ) :
    ((unif _).ex fun T₀ => (unif _).ex fun T => F (known.piecewise T₀ T)) = (unif _).ex F := by
  rw [← pi_unif]
  exact ex_merge_same (P := (· ∈ known)) (r := id) (fun _ _ _ _ => id) (fun _ _ => rfl) F

theorem dependsOn_piecewise {known : Set A} (T₀ : A → Seed) {k a : A} (h : a = k → a ∈ known) :
    DependsOn (known.piecewise T₀ · a) {k}ᶜ :=
  fun _ _ same => ite_congr rfl (fun _ => rfl) fun unknown => same a (mt h unknown)

end

variable {n g K a b : ℕ} [NeZero g] {H V Ω Seg Ct G : Type} [Fintype H] [Fintype V] [Nonempty V] [Fintype Ω] [Fintype Seg]
  [Layout Ct] [AddCommGroup G] [Finite G] (P : Vertex g H → BranchingProgram (Fin g) Seg Ct Ω V)
  (𝒢 : Law (Part n g H V Ω × H × V → G)) (ν : Law G)

/-! ## The reduction

The proof keeps the entries for some values `v` of some segments `s`, those with `active v s`, and replaces the others by uniform
vectors. In the reduction itself all values are active. -/

def Place.Active (active : Seg → Fin g → Prop) (r : Place n g H V Ω Seg) : Prop := active r.value r.part.segment

/-- The seeds that belong to the active values. -/
def activeSeeds (active : Seg → Fin g → Prop) : Set (Address n g H V Seg) := {(v, t, k, _) | active v (segmentAt t k)}

/-- The entries of all lists, with their noise. -/
def lists (active : Seg → Fin g → Prop) (μ : Part n g H V Ω → G) (T : Seeds n g H V Seg) (ct : Ct) :
    Law (Place n g H V Ω Seg → G) :=
  withNoise ν (fun r => ¬ r.Active active) fun r => entry P μ T ct r.value r.part

/-- **The garbled program.** Draw the seeds and the masks, encrypt the seeds with `enc`, and write down the lists. -/
def garble (enc : Seeds n g H V Seg → Law Ct) (active : Seg → Fin g → Prop := fun _ _ => True) :
    Law (Place n g H V Ω Seg → G) := do
  let T ← unif (Seeds n g H V Seg)
  let free ← unif (Part n g H V Ω → G)
  let γ ← 𝒢
  enc T >>= lists P ν active (mask free γ) T

/-! ## If the loop closes, then the active entries have a planted solution -/

/-- The second half of Lemma 9.6. -/
theorem lists_planted [Nonempty Ω] [Nonempty Seg] {T : Seeds n g H V Seg} {ct : Ct} {x : Fin g → Seg}
    (γ : Part n g H V Ω × H × V → G) (decrypts : ∀ π, (P π).result ct x n = label (tables T x 0) π g)
    (clean : #(listNames n g H) * ν.pr (· ≠ 0) ≤ 1 / 2) :
    DenseIn (1 / 2) (subsetSumIn G (listNames n g H) (Choice V Ω Seg)).real
      ((unif _ >>= fun free => lists P ν (fun v s => v = x s) (mask free γ) T ct) >>= publish firstList) := by
  -- An active entry is its own free value plus this.
  let rest (free : Part n g H V Ω → G) (y : Part n g H V Ω) : G := ∑ h, γ (y.family, h, T (y.usedSeed (x y.segment)) h) -
    newMask P (mask free γ) (T (y.builtSeed (x y.segment))) (listen P ct (x y.segment) y) y
  have split (free) (r : Place n g H V Ω Seg) (active : r.Active fun v s => v = x s) :
      entry P (mask free γ) T ct r.value r.part = free r.part + rest free r.part := by
    rw [entry, oldMask_eq r.listed, show r.value = x r.part.segment from active, add_sub_assoc]
  simp only [lists, fun free => withNoise_congr (ν := ν) (fun _ => Iff.rfl) fun r h => split free r (not_not.1 h)]
  refine planted_solution firstList ν (active := Place.Active fun v s => v = x s) (part := Place.part) (rest := rest)
    (fun i => trueChoice P T ct x i.1) Part.order ?distinct (fun _ => rfl) ?later ?zero clean
  case distinct =>
    intro r r' h h' same
    dsimp only [Place.Active] at h h'
    exact Place.ext (by rw [h, h', same]) same
  case later =>
    intro y p q agree
    refine congrArg (_ - ·) (ite_congr rfl (fun _ => rfl) fun going => Finset.sum_congr rfl fun o _ => ?_)
    simp only [Place.part, partAt_firstList] at agree
    have same (seed b) := agree _ (advance_order P (y := y.grow seed b o) going)
    rw [mask, mask, same]
  case zero =>
    intro free
    rw [← loop_closes (mask free γ) decrypts, ← Finset.sum_coe_sort (listNames n g H)]
    exact Finset.sum_congr rfl fun i _ => (split free (i, trueChoice P T ct x i.1) rfl).symm

/-! ## The other entries look uniform -/

/-- A seed occurs in its own pads, and otherwise only in the entries of the pass before that build on it. Those read the same
segment with the same value. -/
theorem entries_padded (active : Seg → Fin g → Prop) (T₀ : Seeds n g H V Seg) (free : Part n g H V Ω → G) (ct : Ct) :
    Padded (fun (γ : Part n g H V Ω × H × V → G) (seed : H → V) s => ∑ h, γ (s, h, seed h))
      (slot := fun r : Place n g H V Ω Seg => r.part.family) (rank := fun ((_, t, _) : Address n g H V Seg) => t.val)
      (hides := fun k r => ¬ r.Active active ∧ r.part.usedSeed r.value = k)
      fun T γ r => entry P (mask free γ) ((activeSeeds active).piecewise T₀ T) ct r.value r.part where
  distinct k r r' h h' family := by
    have seed := h.2.trans h'.2.symm
    exact Place.ext (congrArg (·.1) seed) (congrArg₂ (fun (y : Part n g H V Ω) k => { y with used := k.2.2.2 }) family seed)
  only_pad := by
    rintro _ r γ ⟨inactive, rfl⟩ T T' same
    have own (T) := Set.piecewise_eq_of_notMem (activeSeeds active) T₀ T (i := r.part.usedSeed r.value) inactive
    have next := dependsOn_piecewise (known := activeSeeds active) T₀ (a := r.part.builtSeed r.value)
      (fun e => absurd (congrArg (·.2.1.val) e) (Nat.succ_ne_self r.part.pass)) same
    beta_reduce at next
    simp only [entry, oldMask_eq r.listed, own, next]
    abel
  earlier k r γ other := by
    by_cases builds : ¬ r.Active active ∧ r.part.builtSeed r.value = k
    · exact .inr ⟨_, builds.2 ▸ Nat.lt_succ_self r.part.pass, builds.1, rfl⟩
    refine .inl fun T T' same => congrArg₂ (fun old new => oldMask _ old r.part - newMask P _ new _ r.part)
      (dependsOn_piecewise T₀ (fun e => ?used) same) (dependsOn_piecewise T₀ (fun e => ?built) same)
    case used => exact not_not.1 fun inactive => other ⟨inactive, e⟩
    case built =>
      exact (congrArg (active r.value) (segmentAt_succ r.part.pass r.part.step)).mpr
        (not_not.1 fun inactive => builds ⟨inactive, e⟩)

/-! ## Efficiency -/

variable [Layout G]

variable (n g H V Ω Seg G K) in
/-- All sizes are at most `K`. -/
structure Small : Prop where
  two : 2 ≤ K
  adds : Adds G (gates (K ^ 2)) (K ^ 2)
  summands : #H ≤ K
  lists : #(listNames n g H) ≤ K
  choices : #(Choice V Ω Seg) ≤ K
  seeds : #(Address n g H V Seg) ≤ K

variable (small : Small n g K H V Ω Seg G)
include small

omit [NeZero g] [Nonempty V] [Finite G] in
theorem Small.places : #(Place n g H V Ω Seg) ≤ K ^ 2 :=
  (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul small.lists small.choices).trans (sq K).ge)

omit [Finite G] in
/-- An entry is a short sum of public vectors. -/
theorem entry_efficient (free : Part n g H V Ω → G) (T : Seeds n g H V Seg) (ct : Ct) (v : Seg) (y : Part n g H V Ω) :
    Fn (gates (K ^ 2)) (fun γ => entry P (mask free γ) T ct v y) (K ^ 20) := by
  have ⟨two, adds, _, _, _, _⟩ := small
  have masks (y : Part n g H V Ω) : Fn (gates (K ^ 2)) (mask free · y) (K ^ 2) := by
    unfold mask
    cases y.used.1 y.step.rev
    exacts [adds.fnConst _, Prog.le (c := 0) Fn.id.get (Nat.zero_le _)]
  refine Prog.le (adds.fnSub (adds.fnSum _ fun _ => masks _) (Fn.iteStatic (adds.fnConst 0) (adds.fnSum _ fun _ => masks _))) ?_
  sized

/-- Each entry depends on one bit of the ciphertext, so it can be looked up. -/
theorem lists_efficient (active : Seg → Fin g → Prop) (μ : Part n g H V Ω → G) (T : Seeds n g H V Seg) :
    Prog (gates (K ^ 2)) (lists P ν active μ T) (K ^ 20) := by
  have bit (v : Seg) (y : Part n g H V Ω) : Fn (gates (K ^ 2)) (listen P · v y) 1 :=
    Fn.iteStatic (((P y.leaf).query y.pass y.state).isBit v _) (IsBit.const y.answer _)
  have each (v : Seg) (y : Part n g H V Ω) : Fn (gates (K ^ 2)) (entry P μ T · v y) _ :=
    Prog.call (Fn.table fun b : 𝔽 => oldMask μ (T (y.usedSeed v)) y - newMask P μ (T (y.builtSeed v)) b y) (bit v y)
  have two := small.two
  have := small.adds.size
  exact withNoise_efficient two small.adds small.places fun r => (each _ _).le (by sized)

variable [Subroutines] {𝒢 ν}

/-- The reduction is efficient, so it keeps any relation between two ways of encrypting. -/
theorem garble_pseudodense {enc enc' : Seeds n g H V Seg → Law Ct} {γ : ℝ} (secure : ∀ T, Pseudodense γ (enc T) (enc' T) (K ^ b))
    (loss : a + 23 ≤ b) :
    Pseudodense γ (garble P 𝒢 ν enc >>= publish firstList) (garble P 𝒢 ν enc' >>= publish firstList) (K ^ a) := by
  refine .bind (b := a + 22) ?_ small.two (publish_efficient firstList small.adds small.two small.lists small.choices) (by omega)
  exact .mixture _ fun T => .mixture _ fun _ => .mixture _ fun _ =>
    (secure T).bind small.two (lists_efficient P ν small ..) (by omega)

/-! ## The two lemmas -/

variable (pads : ProgramHard (pad 𝒢 (unif _) ν).adv (K ^ b))
include pads

/-- **If the ciphertext depends only on the active seeds, then the other entries look uniform.** -/
theorem hide_inactive {enc : Seeds n g H V Seg → Law Ct} {active : Seg → Fin g → Prop}
    (only : DependsOn enc (activeSeeds active)) (loss : a + 90 ≤ b) :
    Alike (garble P 𝒢 ν enc >>= publish firstList) (garble P 𝒢 ν enc active >>= publish firstList) (K ^ a) := by
  have ⟨two, adds, _, _, _, _⟩ := small
  -- The active seeds, the free values and the ciphertext can be drawn first, and then fixed.
  have regroup (active' : Seg → Fin g → Prop) : (do
      let T₀ ← unif (Seeds n g H V Seg)
      let free ← unif (Part n g H V Ω → G)
      let ct ← enc T₀
      let z ← paddedEntries 𝒢 ν
        (fun T γ (r : Place n g H V Ω Seg) => entry P (mask free γ) ((activeSeeds active).piecewise T₀ T) ct r.value r.part)
        fun r => ¬ r.Active active'
      pure z.2) = garble P 𝒢 ν enc active' := ext_ex fun F => by
    simp only [garble, lists, paddedEntries, joint, ex_bind, ex_pure]
    refine Eq.trans (ex_congr fun T₀ => ?_) (ex_unif_piecewise (activeSeeds active) _)
    simp only [fun T => only (Set.piecewise_eqOn (activeSeeds active) T₀ T)]
    exact (ex_congr fun free => (ex_comm _ _ _).trans (ex_congr fun T => ex_comm _ _ _)).trans (ex_comm _ _ _)
  refine Alike.image (b := a + 22) ?_ two (publish_efficient firstList adds two small.lists small.choices) (by omega)
  rw [← regroup, ← regroup]
  refine .mixture _ fun T₀ => .mixture _ fun free => .mixture _ fun ct =>
    .image (b := a + 30) (c := 0) ?_ two (Prog.snd.le (Nat.zero_le _)) (by omega)
  have all (r : Place n g H V Ω Seg) : (¬ r.Active fun _ _ => True) = False := not_true_eq_false
  simp only [all]
  exact (entries_padded P active T₀ free ct).alike (b := b) pads two (adds.le (by poly)) (fun _ _ => entry_efficient P small ..)
    (fun seed s => Prog.le (adds.fnSum _ fun _ => Fn.id.get) (by sized)) (small.places.trans (by poly))
    (small.seeds.trans (by poly)) (fun r => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩) (by omega)

/-- **Lemma 9.5.** A ciphertext that holds nothing gives a pseudorandom instance. -/
theorem empty_case (empty : Law Ct) (loss : a + 90 ≤ b) :
    Alike (garble P 𝒢 ν (fun _ => empty) >>= publish firstList) (unif _) (K ^ a) := by
  refine (hide_inactive P small pads (active := fun _ _ => False) (fun _ _ _ => rfl) loss).congr rfl ?_
  have uniform (μ : Part n g H V Ω → G) (T) : lists P ν (fun _ _ => False) μ T = fun _ => unif _ :=
    funext fun _ => withNoise_all (fun _ => not_false) _
  simp only [garble, uniform, bind_const]
  exact publish_uniform _

/-- **Lemma 9.6.** Suppose that a random key opens the tables for its own values, and that the leaves then find their labels with
probability `p`. Then the instance cannot be told from one that is real with probability p / 2. -/
theorem real_case [Nonempty Ω] [Nonempty Seg] (key : Law (Fin g → Seg)) {enc : (Fin g → Seg) → Tables g H V → Law Ct} {p : ℝ}
    (correct : ∀ x T, p ≤ (enc x T).pr fun ct => ∀ π, (P π).result ct x n = label T π g)
    (clean : #(listNames n g H) * ν.pr (· ≠ 0) ≤ 1 / 2) (loss : a + 90 ≤ b) :
    Pseudodense (p * (1 / 2)) (subsetSumIn G (listNames n g H) (Choice V Ω Seg)).real
      (garble P 𝒢 ν (fun T => key >>= fun x => enc x (tables T x 0)) >>= publish firstList) (K ^ a) := by
  refine ⟨key >>= fun x => garble P 𝒢 ν (fun T => enc x (tables T x 0)) (fun v s => v = x s) >>= publish firstList,
    .mixture _ fun x => ?dense, Alike.symm ?alike⟩
  case dense =>
    refine (DenseIn.mixture (unif _) fun T => .mixture 𝒢 fun γ => .of_likely (correct x (tables T x 0)) (by norm_num)
      fun ct decrypts => lists_planted P ν γ decrypts clean).congr rfl (ext_ex fun F => ?_)
    simp only [garble, ex_bind]
    exact ex_congr fun T => (ex_congr fun γ => ex_comm _ _ _).trans (ex_comm _ _ _)
  case alike =>
    refine (Alike.mixture key fun x => hide_inactive P small pads (fun T T' same => ?_) loss).congr (ext_ex fun F => ?_) rfl
    · exact congrArg (enc x) (funext fun k => funext fun a => same _ rfl)
    · simp only [garble, ex_bind, ex_comm key]

end DecodingToLWE.Garbling
