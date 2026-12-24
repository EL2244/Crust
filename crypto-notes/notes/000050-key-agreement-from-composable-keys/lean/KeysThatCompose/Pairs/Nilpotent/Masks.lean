import KeysThatCompose.Pairs.Nilpotent.Layers
import Shared.Cryptography.Approximate.Loops

/-!
# Drawing masks from the lower central series

Bob needs uniform elements of every term of the series, and is only given uniform keys. He goes down the layers, and
uses his generators of each layer to draw generators of the next. A mask from term `j` is the product of one uniform
element from each of the layers `j, j + 1, …`.
-/

noncomputable section
namespace KeysThatCompose.Pairs.Nilpotent
open Complexity Cryptography Derivations

section
variable {G : Type} [Group G] [Finite G] {t c i j : ℕ}

/-- A draw from layer `i`, given generators `s` of the layer before it. -/
def layer (i : ℕ) (s : Fin t → G) : Law G := if i = 0 then unif G else law (commutators s)

/-- Bob draws generators of layer `i`, and from layer `j` on also a factor of his mask. -/
def descend (j i : ℕ) (state : (Fin t → G) × G) : Law ((Fin t → G) × G) :=
  ((layer i state.1).iid (Fin t)).bind fun s =>
    (layer i state.1).map fun g => (s, if j ≤ i then state.2 * g else state.2)

variable (G t c) in
/-- His `t` generators and his mask so far, after `i` of the `c` layers. -/
def descent (j i : ℕ) : Law ((Fin t → G) × G) := randomSteps (fun i : Fin c => descend j i) (fun _ => 1, 1) i

/-- The generators serve their purpose. -/
def Serves (i : ℕ) (s : Fin t → G) : Prop :=
  UniformModulo (layer i s) (series G i) (series G (i + 1))

theorem descent_succ (hi : i < c) : descent G t c j (i + 1) = (descent G t c j i).bind (descend j i) :=
  randomSteps_succ _ _ ⟨i, hi⟩

/-- Generators rarely fail. -/
theorem pr_not_serves (hi : i ≤ c) :
    ((descent G t c j i).pr fun state => ¬Serves i state.1) ≤ i * (Nat.card G * (3 / 4) ^ t) := by
  induction i with
  | zero =>
    have top (s : Fin t → G) : Serves 0 s := (law_equiv (Subgroup.topEquiv (G := G)).toEquiv QuotientGroup.mk).symm
    simp [top]
  | succ i ih =>
    rw [descent_succ hi, Law.pr_bind, Nat.cast_succ, add_one_mul, add_comm (_ * _)]
    refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun state serves => ?_).trans
      (add_le_add le_rfl (ih (by omega)))
    simp only [descend, Law.pr_bind, Law.pr_map]
    calc _ = ((layer i state.1).iid (Fin t)).pr fun s => ¬Serves (i + 1) s := Law.ex_congr _ fun _ => Law.ex_const ..
      _ ≤ _ := Law.pr_mono _ fun s => mt (uniformModulo_commutators (j := i))
      _ ≤ _ := UniformModulo.pr_not_generating (not_not.1 serves) t le_rfl
          (Subgroup.lowerCentralSeries_antitone ⊤ i.le_succ)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 Nat.card_pos))
          (by positivity)

/-- The mask so far, completed by an ideal draw from the layers that are still to come. -/
def completed (j i : ℕ) (state : (Fin t → G) × G) : Law G :=
  (uniformIn (series G (max j i))).map (state.2 * ·)

theorem completed_descend {state : (Fin t → G) × G} (serves : Serves i state.1) :
    (descend j i state).bind (completed j (i + 1)) = completed j i state := by
  rw [descend, Law.bind_bind]
  refine (Law.bind_const _ ((layer i state.1).bind fun g =>
    completed j (i + 1) (state.1, if j ≤ i then state.2 * g else state.2))).trans ?_
  unfold completed
  split_ifs with begun
  · rw [max_eq_right begun, max_eq_right (by omega),
      ← serves.mul_uniformIn (Subgroup.lowerCentralSeries_antitone ⊤ i.le_succ)]
    exact Law.bind_congr _ fun g => (uniformIn _).map_congr fun z => mul_assoc ..
  · rw [max_eq_left (by omega), max_eq_left (by omega), Law.bind_const]

theorem close_completed (hi : i ≤ c) : Close (i * (c * (Nat.card G * (3 / 4) ^ t)))
    ((descent G t c j i).bind (completed j i)) (uniformIn (series G j)) := by
  induction i with
  | zero => exact .of_eq (by simp [descent, randomSteps, completed]) (by simp)
  | succ i ih =>
    rw [descent_succ hi, Law.bind_bind, Nat.cast_succ, add_one_mul, add_comm (_ * _)]
    refine ((Close.of_bad _ fun _ serves => completed_descend (not_not.1 serves)).mono ?_).trans (ih (by omega))
    exact (pr_not_serves (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity))

/-- **After the last layer the mask is almost uniform.** -/
theorem close_descent {b : ℕ} (nilpotent : series G c = ⊥) (small : Nat.card G ≤ 2 ^ b) (j k : ℕ) :
    Close (1 / 2 ^ k) ((descent G (3 * (c + (c + (b + k)))) c j c).map (·.2)) (uniformIn (series G j)) := by
  have finished {t : ℕ} (state : (Fin t → G) × G) : completed j c state = .pure state.2 := by
    refine (law_congr fun z => ?_).trans (law_const state.2)
    exact mul_eq_left.2 (nilpotent.le (Subgroup.lowerCentralSeries_antitone ⊤ (le_max_right j c) z.2))
  have close := close_completed (G := G) (t := 3 * (c + (c + (b + k)))) (j := j) (le_refl c)
  rw [Law.bind_congr _ finished] at close
  have few : (c : ℝ) ≤ 2 ^ c := by exact_mod_cast Nat.lt_two_pow_self.le
  have small : (Nat.card G : ℝ) ≤ 2 ^ b := by exact_mod_cast small
  refine close.mono ?_
  calc _ ≤ (2 : ℝ) ^ c * (2 ^ c * (2 ^ b * (1 / 2) ^ (c + (c + (b + k))))) := by rw [pow_mul]; gcongr; norm_num
    _ = _ := by simp only [one_div_pow, pow_add]; field_simp

/-- There are few short codes. -/
theorem card_le_of_short {Y : Type} [Coded Y] {b : ℕ} (short : ∀ y : Y, codeLength y ≤ b) :
    Nat.card Y ≤ 2 ^ (2 * b) := by
  refine (Nat.card_le_card_of_injective (fun (y : Y) (i : Fin b) => (encode y)[i.val]?) fun y z same => ?_).trans ?_
  · refine encode_injective (List.ext_getElem? fun i => ?_)
    rcases lt_or_ge i b with lt | ge
    · exact congrFun same ⟨i, lt⟩
    · rw [List.getElem?_eq_none ((short y).trans ge), List.getElem?_eq_none ((short z).trans ge)]
  · simpa [pow_mul] using Nat.pow_le_pow_left (show 3 ≤ 4 by omega) b

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {G : α → Type} [∀ a, Coded (G a)] {c j t : α → ℕ}

/-- A limit of laws that can be drawn to any precision can itself be so drawn. -/
theorem papprox_of_close {μ : ∀ a, Law (G a)} {ρ : ∀ p : Σ _ : α, ℕ, Law (G p.1)} (h : PApprox (ext e fun _ => ℕ) ρ)
    (close : ∀ a k, Close (1 / 2 ^ k) (ρ ⟨a, k⟩) (μ a)) : PApprox e μ := by
  have finer : PApprox (ext e fun _ => ℕ) fun p => ρ ⟨p.1, p.2 + 1⟩ := by ptime
  obtain ⟨σ, sample, near⟩ := finer.exists_sample (k := fun p => p.2 + 1) (by ptime)
  exact ⟨σ, sample, fun p => ((near p).trans (close p.1 _)).mono (by rw [pow_succ, ← div_div, add_halves])⟩

variable [∀ a, Group (G a)]

theorem ptime_commutators {s k : ∀ a, Fin (t a) → G a} (group : PGroup e G) (ht : PTime e t) (hs : PTime e s)
    (hk : PTime e k) : PTime e fun a => commutators (s a) (k a) := by
  have short := group.bounded
  simp only [commutators, commutatorElement_def, List.prod_eq_foldr]
  ptime

variable [∀ a, Finite (G a)]

theorem papprox_descent (group : PGroup e G) (draw : PUniform e G) (ht : PTime e t) (hc : PTime e c) (hj : PTime e j) :
    PApprox e fun a => descent (G a) (t a) (c a) (j a) (c a) := by
  have short := group.bounded
  refine .randomSteps (by ptime) hc ?_ (by ptime) hc
  unfold descend layer
  ptime [ptime_commutators]

/-- **Whoever can draw from a nilpotent group can draw from every term of its lower central series.** -/
theorem papprox_masks (group : PGroup e G) (draw : PUniform e G) (hc : PTime e c)
    (nilpotent : ∀ a, series (G a) (c a) = ⊥) (hj : PTime e j) :
    PApprox e fun a => uniformIn (series (G a) (j a)) := by
  obtain ⟨_, bound, short⟩ := group.bounded
  obtain ⟨b, hb, le⟩ := bound.exists_ptime
  have small (a : α) := card_le_of_short fun g : G a => (codeLength_eq g).trans_le ((short a g).trans (le a))
  exact papprox_of_close
    ((papprox_descent (t := fun p : Σ _ : α, ℕ => 3 * (c p.1 + (c p.1 + (2 * b p.1 + p.2)))) (group.pull _ ptree_ext)
      (draw.pull _ ptree_ext) (by ptime) hc.weaken hj.weaken).map (f := fun _ state => state.2) PTime.var.snd)
    fun a => close_descent (nilpotent a) (small a) (j a)

end KeysThatCompose.Pairs.Nilpotent
