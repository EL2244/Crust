import SumsOfProducts.Splitting.FromDigests
import SumsOfProducts.Splitting.Teams

/-!
# The exchange of summands (Step 4 of Proposition 9.7)

A digest needs variables that nearly all the helpers know, but a summand from the induction hypothesis is known to only
one. So the hypothesis is used with whole teams as the helpers. Then the summands `b` of all the lists with the same
column `b` are added up. Given these few sums, a list is as good as the summands of the *other* lists, and those are
known to nearly all its heirs.
-/

noncomputable section

namespace SumsOfProducts.Splitting

open Filter Finset

theorem add_le_mul_pow {m p a b e : ℕ} (hp : 2 ≤ p) (ha : a < e) (hb : b < e) : m * p ^ a + m * p ^ b ≤ m * p ^ e := by
  obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have grow {i : ℕ} (h : i < e + 1) : m * p ^ i ≤ m * p ^ e :=
    Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))
  calc _ ≤ m * p ^ e * 2 := (Nat.add_le_add (grow ha) (grow hb)).trans_eq (mul_two _).symm
    _ ≤ m * p ^ e * p := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

theorem card_name (K : Type) [Fintype K] (d : ℕ) : Fintype.card (Name K d) = Fintype.card K ^ (d * d) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, pow_mul]

theorem card_helper (K : Type) [Fintype K] (d : ℕ) : Fintype.card (Helper K d) = Fintype.card K ^ (d + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']

section Sums

variable {Ω K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} (σ : Name K d → K → Ω → 𝔽₂)

/-- The sum of the summands `b` of all the lists whose column `b` is `f`. -/
def columnSum (b : K) (f : Fin d → K) : Ω → 𝔽₂ := ∑ g with column g b = f, σ g b

/-- The summands of the other lists that have a column in common with `g`. -/
def others (g : Name K d) : Ω → 𝔽₂ := ∑ b, ∑ g' ∈ (univ.filter fun g' => column g' b = column g b).erase g, σ g' b

/-- Equation (9.2). -/
theorem sum_eq_others_add (g : Name K d) : ∑ b, σ g b = others σ g + ∑ b, columnSum σ b (column g b) := by
  rw [others, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [columnSum, ← sum_erase_add (univ.filter fun g' => column g' b = column g b) _ (a := g) (by simp), ← add_assoc,
    ZModModule.add_self, zero_add]

end Sums

variable {j : ℕ}

/-- The bits of each list `g` are split among the teams of `g`. -/
theorem split_among_teams (h : BitsSplit j) (d c Δ : ℕ) : ∃ c', ∀ᶠ p : ℕ in atTop,
    ∀ (Ω K I : Type) [Finite Ω] [Field K] [Fintype K] [Fintype I] (V : Space Ω) (U : Helper K d → Space Ω)
      (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ) (f : Name K d → I → Ω → 𝔽₂), Fintype.card K = p → IsShared Δ V U →
      Fintype.card I ≤ p ^ c → 0 < m → m ≤ p ^ c → (∀ g i, f g i ∈ sumsAt j c p m 𝒦 V) →
      ∃ (𝒦' : Set (Ω → 𝔽₂)) (σ : I → Name K d → K → Ω → 𝔽₂), Announces c' p (m * p ^ (d * d + 1)) V 𝒦 𝒦' ∧
        (∀ i g b, σ i g b ∈ sumsAt j c' p (m * p) 𝒦' (V ⊓ ⨅ v ∈ team g b, U v)) ∧ ∀ i g, ∑ b, σ i g b = f g i := by
  obtain ⟨c', split⟩ := h c (Δ * d)
  refine ⟨c', ?_⟩
  filter_upwards [split, eventually_gt_atTop 0]
    with p split p_pos Ω K I _ _ _ _ V U 𝒦 m f size shared few m_pos short bits
  choose 𝒦₁ said σ own sum using fun g : Name K d =>
    split Ω K I V _ 𝒦 m (f g) (shared.teams (team g) (ncard_teams_le g)) size.ge few m_pos short (bits g)
  obtain ⟨𝒦', said, all⟩ := Announces.exists_common (M := m * p ^ (d * d + 1)) said
    (le_of_eq (by rw [card_name, size]; ring)) p_pos (by positivity)
  exact ⟨𝒦', fun i g => σ g i, said, fun i g b => sumsAt_mono le_rfl le_rfl le_rfl (all g) le_rfl p_pos (own g i b),
    fun i g => sum g i⟩

/-- Nearly all heirs of `g` know any one of the others' summands. So a digest for each `g` splits these among its
heirs. -/
theorem split_others (j d c : ℕ) : ∃ c', ∀ᶠ p : ℕ in atTop,
    ∀ (Ω K I : Type) [Finite Ω] [Field K] [Fintype K] [DecidableEq K] [Fintype I] (V : Space Ω)
      (U : Helper K d → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ) (σ : I × Fin m → Name K d → K → Ω → 𝔽₂),
      Fintype.card K = p → Fintype.card I ≤ p ^ c → 0 < m → m ≤ p ^ c →
      (∀ x g b, σ x g b ∈ sumsAt (j + 1) c p (m * p) 𝒦 (V ⊓ ⨅ v ∈ team g b, U v)) →
      ∃ 𝒦', Announces c' p (m * p ^ (d * d + 2)) V 𝒦 𝒦' ∧
        ∀ g i, IsSplit (j + 1) c' p (m * p ^ 2) V U 𝒦' (Set.range fun k => others (σ (i, k)) g) := by
  obtain ⟨c', split⟩ := split_common j (c + c + (d * d + 1)) d
  refine ⟨c', ?_⟩
  filter_upwards [split, eventually_gt_atTop 0] with p split p_pos Ω K I _ _ _ _ _ V U 𝒦 m σ size few m_pos short own
  have grow {e : ℕ} (h : e ≤ c + 1) : p ^ e ≤ p ^ (c + c + (d * d + 1)) := Nat.pow_le_pow_right p_pos (by omega)
  have known (x g b) {W : Space Ω} (h : V ⊓ ⨅ v ∈ team g b, U v ≤ W) :
      σ x g b ∈ sumsAt (j + 1) (c + c + (d * d + 1)) p (m * p) 𝒦 W :=
    sumsAt_mono (by omega) le_rfl le_rfl le_rfl h p_pos (own x g b)
  have each (g : Name K d) : CanSplit (j + 1) c' p (m * p * p) V (fun a => U (heir g a)) 𝒦
      fun i => Set.range fun k => others (σ (i, k)) g := by
    let summand (x : (I × Fin m) × {y : Name K d × K // y.1 ≠ g ∧ column y.1 y.2 = column g y.2}) :=
      σ x.1 x.2.1.1 x.2.1.2
    refine split Ω K I V _ 𝒦 (Set.range summand) (m * p) _ size.ge (few.trans (grow (by omega))) (by positivity)
      ((Nat.mul_le_mul_right p short).trans (grow le_rfl)) (.range ?count fun x => known _ _ _ inf_le_left) ?common
      fun i => .range (by simpa using Nat.le_mul_of_pos_right m p_pos) fun k => ?linear
    case count =>
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, pow_add, pow_add p c c]
      refine Nat.mul_le_mul (Nat.mul_le_mul few short) ((Fintype.card_subtype_le _).trans_eq ?_)
      rw [Fintype.card_prod, card_name, size, pow_succ]
    case common =>
      rintro _ ⟨⟨x, ⟨g', b⟩, ne, same⟩, rfl⟩
      exact (ncard_heirs_outside_le ne same).trans' <| Set.ncard_le_ncard fun a unknown member =>
        unknown (known x g' b (inf_le_inf_left V (iInf₂_le (heir g a) member)))
    case linear =>
      exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun g' hg' =>
        subset_polys Nat.one_pos ⟨⟨(i, k), (g', b), by simpa using hg'⟩, rfl⟩
  choose 𝒦₁ said isSplit using each
  obtain ⟨𝒦', said, all⟩ := Announces.exists_common (M := m * p ^ (d * d + 2)) said
    (le_of_eq (by rw [card_name, size]; ring)) p_pos (by positivity)
  exact ⟨𝒦', said, fun g i =>
    ((isSplit g i).recast (heir g) fun _ => le_rfl).mono le_rfl le_rfl (le_of_eq (by ring)) (all g) p_pos⟩

/-- One level of the tree. Up to lists that are already split, a batch of `p ^ (d * d)` lists is determined by one list,
which is only `p ^ (d + 1)` times as long as each of them. The same messages serve all the batches `i`. -/
theorem exchange (h : BitsSplit (j + 1)) (d c Δ : ℕ) : ∃ c', ∀ᶠ p : ℕ in atTop,
    ∀ (Ω K I : Type) [Finite Ω] [Field K] [Fintype K] [Fintype I] (V : Space Ω) (U : Helper K d → Space Ω)
      (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ) (Γ : Name K d × I → Set (Ω → 𝔽₂)), Fintype.card K = p → IsShared Δ V U →
      Fintype.card I ≤ p ^ c → 0 < m → m ≤ p ^ c → (∀ x, IsList m (sumsAt (j + 1) c p m 𝒦 V) (Γ x)) →
      ∃ (𝒦' : Set (Ω → 𝔽₂)) (Γ' : I → Set (Ω → 𝔽₂)), Announces c' p (m * p ^ (d * d + 3)) V 𝒦 𝒦' ∧
        (∀ i, IsList (m * p ^ (d + 1)) (sumsAt (j + 1) c' p (m * p) 𝒦' V) (Γ' i)) ∧
        ∀ x, ∃ Ξ, IsSplit (j + 1) c' p (m * p ^ 2) V U 𝒦' Ξ ∧ Γ x ⊆ 𝒟 (Ξ ∪ Γ' x.2) := by
  obtain ⟨c₁, first⟩ := split_among_teams h d (c + c) Δ
  obtain ⟨c₂, second⟩ := split_others j d (c + c₁)
  refine ⟨d * d + c₁ + c₂, ?_⟩
  filter_upwards [first, second, eventually_ge_atTop 2]
    with p first second hp Ω K I _ _ _ _ V U 𝒦 m Γ size shared few m_pos short lists
  have := Classical.decEq K
  have p_pos : 0 < p := by omega
  have grow {a : ℕ} (e : ℕ) : p ^ a ≤ p ^ (a + e) := Nat.pow_le_pow_right p_pos (by omega)
  choose f bits entries using fun x => (lists x).exists_tuple zero_mem_sums
  obtain ⟨𝒦₁, σ, said₁, own, sum⟩ := first Ω K (I × Fin m) V U 𝒦 m (fun g x => f (g, x.1) x.2) size shared
    (by simpa [pow_add] using Nat.mul_le_mul few short) m_pos (short.trans (grow c))
    fun g x => sumsAt_mono (by omega) le_rfl le_rfl le_rfl le_rfl p_pos (bits _ _)
  obtain ⟨𝒦₂, said₂, isSplit⟩ := second Ω K I V U 𝒦₁ m σ size (few.trans (grow c₁)) m_pos (short.trans (grow c₁))
    fun x g b => sumsAt_mono (by omega) le_rfl le_rfl le_rfl le_rfl p_pos (own x g b)
  refine ⟨𝒦₂, fun i => Set.range fun x : Fin m × Helper K d => columnSum (σ (i, x.1)) x.2.1 x.2.2, ?messages,
    fun i => .range ?length fun x => ?computed,
    fun (g, i) => ⟨_, (isSplit g i).mono (by omega) le_rfl le_rfl le_rfl p_pos, (entries _).trans ?determined⟩⟩
  case messages =>
    exact (said₁.trans said₂ (add_le_mul_pow (e := d * d + 3) hp (by omega) (by omega)) p_pos (by positivity)).mono
      (by omega) le_rfl le_rfl p_pos (by positivity)
  case length => rw [Fintype.card_prod, card_helper, Fintype.card_fin, size]
  case computed =>
    exact sums_mono (by omega) le_rfl ((pow_add p _ _).ge.trans (grow c₂)) said₂.subset le_rfl <|
      sum_mem_sums (D := c₁) (N := p ^ (d * d)) (by positivity) ((card_le_univ _).trans_eq (size ▸ card_name K d))
        fun g _ => sumsAt_mono_view inf_le_left (own _ g _)
  case determined =>
    rintro _ ⟨k, rfl⟩
    rw [← show ∑ b, σ (i, k) g b = f (g, i) k from sum (i, k) g, sum_eq_others_add]
    exact add_mem (subset_determined (.inl ⟨k, rfl⟩))
      (Submodule.sum_mem _ fun b _ => subset_determined (.inr ⟨(k, b, column g b), rfl⟩))

end SumsOfProducts.Splitting
