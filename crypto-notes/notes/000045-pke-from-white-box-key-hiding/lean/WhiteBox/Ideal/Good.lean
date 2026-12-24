import Shared.Cryptography.Levels
import WhiteBox.Ideal.Chains

/-!
# Good transcripts are about as likely in the real world (Lemma 7.2)

Regard each exchange as an edge, from its input to the input of the next member. The real world agrees with a transcript
exactly if the permutations `φ` give the same label to both ends of every edge. In a good transcript the edges form paths
that do not go all the way around, so any choice of distinct labels for the paths is possible.
-/

noncomputable section
namespace WhiteBox.Ideal
open Complexity Cryptography Finset Function

/-! ## Independent random permutations -/

section
variable {ι X : Type} [Fintype ι] [Fintype X] {N : ℕ} (size : Fintype.card X = N)
include size

/-- They take `m` prescribed values with probability between `N⁻ᵐ` and `(N - m)⁻ᵐ`. -/
theorem pr_prescribed (V : Finset (ι × X)) (f : ι × X → X) (injective : ∀ u ∈ V, ∀ v ∈ V, u.1 = v.1 → f u = f v → u = v)
    (room : #V < N) :
    ((unif (ι → Equiv.Perm X)).pr fun π => ∀ v ∈ V, π v.1 v.2 = f v) ∈ Set.Icc (1 / N ^ #V : ℝ) (1 / (N - #V) ^ #V) := by
  classical
  subst size
  have split : ((unif (ι → Equiv.Perm X)).pr fun π => ∀ v ∈ V, π v.1 v.2 = f v) =
      ∏ ℓ, (1 / (Fintype.card X).descFactorial #{v ∈ V | v.1 = ℓ} : ℝ) := by
    have layers (π : ι → Equiv.Perm X) : (∀ v ∈ V, π v.1 v.2 = f v) ↔ ∀ ℓ, ∀ v ∈ V.filter fun v => v.1 = ℓ, π ℓ v.2 = f v :=
      ⟨fun h ℓ v hv => (mem_filter.1 hv).2 ▸ h v (mem_filter.1 hv).1, fun h v hv => h v.1 v (mem_filter.2 ⟨hv, rfl⟩)⟩
    rw [unif_fun, Law.pr_congr _ layers,
      Law.pr_pi_forall _ fun ℓ (π : Equiv.Perm X) => ∀ v ∈ V.filter fun v => v.1 = ℓ, π v.2 = f v]
    refine prod_congr rfl fun ℓ _ => pr_perm_forall_mem_eq (x := Prod.snd) _ (fun u hu v hv => ?_) fun u hu v hv => ?_
    · exact Prod.ext ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
    · exact injective u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
  have power (x : ℝ) : 1 / x ^ #V = ∏ ℓ, 1 / x ^ #{v ∈ V | v.1 = ℓ} := by
    simp only [← one_div_pow]
    rw [prod_pow_eq_pow_sum, card_eq_sum_card_fiberwise (s := V) (f := Prod.fst) fun _ _ => mem_univ _]
  rw [split, power, power, ← Nat.cast_sub room.le]
  simp only [← Nat.cast_pow]
  have fewer (ℓ : ι) := card_filter_le V (·.1 = ℓ)
  constructor <;> refine prod_le_prod₀ (fun _ _ => one_div_nonneg.2 (Nat.cast_nonneg _)) fun ℓ _ => ?_
  · exact one_div_natCast_le (Nat.descFactorial_pos.2 ((fewer ℓ).trans room.le)) (Nat.descFactorial_le_pow ..)
  · exact one_div_natCast_le (Nat.pow_pos (Nat.sub_pos_of_lt room))
      ((Nat.pow_le_pow_left (by have := fewer ℓ; omega) _).trans (Nat.pow_sub_le_descFactorial ..))

/-- Suppose that the points of `D` lie on paths, and that `last v` is the end of the path of `v`. We count the ways to
give distinct labels to the paths. -/
theorem le_pr_constant_on_paths [Nonempty X] (D : Finset (ι × X)) (last : ι × X → ι × X) (idem : ∀ v, last (last v) = last v)
    (injective : ∀ u v, u.1 = v.1 → last u = last v → u = v) (room : 2 * #D < N) :
    ((1 - #D ^ 2 / N) / N ^ #D : ℝ) ≤
      (unif (ι → Equiv.Perm X)).pr fun φ => ∀ v ∈ D, φ v.1 v.2 = φ (last v).1 (last v).2 := by
  classical
  have one : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have pos : (0 : ℝ) < N := one_pos.trans_le one
  obtain ⟨ends, fewer, fixed, mem⟩ :
      ∃ ends : Finset (ι × X), #ends ≤ #D ∧ (∀ v ∈ ends, last v = v) ∧ ∀ v ∈ D, last v ∈ ends :=
    ⟨D.image last, card_image_le, forall_mem_image.2 fun v _ => idem v, fun _ => mem_image_of_mem _⟩
  have mem' {v} (hv : v ∈ D ∪ ends) : last v ∈ ends := (mem_union.1 hv).elim (mem v) fun h => (fixed v h).symm ▸ h
  have vertices := card_union_le D ends
  have labelled (a : ends → X) (distinct : Injective a) : (1 / N ^ (#D + #ends) : ℝ) ≤ (unif (ι → Equiv.Perm X)).pr fun φ =>
      (fun v : ends => φ v.1.1 v.1.2) = a ∧ ∀ v ∈ D, φ v.1 v.2 = φ (last v).1 (last v).2 := by
    refine (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ one vertices)).trans <|
      (pr_prescribed size (D ∪ ends) (fun v => if h : last v ∈ ends then a ⟨_, h⟩ else v.2) (fun u hu v hv layer same => ?_)
        (by omega)).1.trans (Law.pr_mono _ fun φ takes => ?_)
    · rw [dite_eq_left (mem' hu), dite_eq_left (mem' hv)] at same
      exact injective u v layer (congrArg Subtype.val (distinct same))
    · have atEnd (v : ends) : φ v.1.1 v.1.2 = a v :=
        (takes v (mem_union_right _ v.2)).trans ((dite_eq_left (mem' (mem_union_right _ v.2))).trans
          (congrArg a (Subtype.ext (fixed v v.2))))
      exact ⟨funext atEnd, fun v hv => (takes v (mem_union_left _ hv)).trans ((dite_eq_left (mem v hv)).trans (atEnd _).symm)⟩
  have birthday : (1 - #D ^ 2 / N : ℝ) ≤ (unif (ends → X)).pr Injective := by
    have collision := pr_not_injective (ι := ends) (α := X)
    rw [Law.pr_not, Fintype.card_coe, size] at collision
    have : (#ends ^ 2 / N : ℝ) ≤ #D ^ 2 / N := by gcongr
    linarith
  rw [Law.pr_eq_sum_fiber _ _ fun (φ : ι → Equiv.Perm X) (v : ends) => φ v.1.1 v.1.2, sum_eq_card_mul_ex_unif]
  calc _ ≤ (unif (ends → X)).pr Injective / N ^ #D := by gcongr
    _ = Fintype.card (ends → X) * (unif (ends → X)).ex fun a => if Injective a then (1 / N ^ (#D + #ends) : ℝ) else 0 := by
        rw [Law.ex_ite, Fintype.card_fun, Fintype.card_coe, size, Nat.cast_pow, pow_add, mul_zero, add_zero]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Law.ex_mono _ fun a => by
        split_ifs with distinct
        exacts [labelled a distinct, Law.pr_nonneg ..]) (Nat.cast_nonneg _)

end

/-! ## The paths of a good transcript -/

variable {p : Params}

open Fin.NatCast in
/-- Let an edge lead from each vertex `v` in `D` to the vertex `step v` of the next layer. If no path has `L` edges, then
every path has an end, and it meets each layer at most once. -/
theorem exists_pathEnd {V : Type} {step : V → V} (injective : Injective step) (layer : V → Fin p.L)
    (next : ∀ v, layer (step v) = layer v + 1) {D : Finset V} (short : ∀ v, ∃ d < p.L, step^[d] v ∉ D) :
    ∃ last : V → V, (∀ v, last v ∉ D) ∧ (∀ v ∉ D, last v = v) ∧ (∀ v ∈ D, last (step v) = last v) ∧
      ∀ u v, layer u = layer v → last u = last v → u = v := by
  classical
  have leaves (v : V) : ∃ d, step^[d] v ∉ D := (short v).imp fun _ h => h.2
  have near (v : V) : Nat.find (leaves v) < p.L := let ⟨_, lt, out⟩ := short v; (Nat.find_min' _ out).trans_lt lt
  have layers (v : V) (d : ℕ) : layer (step^[d] v) = layer v + (d : Fin p.L) := by
    simpa using Semiconj.iterate_right (gb := (· + 1)) next d v
  refine ⟨fun v => step^[Nat.find (leaves v)] v, fun v => Nat.find_spec (leaves v),
    fun v out => congrArg (step^[·] v) ((Nat.find_eq_zero (leaves v)).2 out),
    fun v hv => (congrArg (step^[·] v) (Nat.find_comp_succ (leaves v) (leaves (step v)) (not_not.2 hv))).symm,
    fun u v level same => ?_⟩
  have distance := congrArg layer same
  rw [layers, layers, level] at distance
  replace distance := CharP.natCast_injOn_Iio (Fin p.L) p.L (near u) (near v) (add_left_cancel distance)
  exact injective.iterate _ (same.trans (congrArg (step^[·] v) distance.symm))

/-- The vertices at which the edges of a transcript start. -/
def starts (τ : List (Exchange p)) : Finset (Fin p.L × Block p) := (τ.map fun e => (member e, input e)).toFinset

/-- The edge that starts at `v` passes through a member of the ring `π` and then through a lookup. -/
def edge (T : Tables p) (π : Members p) (v : Fin p.L × Block p) : Fin p.L × Block p := (v.1 + 1, lookup T v.1 (π v.1 v.2))

variable {T : Tables p} {τ : List (Exchange p)} {π : Members p}

theorem mem_starts {v : Fin p.L × Block p} : v ∈ starts τ ↔ ∃ e ∈ τ, (member e, input e) = v :=
  List.mem_toFinset.trans List.mem_map

theorem edge_injective : Injective (edge T π) :=
  LeftInverse.injective (g := fun v => (v.1 - 1, (π (v.1 - 1)).symm (unlookup T (v.1 - 1) v.2))) fun v => by simp [edge]

section
variable (agrees : Agrees (ringOracle π) τ)
include agrees

theorem apply_input {e : Exchange p} (mem : e ∈ τ) : π (member e) (input e) = output e :=
  (answer_iff_triple π e).1 (agrees e mem)

theorem agrees_iff (π' : Members p) : Agrees (ringOracle π') τ ↔ ∀ v ∈ starts τ, π' v.1 v.2 = π v.1 v.2 := by
  refine ⟨fun h v hv => ?_,
    fun h e he => (answer_iff_triple π' e).2 ((h _ (mem_starts.2 ⟨e, he, rfl⟩)).trans (apply_input agrees he))⟩
  obtain ⟨e, he, rfl⟩ := mem_starts.1 hv
  exact (apply_input h he).trans (apply_input agrees he).symm

/-- A path of `L` edges would be a chain. -/
theorem paths_are_short (good : ¬IsBad T τ) (v : Fin p.L × Block p) : ∃ d < p.L, (edge T π)^[d] v ∉ starts τ := by
  by_contra! around
  have recorded (d : ℕ) : ∃ i : Fin τ.length, (member τ[i], input τ[i]) = (edge T π)^[d % p.L] v := by
    obtain ⟨e, he, same⟩ := mem_starts.1 (around _ (Nat.mod_lt d p.positive.1))
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    exact ⟨i, same⟩
  choose i start using recorded
  refine good ⟨i, fun j hj => ?_⟩
  have here := start j
  have link := start (j + 1)
  rw [Nat.mod_eq_of_lt (by omega)] at here link
  rw [iterate_succ_apply', ← here] at link
  rwa [edge, apply_input agrees (e := τ[i j]) (List.getElem_mem _), Prod.mk.injEq] at link

/-! ## The two probabilities -/

/-- In the ideal world a transcript prescribes one value for each edge. -/
theorem pr_ideal_le (room : #(starts τ) < 2 ^ p.n) :
    (idealWorld p).pr (Agrees · τ) ≤ 1 / ((2 ^ p.n : ℕ) - #(starts τ)) ^ #(starts τ) :=
  (Law.pr_congr (unif _) (agrees_iff agrees)).trans_le (pr_prescribed (by simp) (starts τ) (fun v => π v.1 v.2)
    (fun u _ v _ layer same => Prod.ext layer ((π v.1).injective (layer ▸ same))) room).2

/-- In the real world it is enough that the labels are constant along each path. -/
theorem le_pr_real (good : ¬IsBad T τ) (room : 2 * #(starts τ) < 2 ^ p.n) :
    ((1 - #(starts τ) ^ 2 / (2 ^ p.n : ℕ)) / (2 ^ p.n : ℕ) ^ #(starts τ) : ℝ) ≤ (realWorld T).pr (Agrees · τ) := by
  obtain ⟨last, outside, fixed, along, once⟩ :=
    exists_pathEnd edge_injective Prod.fst (fun _ => rfl) (paths_are_short agrees good)
  refine (le_pr_constant_on_paths (by simp) (starts τ) last (fun v => fixed _ (outside v)) once room).trans
    (Law.pr_mono (unif _) fun φ constant => (agrees_iff agrees _).2 fun v hv => closedRing_eq_iff.2 ?_)
  have label (u) : φ u.1 u.2 = φ (last u).1 (last u).2 := if hu : u ∈ starts τ then constant u hu else by rw [fixed u hu]
  exact (label v).trans (along v hv ▸ (label (edge T π v)).symm)

end

/-- The ratio of the two probabilities. -/
theorem ratio_le {m : ℕ} {N : ℝ} (room : m < N) (small : m ^ 2 / N ≤ 1) :
    (1 - 2 * (m ^ 2 / N)) * (1 / (N - m) ^ m) ≤ (1 - m ^ 2 / N) / N ^ m := by
  have pos : 0 < N := m.cast_nonneg.trans_lt room
  have left : 0 < N - m := sub_pos.2 room
  have bernoulli : 1 - m ^ 2 / N ≤ ((N - m) / N) ^ m :=
    le_of_eq_of_le (by field) (one_add_mul_sub_le_pow (by linarith [div_pos left pos]) m)
  calc _ ≤ (1 - m ^ 2 / N) * ((N - m) / N) ^ m * (1 / (N - m) ^ m) := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left bernoulli (sub_nonneg.2 small), sq_nonneg (m ^ 2 / N)]) (by positivity)
    _ = _ := by rw [div_pow]; field_simp

/-- **Lemma 7.2.** A good transcript is almost as likely in the real world as in the ideal one. -/
theorem good_transcripts_are_likely {q : ℕ} (possible : Possible (idealWorld p) τ) (few : τ.length ≤ q) (good : ¬IsBad T τ) :
    (1 - 2 * (q ^ 2 / 2 ^ p.n)) * (idealWorld p).pr (Agrees · τ) ≤ (realWorld T).pr (Agrees · τ) := by
  obtain ⟨O, hO, agrees⟩ := possible
  obtain ⟨π, rfl⟩ := mem_support_law.1 hO
  obtain large | small := le_or_gt 1 (2 * (q ^ 2 / 2 ^ p.n : ℝ))
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 large) (Law.pr_nonneg ..)).trans (Law.pr_nonneg ..)
  have room : 2 * q ^ 2 < 2 ^ p.n := by
    rw [← mul_div_assoc, div_lt_one (by positivity)] at small
    exact_mod_cast small
  have square : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have edges : #(starts τ) ≤ q := (List.toFinset_card_le _).trans (by simpa using few)
  have ideal := pr_ideal_le (π := π) agrees (by omega)
  have real := le_pr_real (π := π) agrees good (by omega)
  rw [Nat.cast_pow, Nat.cast_ofNat] at ideal real
  generalize #(starts τ) = m at edges ideal real
  have fewer : (m ^ 2 / 2 ^ p.n : ℝ) ≤ q ^ 2 / 2 ^ p.n := by gcongr
  exact (mul_le_mul (by linarith) ideal (Law.pr_nonneg ..) (by linarith)).trans
    ((ratio_le (m := m) (N := 2 ^ p.n) (by exact_mod_cast (by omega : m < 2 ^ p.n)) (by linarith)).trans real)

end WhiteBox.Ideal
