import AESIndependence.AnySBox.Across
import AESIndependence.AnySBox.RandomMaps
import AESIndependence.Word.Scalings

/-!
# From one word after the matrix to additions between the words before it

Fix a subspace `Y` of a word, with about half of its bits. After the matrix, take the maps that add a function of the
remaining bits of one word to its bits in `Y`. Seen from before the matrix, they read half of every word and write to
the other half of every word. Three applications of Lemma 8.3 untangle this. The first makes the maps read a single
word, the second makes them write anything to a single word, and the third lets them read all bits.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv Function

variable {ι F : Type} [DecidableEq ι] [Field F] [Module (ZMod 2) F] (Y : AddSubgroup F) (I : Set ι)

/-- Read a bit of the word `φ x` modulo `Y`, and write `u i y` to every word `i`, for some `y` in `Y`. -/
def allToAll (u : ι → Perm F) (φ : (ι → F) →+ F) : Set ((ι → F) → ι → F) :=
  {h | ∃ α : Character F, (∀ y ∈ Y, α y = 0) ∧ ∃ y ∈ Y, h = fun x => α (φ x) • fun i => u i y}

/-- Read a bit of one word modulo `Y`, and write the same element of `Y` to every word. -/
def oneToAll : Set ((ι → F) → ι → F) :=
  {h | ∃ α : Character F, (∀ y ∈ Y, α y = 0) ∧ ∃ j, ∃ y ∈ Y, h = fun x => α (x j) • fun _ => y}

/-- Read a bit of one word outside `I` modulo `Y`, and write anything to one word in `I`. -/
def oneToOne : Set ((ι → F) → ι → F) :=
  {h | ∃ α : Character F, (∀ y ∈ Y, α y = 0) ∧ ∃ j ∉ I, ∃ i ∈ I, ∃ w, h = fun x => α (x j) • Pi.single i w}

omit [Module (ZMod 2) F] in
/-- A column that depends on one choice for each word, split into the word `j` and the rest. -/
theorem split_word {Γ : Type} (x : ι → Γ → F) (γ : ι → Γ) (j : ι) (δ : Γ) :
    (fun i => x i (update γ j δ i)) = Pi.single j (x j δ) + update (fun i => x i (γ i)) j 0 := by
  funext i
  obtain rfl | ne := eq_or_ne i j <;> simp [*]

variable [Fintype ι] [Fintype F] [DecidableEq F]

/-- Step 1: conjugate by maps that fix `Y`. -/
theorem covers_oneToAll {u : ι → Perm F} {φ : (ι → F) →+ F} (linear : ∀ i, u i ∈ linearGroup F)
    (inverse : ∀ w, φ (fun i => u i w) = w) (injective : ∀ j, Injective fun w => φ (Pi.single j w)) :
    Covers (allToAll Y u φ) (oneToAll Y) (1 - Nat.card Y / (Fintype.card F - Nat.card Y)) := by
  have shear {α : Character F} (hα : ∀ y ∈ Y, α y = 0) {s : (ι → F) → F}
      (hs : ∀ x, ∀ y ∈ Y, s (x + fun _ => y) = s x + y)
      {y : F} (hy : y ∈ Y) : IsShear {x | ∃ y ∈ Y, x = fun _ => y} fun x => α (s x) • fun _ => y := by
    refine ⟨fun x => ⟨α (s x) • y, ZMod.smul_mem hy _, rfl⟩, ?_⟩
    rintro x _ ⟨y', hy', rfl⟩
    simp only [hs x y' hy', map_add, hα y' hy', add_zero]
  have linear' (i : ι) (g : fixing Y) : u i * g.1 ∈ linearGroup F := mul_mem (linear i) g.2.1
  refine .of_escape {x | ∃ y ∈ Y, x = fun _ => y} _ linear' ?_ ?_
  · rintro _ ⟨α, hα, j, y, hy, rfl⟩
    exact shear hα (s := fun x => x j) (fun _ _ _ => rfl) hy
  rintro χ _ ⟨α₀, hα₀, j, y, hy, rfl⟩ ne
  obtain ⟨z, hz⟩ := exists_vector χ (fun x => x) fun _ => y
  have outside : z j ∉ Y := fun mem => ne ((hz (α₀.comp (Block.word F j).proj)).trans (hα₀ _ mem))
  have equation (γ : ι → fixing Y)
      (escapes : Escapes {x | ∃ y ∈ Y, x = fun _ => y} (allToAll Y u φ) χ fun i => u i * γ i) :
      φ (fun i => u i ((γ i).1 (z i))) ∈ Y := mem_of_forms fun α hα => by
    let s : (ι → F) →+ F := φ.comp (.mk' _ (wordwise_le_linearGroup (layer_mem_each fun i => linear' i (γ i))))
    have diagonal (y : F) (hy : y ∈ Y) : s (fun _ => y) = y :=
      (congrArg φ (funext fun i => congrArg (u i) ((γ i).2.2 ⟨y, hy⟩))).trans (inverse y)
    refine (hz (α.comp s)).symm.trans <|
      escapes _ (shear hα (s := s) (fun x y hy => by rw [map_add, diagonal y hy]) hy) _ ⟨α, hα, y, hy, rfl⟩
        fun x i => ?_
    exact (linear_smul (linear' i (γ i)) _ y).trans (congrArg _ (congrArg (u i) ((γ i).2.2 ⟨y, hy⟩)))
  refine ⟨j, fun γ => (Law.pr_mono _ fun δ escapes => ?_).trans (pr_fixing_le outside
    (θ := fun w => φ (Pi.single j (u j w)) + φ (update (fun i => u i ((γ i).1 (z i))) j 0))
    fun _ _ h => (u j).injective (injective j (add_right_cancel h)))⟩
  have := equation _ escapes
  rwa [split_word fun i (g : fixing Y) => u i (g.1 (z i)), map_add] at this

/-- Step 2: scale the words in `I`. -/
theorem covers_oneToOne :
    Covers (oneToAll Y) (oneToOne Y I) (1 - Fintype.card F / Nat.card Y / (Fintype.card F - 1)) := by
  classical
  have shear {α : Character F} (hα : ∀ y ∈ Y, α y = 0) {j : ι} (hj : j ∉ I) {v : ι → F} (hv : ∀ k ∉ I, v k ∈ Y) :
      IsShear {x : ι → F | ∀ k ∉ I, x k ∈ Y} fun x => α (x j) • v :=
    ⟨fun x k hk => ZMod.smul_mem (hv k hk) _, fun x u hu => by simp [hα _ (hu j hj)]⟩
  have linear (c : Fˣ) : scale c ∈ linearGroup F := mul_add (c : F)
  refine .of_escape {x | ∀ k ∉ I, x k ∈ Y} (fun i (c : Fˣ) => scale (if i ∈ I then c else 1)⁻¹)
    (fun _ _ => linear _) ?_ ?_
  · rintro _ ⟨α, hα, j, hj, i, hi, w, rfl⟩
    exact shear hα hj fun k hk => by rw [single_mem_supported hi w k hk]; exact Y.zero_mem
  rintro χ _ ⟨α, hα, j, hj, i, hi, w, rfl⟩ ne
  obtain ⟨β, hβ⟩ := exists_form χ fun x => α (x j)
  rw [hβ] at ne
  refine ⟨i, fun γ => (Law.pr_mono _ fun c escapes y hy => ?_).trans
    (pr_restriction_le (β := β.comp (Block.word F i).incl)
      ne Y fun y => -β (update (fun k => scale (if k ∈ I then γ k else 1) y) i 0))⟩
  have := escapes _ (shear hα hj (v := fun k => scale (if k ∈ I then update γ i c k else 1) y)
    fun k hk => by simpa [hk]) _ ⟨α, hα, j, y, hy, rfl⟩
    fun x k => by rcases Binary.bit_cases (α (x j)) with e | e <;> simp [e, hj, -map_inv]
  rw [hβ, split_word fun k c => scale (if k ∈ I then c else 1) y, map_add, ite_eq_left hi] at this
  exact eq_neg_of_add_eq_zero_left this

/-- Step 3: scale the words outside `I`. -/
theorem covers_across : Covers (oneToOne Y I) (across F I) (1 - (Nat.card Y - 1) / (Fintype.card F - 1)) := by
  refine .of_escape (supported F I) (fun _ (c : Fˣ) => scale c) (fun _ c => mul_add (c : F)) (fun _ h => h.2)
    fun χ h hh ne => ?_
  obtain ⟨i, hi, j, hj, α₀, w, ne⟩ := exists_rank_one hh ne
  obtain ⟨z, hz⟩ := exists_vector χ (fun x => x j) (Pi.single i w)
  have z0 : z ≠ 0 := fun zero => ne (by rw [hz, zero, map_zero])
  refine ⟨j, fun γ => (Law.pr_mono _ fun c escapes => mem_of_forms fun α hα => ?_).trans (pr_multiple_mem_le z0 Y)⟩
  refine (hz (α.comp (.mulLeft (c : F)))).symm.trans <| escapes (fun x => α (c * x j) • Pi.single i w)
    ⟨fun x => ?_, fun x u hu => by simp [hu j hj]⟩ _ ⟨α, hα, j, hj, i, hi, update γ j c i * w, rfl⟩ fun x k => ?_
  · simpa only [← Pi.single_smul'] using single_mem_supported hi _
  · obtain rfl | hk := eq_or_ne k i
    · rcases Binary.bit_cases (α (c * x j)) with e | e <;> simp [e]
    · simp [hk]

/-- **Lemma 11.3.** Let `f` be fixed by the linear maps of the words before the matrix. If it is almost fixed by those
after the matrix, then it is almost fixed by adding linear functions of the words outside `I` to those in `I`. Here `n`
is the size of the subspace `Y`. -/
theorem exists_covers {a : ℕ} {M : (Fin a → F) ≃+ (Fin a → F)} (hM : InvertibleBlocks M) {w : ℕ} {n ω₁ ω₂ ω₃ : ℝ}
    (hn : n = 2 ^ w) (small : n < Fintype.card F) (h₁ : n ≤ ω₁ * (Fintype.card F - n))
    (h₂ : Fintype.card F / n ≤ ω₂ * (Fintype.card F - 1)) (h₃ : n - 1 ≤ ω₃ * (Fintype.card F - 1))
    (one₁ : ω₁ ≤ 1) (one₂ : ω₂ ≤ 1) :
    ∃ B, adding B ≤ after (M.toEquiv : Perm (Fin a → F)) (wordwise (Fin a) F) ∧
      ∀ I, Covers B (across F I) ((1 - ω₁) * ((1 - ω₂) * (1 - ω₃))) := by
  obtain ⟨j, blocks⟩ := hM
  obtain ⟨Y, card⟩ := exists_subspace (W := F) (w := w) (by rw [hn] at small; exact_mod_cast small.le)
  obtain rfl : n = Nat.card Y := by rw [hn, card]; norm_cast
  have q1 : (0 : ℝ) < Fintype.card F - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
  -- `u` is column `j` of the inverse matrix, and `φ` is row `j` of the matrix.
  let u (i : Fin a) : Perm F := .ofBijective _ (blocks i).2
  let φ : (Fin a → F) →+ F := (Block.word F j).proj.comp M.toAddMonoidHom
  have inverse (w : F) : φ (fun i => u i w) = w := show M (M.symm (Pi.single j w)) j = w by simp
  have linear (i : Fin a) : u i ∈ linearGroup F :=
    map_add ((Block.word F i).proj.comp (M.symm.toAddMonoidHom.comp (Block.word F j).incl))
  refine ⟨allToAll Y u φ, adding_le ?_, fun I => ?_⟩
  · rintro _ ⟨α, hα, y, hy, rfl⟩ g (e : ∀ x, g x = x + α (M x j) • M.symm (Pi.single j y))
    obtain ⟨τ, hτ, value⟩ := flips_linearGroup (u := y) (φ := α.toZModLinearMap 2) (hα y hy)
    suffices same : (M.toEquiv : Perm (Fin a → F)) * g = onPart j τ * M.toEquiv by
      rw [mem_after, same, mul_inv_cancel_right]
      exact onPart_mem_each hτ j
    ext x i
    show M (g x) i = onPart j τ (M x) i
    rcases Binary.bit_cases (α (M x j)) with bit | bit <;> by_cases hi : i = j <;>
      simp [e, onPart_apply, value, bit, hi]
  have step₁ := (covers_oneToAll Y linear inverse fun i => (blocks i).1.1).mono
    (sub_le_sub_left ((div_le_iff₀ (sub_pos.2 small)).2 h₁) 1)
  have step₂ := (covers_oneToOne Y I).mono (sub_le_sub_left ((div_le_iff₀ q1).2 h₂) 1)
  have step₃ := (covers_across Y I).mono (sub_le_sub_left ((div_le_iff₀ q1).2 h₃) 1)
  exact step₁.trans (step₂.trans step₃ (sub_nonneg.2 one₂)) (sub_nonneg.2 one₁)

end AESIndependence.AnySBox
