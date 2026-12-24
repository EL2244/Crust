import Vrf.Symmetric.Keys.Statement.Calls
import Vrf.Math.Ideal.Main
/-! # Classical owners: the cipher given the entries read so far -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Ideal Finset
open scoped ENNReal
variable {κ X Z Z' α ι Ω : Type} {V' : Z' → Type} [Fintype κ] [Fintype X] [Nonempty X] {T : Entries κ X}

theorem mean_union (p : PMF Ω) (s : Finset ι) (E : ι → Ω → Prop) {c : ℝ≥0∞} (h : ∀ i ∈ s, mean p (fun w => ind (E i w)) ≤ c) :
    mean p (fun w => ind (∃ i ∈ s, E i w)) ≤ s.card * c :=
  (mean_mono p fun w _ => ind_exists_mem_le s (E · w)).trans (by rw [mean_sum]; simpa using sum_le_card_nsmul s _ c h)
/-- One over the number of blocks that `d` entries leave. -/
def rest (X : Type) [Fintype X] (d : ℕ) : ℝ≥0∞ := ((Fintype.card X - d : ℕ) : ℝ≥0∞)⁻¹
theorem fits_of_mem (hT : Valid T) {E} (h : E ∈ (posterior T).support) : Ideal.Fits T E :=
  mem_fitting.1 ((mem_unifOn hT.fitting_nonempty).1 h)
theorem post_step (hT : Valid T) (z) (φ : X → (κ → Equiv.Perm X) → ℝ≥0∞) {c : X → ℝ≥0∞}
    (h : ∀ b, Valid (entry z b :: T) → mean (posterior (entry z b :: T)) (φ b) ≤ c b) :
    mean (posterior T) (fun E => φ (answer E z) E) ≤ mean (unifOn (allowed T z)) c :=
  ((Lazy.cipher κ X).step z T hT φ).trans_le (mean_mono _ fun b hb => h b ((Lazy.cipher κ X).ok_upd z T hT b hb))
/-- A new call gets a given answer, and then an event follows. -/
theorem post_then (hT : Valid T) {z} (hz : New T z) (b₀ : X) (P : (κ → Equiv.Perm X) → Prop) {c : ℝ≥0∞} {d : ℕ} (hd : T.length ≤ d)
    (hP : Valid (entry z b₀ :: T) → mean (posterior (entry z b₀ :: T)) (fun E => ind (P E)) ≤ c) :
    mean (posterior T) (fun E => ind (answer E z = b₀ ∧ P E)) ≤ rest X d * c := by
  refine (post_step hT z (fun b E => ind (b = b₀ ∧ P E)) (c := fun b => ind (b = b₀) * c) fun b v => ?_).trans ?_
  · by_cases e : b = b₀
    · subst e; simpa using hP v
    · simp [e]
  · rw [mean_mul_const, mean_ind_eq]
    exact mul_le_mul_left ((new_mass_le hT hz b₀).trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2
      (Nat.sub_le_sub_left ((keyed_le _ _).trans hd) _)))) _
/-- The entries hold this cipher key and input. -/
def In (T : Entries κ X) (u : κ × X) : Prop := ∃ y, (u.1, u.2, y) ∈ T
theorem post_entry (hT : Valid T) {u} (hu : ¬ In T u) (y : X) {d : ℕ} (hd : T.length ≤ d) :
    mean (posterior T) (fun E => ind (E u.1 u.2 = y)) ≤ rest X d := by
  have := post_then hT (z := (u.1, .inl u.2)) (fun b h => hu ⟨b, h⟩) y (fun _ => True) hd fun _ => mean_ind_le_one _ _
  rw [mul_one] at this
  exact (mean_ind_mono _ fun E _ h => ⟨h, trivial⟩).trans this
omit [Fintype κ] [Fintype X] [Nonempty X] in
theorem not_in_cons {u u' : κ × X} (hu : ¬ In T u') (ne : u ≠ u') (b : X) : ¬ In (entry (u.1, .inl u.2) b :: T) u' := fun ⟨y, h⟩ =>
  (List.mem_cons.1 h).elim (fun e => ne (Prod.ext (congrArg (·.1) e).symm (congrArg (·.2.1) e).symm)) fun h => hu ⟨y, h⟩
theorem post_two (hT : Valid T) {u u'} (hu : ¬ In T u) (hu' : ¬ In T u') (ne : u ≠ u') (y y' : X) {d : ℕ} (hd : T.length + 1 ≤ d) :
    mean (posterior T) (fun E => ind (E u.1 u.2 = y ∧ E u'.1 u'.2 = y')) ≤ rest X d * rest X d :=
  post_then hT (z := (u.1, .inl u.2)) (fun b h => hu ⟨b, h⟩) y _ (by omega) fun v => post_entry v (not_in_cons hu' ne y) y' hd
/-- The value at an unread place is a given function of the value at another place. -/
theorem post_link (hT : Valid T) {u u'} (hu' : ¬ In T u') (ne : u ≠ u') (f : X → X) {d : ℕ} (hd : T.length + 1 ≤ d) :
    mean (posterior T) (fun E => ind (E u'.1 u'.2 = f (E u.1 u.2))) ≤ rest X d :=
  (post_step hT (u.1, .inl u.2) (fun b E => ind (E u'.1 u'.2 = f b)) fun b v =>
    post_entry v (not_in_cons hu' ne b) (f b) hd).trans_eq (mean_const _ _)
/-- A call that the entries answer adds no entry. -/
theorem listed {E z} (hE : Ideal.Fits T E) (hz : ¬ New T z) : entry z (answer E z) ∈ T := by
  obtain ⟨b, hb⟩ := not_forall.1 hz
  rw [hE.answer_eq (not_not.1 hb)]; exact not_not.1 hb

variable (e : Z → κ × (X ⊕ X)) (g : Table V')
/-- The cipher, read at the points `e z`, beside fixed side oracles. -/
def seen (E : κ → Equiv.Perm X) : Table (Two (fun _ : Z => X) V') := fun | .inl z => answer E (e z) | .inr z => g z
/-- While the entries are clean (`C`), call number `t` spoils them with chance `a t`, and the output wins with chance `b`. -/
theorem steps (C : Entries κ X → (κ → Equiv.Perm X) → Prop) (win : (κ → Equiv.Perm X) → α → Prop) (H : ℕ) (a : ℕ → ℝ≥0∞) (b : ℝ≥0∞)
    (step : ∀ T z, Valid T → T.length < H →
      mean (posterior T) (fun E => ind (C T E ∧ ¬ C (entry z (answer E z) :: T) E)) ≤ a T.length)
    (last : ∀ T y, Valid T → T.length ≤ H → mean (posterior T) (fun E => ind (C T E ∧ win E y)) ≤ b)
    (p : Prog (Z ⊕ Z') (Two (fun _ => X) V') α) : ∀ n T, Valid T → Law.Calls Sum.isLeft p n → T.length + n = H →
    mean (posterior T) (fun E => mean (fixed (seen e g E) p) fun y => ind (C T E ∧ win E y)) ≤ ∑ i ∈ Ico T.length H, a i + b := by
  induction p with
  | ret y => exact fun n T v _ l => by simpa [fixed] using le_add_left (last T y v (by omega))
  | draw q k ih =>
    intro n T v c l
    simp only [fixed, mean_bind]
    rw [mean_comm]; exact mean_le _ fun x hx => ih x n T v (c x hx) l
  | ask x k ih =>
    intro n T v c l
    rcases x with z | z
    · have n1 : 1 ≤ n := c.1
      calc _ ≤ mean (posterior T) fun E => ind (C T E ∧ ¬ C (entry (e z) (answer E (e z)) :: T) E) +
            mean (fixed (seen e g E) (k (answer E (e z)))) fun y => ind (C (entry (e z) (answer E (e z)) :: T) E ∧ win E y) := by
            refine mean_mono _ fun E _ => ?_
            rw [add_comm, ← mean_add_const]
            refine mean_mono _ fun y _ => le_trans (ind_mono fun h => ?_) (ind_or_le _ _)
            tauto
        _ ≤ a T.length + (∑ i ∈ Ico (T.length + 1) H, a i + b) := by
            rw [mean_add]
            refine add_le_add (step T _ v (by omega)) ((post_step v (e z) (fun r E => mean (fixed (seen e g E) (k r)) fun y =>
              ind (C (entry (e z) r :: T) E ∧ win E y)) (c := fun _ => ∑ i ∈ Ico (T.length + 1) H, a i + b) fun r v' => ih r (n - 1) _ v' (c.2 r) ?_).trans_eq (mean_const _ _))
            rw [List.length_cons]; omega
        _ = _ := by rw [sum_eq_sum_Ico_succ_bot (by omega : T.length < H), add_assoc]
    · exact ih (g z) n T v (c.2 _) l
/-- The bound of each side draw, and then its mean. -/
theorem classical_of {C : Type} (t : (κ → Equiv.Perm X) → Table fun _ : Z => X) (ht : ∀ E z, t E z = answer E (e z)) (τ : PMF Ω)
    (amb : (κ → Equiv.Perm X) → Ω → C → Prop) (H : ℕ) (bound : ℝ → ℝ) (clean : Ω → Entries κ X → (κ → Equiv.Perm X) → Prop)
    (a : ℕ → Ω → ℕ → ℝ≥0∞) (b : ℕ → ℝ≥0∞) (nil : ∀ w E, clean w [] E)
    (step : ∀ h w T z, Valid T → T.length < h →
      mean (posterior T) (fun E => ind (clean w T E ∧ ¬ clean w (entry z (answer E z) :: T) E)) ≤ a h w T.length)
    (last : ∀ h w T c, Valid T → T.length ≤ h → mean (posterior T) (fun E => ind (clean w T E ∧ amb E w c)) ≤ b h)
    (sum : ∀ h < H, 0 ≤ bound h ∧ mean τ (fun w => ∑ i ∈ range h, a h w i + b h) ≤ .ofReal (bound h)) :
    HardClassical (ciphers κ X) t τ amb H bound := fun Z' α V' tab name p h l c => by
  refine ENNReal.toReal_le_of_le_ofReal (sum h l).1 (le_trans ?_ (sum h l).2)
  simp only [pair, mean_bind, mean_map]
  rw [mean_comm]
  refine mean_mono _ fun w _ => ?_
  have := steps e (tab w) (clean w) (fun E y => amb E w (name w y)) h (a h w) (b h) (step h w) (fun T y => last h w T _) p h []
    valid_nil c (by simp)
  rw [cipher_post_nil, List.length_nil, ← range_eq_Ico] at this
  refine le_trans (le_of_eq (mean_congr _ fun E _ => ?_)) this
  have : tabs t tab (E, w) = seen e (tab w) E := funext fun | .inl z => ht E z | .inr _ => rfl
  simp only [this, nil, true_and]
/-- Core's points of a cipher as points of `Ideal.World.cipher`. -/
def side (x : κ × Bool × X) : κ × (X ⊕ X) := (x.1, if x.2.1 then .inl x.2.2 else .inr x.2.2)
omit [Nonempty X] in
theorem cipher_side (E : κ → Equiv.Perm X) (x) : Keys.cipher E x = answer E (side x) := by
  rcases x with ⟨k, _ | _, x⟩ <;> rfl
end Vrf.Symmetric.Keys
