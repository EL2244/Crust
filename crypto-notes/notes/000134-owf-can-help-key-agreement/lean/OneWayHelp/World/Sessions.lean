import OneWayHelp.World.Random
import OneWayHelp.World.Execution
import OneWayHelp.Inverter.Definition

/-!
# The large sessions of a world

The inverter is about the sessions at the large parameters `B`. In a random world they are uniform, and independent of
the small layers and of all the bijections on the keys.
-/

noncomputable section
namespace OneWayHelp
open Function

/-- The sessions at the parameters in `B`. -/
abbrev LargeSession (B : Finset Param) : Type := Σ κ : B, Session κ.val

/-- Their parameters. -/
abbrev paramOf (B : Finset Param) (σ : LargeSession B) : Param := σ.1.val

/-- There are few sessions, compared with the chance that an action in one of them matters. -/
theorem sum_largeSession_le (B : Finset Param) :
    ∑ σ : LargeSession B, (1 / 2 ^ (4 * (paramOf B σ).val) : ℝ) ≤ ∑ κ ∈ B, (1 / 2 ^ κ.val : ℝ) := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort B]
  refine Finset.sum_le_sum fun κ _ =>
    le_of_eq_of_le ?_ (one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_mul_of_pos_left _ two_pos))
  simp only [paramOf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_str, nsmul_eq_mul, pow_mul', pow_mul']
  push_cast
  field_simp

namespace World
variable {B : Finset Param} (Z : World)

variable (B) in
/-- The data of the large sessions. -/
def sessions : Sessions (paramOf B) := fun σ => (Z σ.1.val).session σ.2

/-- The world with other data in the large sessions. -/
def withSessions (D : Sessions (paramOf B)) : World := fun κ =>
  { Z κ with session := fun σ => if h : κ ∈ B then D ⟨⟨κ, h⟩, σ⟩ else (Z κ).session σ }

/-- The world with other data in one large session. -/
def withSession (σ : LargeSession B) (d : SessionData (paramOf B σ)) : World :=
  update Z σ.1.val { Z σ.1.val with session := update (Z σ.1.val).session σ.2 d }

theorem withSessions_sessions : Z.withSessions (Z.sessions B) = Z :=
  funext fun _ => Layer.ext rfl rfl (funext fun _ => dite_eq_right_iff.2 fun _ => rfl)

theorem sessions_withSessions (D : Sessions (paramOf B)) : (Z.withSessions D).sessions B = D :=
  funext fun σ => dite_eq_left σ.1.2

theorem withSessions_of_notMem (D : Sessions (paramOf B)) {κ : Param} (h : κ ∉ B) : Z.withSessions D κ = Z κ :=
  Layer.ext rfl rfl (funext fun _ => dite_eq_right h)

theorem withSessions_withSessions (D D' : Sessions (paramOf B)) :
    (Z.withSessions D).withSessions D' = Z.withSessions D' :=
  funext fun _ => Layer.ext rfl rfl (funext fun _ => dite_congr rfl (fun _ => rfl) fun h => dite_eq_right h)

theorem withSessions_withSession (σ : LargeSession B) (d : SessionData (paramOf B σ)) (D : Sessions (paramOf B)) :
    (Z.withSession σ d).withSessions D = Z.withSessions D := by
  obtain ⟨⟨κ, large⟩, σ⟩ := σ
  funext κ'
  by_cases e : κ' = κ
  · subst e
    simp only [withSessions, withSession, update_self, dite_eq_left large]
  · simp only [withSessions, withSession, update_of_ne e]

theorem sessions_withSession (σ : LargeSession B) (d : SessionData (paramOf B σ)) :
    (Z.withSession σ d).sessions B = update (Z.sessions B) σ d := by
  refine eq_update_iff.2 ⟨by simp only [sessions, withSession, update_self], ?_⟩
  obtain ⟨⟨κ, large⟩, σ⟩ := σ
  rintro ⟨⟨κ', large'⟩, σ'⟩ ne
  by_cases e : κ' = κ
  · subst e
    have ne : σ' ≠ σ := fun e => ne (e ▸ rfl)
    simp only [sessions, withSession, update_self, update_of_ne ne]
  · simp only [sessions, withSession, update_of_ne e]

variable {ν : Law World}

/-- Drawing one large session afresh changes nothing. -/
theorem ex_withSession (uniform : ∀ κ ∈ B, UniformAt κ ν) (σ : LargeSession B) (φ : World → ℝ) :
    ν.ex φ = ν.ex fun Z => (unif (SessionData (paramOf B σ))).ex fun d => φ (Z.withSession σ d) := by
  refine (uniform _ σ.1.2 _).trans (Eq.trans (Law.ex_congr _ fun Z => ?_) (uniform _ σ.1.2 _).symm)
  simp only [withSession, update_self, update_idem]
  rw [← ex_unif_comp (Layer.isPart_session σ.2).law_set, ex_unif_pair]

/-- Nor does drawing all of them afresh. -/
theorem ex_withSessions (uniform : ∀ κ ∈ B, UniformAt κ ν) (φ : World → ℝ) :
    ν.ex φ = ν.ex fun Z => (unif (Sessions (paramOf B))).ex fun D => φ (Z.withSessions D) := by
  suffices ∀ C : Finset (LargeSession B), ν.ex φ = (Law.pi fun σ => unif (SessionData (paramOf B σ))).ex fun D =>
      ν.ex fun Z => φ (Z.withSessions (C.piecewise D (Z.sessions B))) by
    rw [this Finset.univ, ← unif_pi]
    simp only [Finset.piecewise_univ]
    exact Law.ex_comm ..
  intro C
  induction C using Finset.induction_on with
  | empty => simp only [Finset.piecewise_empty, withSessions_sessions, Law.ex_const]
  | insert σ C new ih =>
    refine ih.trans (Eq.trans (Law.ex_congr _ fun D => ?_) (Law.ex_pi_update _ σ _).symm)
    refine (ex_withSession uniform σ _).trans (Eq.trans (Law.ex_congr _ fun Z => Law.ex_congr _ fun d => ?_)
      (Law.ex_comm ..))
    rw [withSessions_withSession, sessions_withSession]
    refine congrArg (fun D => φ (Z.withSessions D)) (funext fun τ => ?_)
    obtain rfl | ne := eq_or_ne τ σ
    · simp [new]
    · simp [Finset.piecewise, ne]

end World
end OneWayHelp
