import EvaluationWithoutOT.Sessions.Oracle
import EvaluationWithoutOT.Background.Numbers

/-!
# The distribution of the oracle

All cells are independent. No measure on infinite tables is needed: each event of interest involves only the security
parameters up to some `s`, and it has the same probability under `tablesLaw S s'` for all `s' ≥ s`.
-/

noncomputable section
namespace EvaluationWithoutOT
open Filter

variable {Addr Req Ans : Type} (S : ℕ → Service Addr Req Ans)

theorem Service.publicKeys_pos (S : Service Addr Req Ans) (κ : ℕ) : 0 < S.publicKeys κ := by
  unfold Service.publicKeys; positivity

theorem Service.le_publicKeys (S : Service Addr Req Ans) (κ : ℕ) : (S.keys + 1) ^ 4 * 2 ≤ S.publicKeys κ :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 2)

/-- The security parameter to which a cell belongs. -/
def Cell.κ : Cell Addr → ℕ
  | .gen k => k.κ
  | .data κ _ _ => κ

/-- The cell is random. All other cells are zero. -/
def Cell.Live : Cell Addr → Prop
  | .gen k => k.Valid S
  | .data κ sk a => (∀ j, sk j < (S κ).keys) ∧ a ∈ (S κ).cells

/-- The law of a random cell. -/
def Cell.law : Cell Addr → Law ℕ
  | .gen k => uniformBelow ((S k.κ).publicKeys k.κ)
  | .data κ _ a => (S κ).cellLaw a

/-- Up to any security parameter there are finitely many random cells. -/
theorem finite_liveCells (s : ℕ) : {c : Cell Addr | c.Live S ∧ c.κ ≤ s}.Finite := by
  have keys (κ : ℕ) := Set.finite_range fun x : Role × Fin (S κ).keys => (.gen ⟨κ, x.1, x.2⟩ : Cell Addr)
  have data (κ : ℕ) := Set.finite_range fun x : (Role → Fin (S κ).keys) × (S κ).cells => Cell.data κ (x.1 ·) x.2.1
  refine ((Set.finite_Iic s).biUnion fun κ _ => (keys κ).union (data κ)).subset ?_
  rintro (k | ⟨κ, sk, a⟩) ⟨live, le⟩
  · exact Set.mem_biUnion le (.inl ⟨(k.role, ⟨k.val, live⟩), rfl⟩)
  · exact Set.mem_biUnion le (.inr ⟨(fun j => ⟨sk j, live.1 j⟩, ⟨a, live.2⟩), rfl⟩)

/-- The law of the tables up to the security parameter `s`. -/
def tablesLaw (s : ℕ) : Law (Tables Addr) := randomCells (finite_liveCells S s).toFinset (Cell.law S)

theorem indepCells_tablesLaw (s : ℕ) : IndepCells (tablesLaw S s) := indepCells_randomCells _ _

/-- The tables up to the security parameter `s`. -/
def upTo (s : ℕ) (O : Tables Addr) : Tables Addr := fun c => if c.κ ≤ s then O c else 0

variable {S} {s s' : ℕ} {c : Cell Addr} {O : Tables Addr}

theorem tablesLaw_map_live (live : c.Live S) (le : c.κ ≤ s) : (tablesLaw S s).map (· c) = c.law S :=
  randomCells_map_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨live, le⟩)

theorem tablesLaw_map_dead (dead : ¬(c.Live S ∧ c.κ ≤ s)) : (tablesLaw S s).map (· c) = .pure 0 :=
  randomCells_map_of_notMem _ (mt (Set.Finite.mem_toFinset _).1 dead)

theorem mem_law_of_live (hO : O ∈ (tablesLaw S s).support) (live : c.Live S) (le : c.κ ≤ s) :
    O c ∈ (c.law S).support :=
  tablesLaw_map_live live le ▸ Law.mem_support_map.2 ⟨O, hO, rfl⟩

theorem eq_zero_of_dead (hO : O ∈ (tablesLaw S s).support) (dead : ¬(c.Live S ∧ c.κ ≤ s)) : O c = 0 := by
  have : O c ∈ ((tablesLaw S s).map (· c)).support := Law.mem_support_map.2 ⟨O, hO, rfl⟩
  rwa [tablesLaw_map_dead dead, Law.support_pure, Finset.mem_singleton] at this

theorem gen_lt_publicKeys (hO : O ∈ (tablesLaw S s).support) (k : Key) : O (.gen k) < (S k.κ).publicKeys k.κ := by
  by_cases h : (Cell.gen k : Cell Addr).Live S ∧ k.κ ≤ s
  · have := mem_law_of_live hO h.1 h.2
    rwa [Cell.law, mem_support_uniformBelow (Service.publicKeys_pos ..)] at this
  · rw [eq_zero_of_dead hO (c := .gen k) h]; exact Service.publicKeys_pos ..

/-- Each pair of keys has a session with the law that the service prescribes. -/
theorem tablesLaw_map_session {κ : ℕ} (le : κ ≤ s) {sk : Role → ℕ} (valid : ∀ j, sk j < (S κ).keys) :
    (tablesLaw S s).map (session · κ sk) = (S κ).sessionLaw := by
  refine ((indepCells_tablesLaw S s).comp (e := Cell.data κ sk) fun _ _ h => (Cell.data.inj h).2.2).ext
    (indepCells_randomCells _ _) fun a => ?_
  rw [Law.map_map]
  by_cases h : a ∈ (S κ).cells
  · exact (tablesLaw_map_live (c := .data κ sk a) ⟨valid, h⟩ le).trans (randomCells_map_of_mem (S κ).cellLaw h).symm
  · exact (tablesLaw_map_dead (c := .data κ sk a) fun live => h live.1.2).trans (randomCells_map_of_notMem _ h).symm

/-- The laws for different `s` are consistent. -/
theorem tablesLaw_map_upTo (le : s ≤ s') : (tablesLaw S s').map (upTo s) = tablesLaw S s := by
  refine IndepCells.ext (fun T _ φ => ?_) (indepCells_tablesLaw S s) fun c => ?_
  · simp only [Law.ex_map]
    rw [← indepCells_tablesLaw S s' T fun O => φ (upTo s O)]
    refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => congrArg φ (funext fun c => ?_)
    simp only [Set.piecewise, upTo]
    split_ifs <;> rfl
  · rw [Law.map_map]
    by_cases hc : c.κ ≤ s
    · simp only [upTo, ite_eq_left hc]
      by_cases live : c.Live S
      · rw [tablesLaw_map_live live hc, tablesLaw_map_live live (hc.trans le)]
      · rw [tablesLaw_map_dead (s := s) fun h => live h.1, tablesLaw_map_dead fun h => live h.1]
    · simp only [upTo, ite_eq_right hc]
      rw [tablesLaw_map_dead fun h => hc h.2, Law.map_const]

/-! ## Unlikely events -/

variable (S) in
/-- The event involves finitely many security parameters and has probability at most `ε`. -/
def Unlikely (ε : ℝ) (E : Tables Addr → Prop) : Prop :=
  ∀ᶠ s in atTop, DependsOn E {c | c.κ ≤ s} ∧ (tablesLaw S s).pr E ≤ ε

variable {ε ε' : ℝ} {E F : Tables Addr → Prop}

theorem Unlikely.intro (dep : DependsOn E {c | c.κ ≤ s}) (h : (tablesLaw S s).pr E ≤ ε) : Unlikely S ε E := by
  refine eventually_atTop.2 ⟨s, fun s' le => ⟨dep.mono fun _ hc => Nat.le_trans hc le, ?_⟩⟩
  rw [← tablesLaw_map_upTo le, Law.pr_map] at h
  exact (Law.pr_congr _ fun O => (dep fun _ hc => (ite_eq_left hc).symm).to_iff).trans_le h

theorem Unlikely.mono (h : Unlikely S ε E) (le : ε ≤ ε') : Unlikely S ε' E :=
  Eventually.mono h fun _ hs => ⟨hs.1, hs.2.trans le⟩

theorem Unlikely.or (hE : Unlikely S ε E) (hF : Unlikely S ε' F) : Unlikely S (ε + ε') fun O => E O ∨ F O :=
  (Eventually.and hE hF).mono fun _ h =>
    ⟨fun x y e => by simp only [h.1.1 e, h.2.1 e], (Law.pr_or_le ..).trans (add_le_add h.1.2 h.2.2)⟩

theorem Unlikely.union {ι : Type} [Fintype ι] {E : ι → Tables Addr → Prop} (h : ∀ i, Unlikely S ε (E i)) :
    Unlikely S (Fintype.card ι * ε) fun O => ∃ i, E i O :=
  (eventually_all.2 h).mono fun _ h =>
    ⟨fun x y e => propext (exists_congr fun i => ((h i).1 e).to_iff),
      Law.pr_exists_le_card_mul_const _ fun i => (h i).2⟩

end EvaluationWithoutOT
