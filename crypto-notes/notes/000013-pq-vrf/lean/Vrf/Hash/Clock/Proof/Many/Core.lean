import Vrf.Hash.Clock.Proof.Many.Second
/-! The bound for the game on values, for many owners. -/
noncomputable section
namespace Vrf.Hash.Clock.Crowd
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α O P : Type} {L : Place O s Msg P}

theorem inv_send {y : Vals O s} {D : Grid O s Msg} {a : All O s Msg} (i : ∀ u, (a.1 u).Inv (curry D u)) (x u) :
    ((send y D x a).2.1 u).Inv (curry D u) := by
  rcases x with _ | ⟨u', x⟩
  · exact i u
  · by_cases e : u = u'
    · subst e; simp only [send, update_self]; exact (i u).step x
    · simp only [send, update_of_ne e]; exact i u
variable [Nonempty O] [Finite O] [Finite Msg] [Finite P] {A : Player (Tell.Reply (s := s) (Msg := Msg) (O := O)) P Node α} {x e : ℝ}
theorem genuine (hO : Nat.card O ≤ 2 ^ 64) (hP : Rule A μ x e) :
    (mean (U (Vals O s × Grid O s Msg)) fun w => mean (U (P ⊕ O × Name s → Node)) fun T =>
      val (host (send w.1 w.2) fun a => read L w.1 w.2 T a true)
        (fun _ a => ind (∃ f ∈ (a.1 a.2).last, Abs.Own (curry w.1 a.2) (curry w.2 a.2) f ∧ (a.1 a.2).New f)) A begin) ≤
      .ofReal ((√((√(μ + e) + x) ^ 2 + μ + e) + x) ^ 2) := by
  have key := hP _ _ (U ((Vals O s × Grid O s Msg) × (P ⊕ O × Name s → Node))) begin (fun w => send w.1.1 w.1.2)
    (fun b w a => read L w.1.1 w.1.2 w.2 a b) (fun w a => Hit L w.1.1 w.1.2 a)
    (fun w _ a => ∃ f ∈ (a.1 a.2).last, Abs.Own (curry w.1.1 a.2) (curry w.1.2 a.2) f ∧ (a.1 a.2).New f)
    ((√(μ + e) + x) ^ 2 + μ) (by positivity) (fun _ _ _ => read_same) (fun P' => ?_) ?_
  · rwa [U_prod] at key
  all_goals simp only [U_prod]
  · rw [mean_comm]
    refine mean_le _ fun D _ => (mean_comm ..).trans_le (mean_le _ fun T _ => le_trans (mean_mono _ fun y _ => val_mono _ ?_ _ _)
      (unseen hO D T (fun r _ => r.elim (.inl 0) fun p => lift (src L p).1 (aim (src L p).2)) P' begin))
    exact fun r u => ind_mono fun ⟨p, a, h⟩ => by rw [show r = some p from a]; exact hit_goal h
  · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans ?_ (add_le_add (again (L := L) hP) (show (mean (U (Vals O s)) fun y => mean (U (Grid O s Msg)) fun D =>
      mean (U (P ⊕ O × Name s → Node)) fun T => val (host (send y D) fun a => read L y D T a false)
        (fun _ a => ind (∃ z, ¬ Seen D a z ∧ (lift a.2 ((a.1 a.2).target (curry D a.2))).test z (y z))) A begin) ≤ _ from ?_))
    · rw [← mean_add]
      refine mean_mono _ fun y _ => ?_
      rw [mean_comm (U (P ⊕ O × Name s → Node)), ← mean_add]
      refine mean_mono _ fun D _ => ?_
      rw [← mean_add]
      refine mean_mono _ fun T _ => ?_
      rw [← val_add]
      refine val_sim (r := fun a a' => a = a' ∧ ∀ u, (a.1 u).Inv (curry D u)) ?_ ?_ A ⟨rfl, fun _ => Abs.inv_start⟩
      · rintro c u _ ⟨rfl, i⟩
        refine ⟨rfl, rfl, ?_⟩
        cases c; exacts [inv_send i _, i, i]
      · rintro _ a _ ⟨rfl, i⟩
        exact (ind_mono fun ⟨f, l, o, n⟩ => (Abs.own_cases (i _) l o n).symm.imp_right
          fun ⟨z, b, c⟩ => ⟨(a.2, z), b, lift_test c⟩).trans (ind_or_le ..)
    · rw [mean_comm]
      exact mean_le _ fun D _ => (mean_comm ..).trans_le (mean_le _ fun T _ =>
        unseen hO D T (fun _ a => lift a.2 ((a.1 a.2).target (curry D a.2))) A begin)

variable (L)
omit [Nonempty O] [Finite Msg] [Finite P] in
theorem solves (H : P ⊕ O × Name s → Node) : ∃! y, H ∘ PT L y = y :=
  Ahead.solves (PT L) (fun z => rank z.2) (fun y y' z h => by
    rw [PT, PT, pt_congr (y := curry y z.1) (y' := curry y' z.1) fun z' i => h (z.1, z') (rank_lt i)]) H
def sol (H : P ⊕ O × Name s → Node) : Vals O s := (solves L H).exists.choose
omit [Nonempty O] [Finite Msg] [Finite P] in
theorem sol_iff (H : P ⊕ O × Name s → Node) (y) : H ∘ PT L y = y ↔ y = sol L H :=
  ⟨fun h => (solves L H).unique h (solves L H).exists.choose_spec, fun h => h ▸ (solves L H).exists.choose_spec⟩
def grid (g : P → Node) (y : Vals O s) : Grid O s Msg := fun k => rows (g ∘ L.put k.1) (curry y k.1) k.2
def Paid (g : P → Node) (y : Vals O s) (a : All O s Msg) : Prop :=
  ∃ f ∈ (a.1 a.2).last, Abs.Accepts (g ∘ L.put a.2) (curry y a.2) f ∧ (a.1 a.2).New f
def value (A : Player (Tell.Reply (s := s) (Msg := Msg) (O := O)) P Node α) (g : P → Node) (y : Vals O s) : ℝ≥0∞ :=
  val (host (send y (grid L g y)) fun _ => g) (fun _ a => ind (Paid L g y a)) A begin
theorem core (hO : Nat.card O ≤ 2 ^ 64) (hP : Rule A μ x e) :
    (mean (U (P ⊕ O × Name s → Node)) fun H => value L A (H ∘ .inl) (sol L H)) ≤ .ofReal ((Nat.card O : ℝ) ^ 2 * s.clash +
      (√(s.checks * μ + e) + x) ^ 2 + (√((√(μ + e) + x) ^ 2 + μ + e) + x) ^ 2) := by
  have c : 0 ≤ (Nat.card O : ℝ) ^ 2 * s.clash := by unfold Shape.clash; positivity
  rw [add_assoc, add_comm, ENNReal.ofReal_add (by positivity) c, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (program (PT L) (sol L) (sol_iff L) (fun H y => value L A (H ∘ .inl) y) fun _ _ => val_le _ (fun _ _ => ind_le_one _) _ _).trans
    (add_le_add (le_trans ?_ (add_le_add (second (L := L) hP) (genuine (L := L) hO hP))) apart)
  rw [← mean_add, U_prod]
  refine mean_mono _ fun y _ => ?_
  simp only [← mean_add, ← val_add]
  rw [← U_extend (dpt_one (L := L) (y := y)), mean_comm, ← U_equiv cur.symm]
  refine mean_mono _ fun D _ => mean_mono _ fun T _ => ?_
  by_cases i : Injective (PT L y)
  swap; · simp [ind_neg i]
  rw [ind_pos i, one_mul, funext (read_true i)]
  refine le_trans (le_of_eq ?_) (val_mono _ (g := fun _ a => ind (Paid L (real L y D T) y a))
    (fun _ a => le_trans (ind_mono fun ⟨f, l, b, n⟩ => ?_) (ind_or_le ..)) A begin)
  · rw [value]; congr 2; exact congrArg _ (funext fun k => congrFun (rows_real k.1) k.2)
  · by_cases o : Abs.Own (curry y a.2) (curry D a.2) f
    exacts [.inr ⟨f, l, o, n⟩, .inl ⟨i, f, l, n.1, b, o⟩]
end Vrf.Hash.Clock.Crowd
